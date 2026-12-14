#!/usr/bin/env python3
"""Generate annotated Lean data and expectations; Lean independently checks every row.

Lexical choices use documented token/context rules, never metrical fit.
This Python mirror is NOT a proof;
SonnetForm/Audit*.lean prove its entire output with kernel `decide`.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
from pronunciations import resolve_in_context, tokenize
from rhyme_families import inventory
from rhyme_review import load_review, render_sources, render_sonnet

ROOT = Path(__file__).resolve().parents[1]
SCHEME = [0, 1, 0, 1, 2, 3, 2, 3, 4, 5, 4, 5, 6, 6]
IAMB = [False, True] * 5
ELIDABLE = {'heaven', 'heavens', "heaven's", 'power', 'powers', "power's",
            'flower', 'flowers', "flower's", 'hour', 'hours', "hour's", 'our'}
LICENSES = [('initialTrochaicInversion', 'INITIAL_TROCHAIC_INVERSION'),
            ('interiorTrochaicInversion', 'INTERIOR_TROCHAIC_INVERSION'),
            ('feminineEnding', 'FEMININE_ENDING'),
            ('pyrrhicSubstitution', 'PYRRHIC_SUBSTITUTION'),
            ('spondaicSubstitution', 'SPONDAIC_SUBSTITUTION'),
            ('unstressedElision', 'UNSTRESSED_ELISION')]


def realize(masks):
    return [bool(i % 2) if value is None else value for i, value in enumerate(masks)]


def scans(masks, eligible):
    if not masks:
        return []
    result = [{'stress': realize(masks), 'elision': None}]
    for index in eligible:
        if 0 <= index < len(masks) and masks[index] is False:
            remaining = realize(masks[:index] + masks[index + 1:])
            result.append({'stress': remaining[:index] + [False] + remaining[index:], 'elision': index})
    return result


def scan_verdict(scan):
    raw, elision = scan['stress'], scan['elision']
    strict = elision is None and raw == IAMB
    valid_elision = elision is None or (0 <= elision < len(raw) and not raw[elision])
    xs = raw if elision is None else raw[:elision] + raw[elision + 1:]
    feminine = len(xs) == 11 and not xs[-1]
    core = xs[:10] if feminine else xs
    feet = list(zip(core[::2], core[1::2]))
    starts = scan.get('phrase_starts', [])
    licensed = (valid_elision and len(core) == 10 and
                all(pair != (True, False) or i == 0 or
                    (i in (2, 3) and 2*i + int(elision is not None and elision <= 2*i) in starts) for i, pair in enumerate(feet)) and
                sum(pair == (True, False) for pair in feet[1:]) <= 1 and
                sum(pair != (False, True) for pair in feet) <= 2)
    flags = [bool(feet) and feet[0] == (True, False),
             (True, False) in feet[1:], feminine,
             (False, False) in feet, (True, True) in feet, elision is not None]
    licenses = [name for (_, name), flag in zip(LICENSES, flags) if flag] if licensed else []
    return strict, licensed, licenses


def rhyme_class(phones):
    stressed = [i for i, p in enumerate(phones) if p[-1:] in ('1', '2')]
    vowels = [i for i, p in enumerate(phones) if p[-1:] in ('0', '1', '2')]
    if not vowels:
        return None
    start = stressed[-1] if stressed else vowels[-1]
    return ' '.join(re.sub('[012]', '', p) for p in phones[start:])


PROCLITICS = set("a an the this that these those thy my his her our your their to of in on at by for from with and or but if as".split())


def phrase_starts(text, words):
    offset = cursor = 0
    previous = ""
    starts = []
    for word in words:
        token = word['token']
        pos = text.index(token, cursor)
        gap = text[cursor:pos]
        if previous and previous not in PROCLITICS and (
                re.search(r"[,;:!?.()—]", gap) or token.lower() == 'ever'):
            starts.append(offset)
        previous = token.lower().strip("’'")
        offset += word['syllables']
        cursor = pos + len(token)
    return starts


def annotate(text):
    words = []
    masks, eligible, unknown = [], [], []
    tokens = tokenize(text)
    alternates = []
    for index, token in enumerate(tokens):
        answer = resolve_in_context(tokens, index)
        if answer is None:
            unknown.append(token)
            words.append({'token': token, 'phonemes': None, 'derivation': 'UNRESOLVED'})
            continue
        phones, derivation = answer
        stress = [p[-1] != '0' for p in phones if p[-1:] in ('0', '1', '2')]
        word_masks = [None] if len(stress) == 1 else stress
        if index == len(tokens) - 1 and len(stress) == 1:
            word_masks = [True]
        if token.lower() == 'record' and derivation.startswith('contextual override'):
            alternates.append(len(masks))
        normalized = token.lower().replace('’', "'").strip("'")
        if normalized in ELIDABLE and len(stress) == 2 and stress[1] is False:
            eligible.append(len(masks) + 1)
        words.append({'token': token, 'phonemes': phones, 'derivation': derivation,
                      'syllables': len(stress), 'masks': word_masks})
        masks += word_masks
    # An incomplete word annotation must not silently become an omitted word.
    starts = phrase_starts(text, words) if not unknown else []
    variants = [masks[:i] + [False, True] + masks[i+2:] for i in alternates] if not unknown else []
    candidates = [scan for ms in [masks] + variants for scan in scans(ms, eligible)] if not unknown else []
    if starts:
        for scan in candidates:
            scan['phrase_starts'] = starts
    end = words[-1]['phonemes'] if words else None
    rhyme = rhyme_class(end) if end else None
    checks = [scan_verdict(s) for s in candidates]
    first = next((i for i, c in enumerate(checks) if c[1]), None)
    extra = {'variant_masks': variants} if variants else {}
    return {**extra, 'text': text, 'words': words, 'masks': masks if not unknown else [],
            'eligible_elisions': eligible if not unknown else [], 'unknown': unknown,
            'rhyme': rhyme, 'scans': candidates,
            'strict': any(c[0] for c in checks), 'licensed': first is not None,
            'licenses': checks[first][2] if first is not None else [],
            'selected_scan': candidates[first] if first is not None else (candidates[0] if candidates else None)}


def boolstr(value):
    return 'true' if value else 'false'


def leanstr(value):
    return json.dumps(value, ensure_ascii=False)


def leanlist(items):
    return '[' + ', '.join(items) + ']'


def diagnostic_literal(line):
    license_map = {name: ctor for ctor, name in LICENSES}
    rhyme = '(some ' + leanstr(line['rhyme']) + ')' if line['rhyme'] else 'none'
    scan = line['selected_scan']
    if scan is None:
        selected = 'none'
    else:
        elision = 'none' if scan['elision'] is None else '(some ' + str(scan['elision']) + ')'
        selected = '(some ⟨' + leanlist(boolstr(v) for v in scan['stress']) + ', ' + elision + ', ' + leanlist(map(str, scan.get('phrase_starts', []))) + '⟩)'
    return '⟨' + ', '.join([boolstr(line['strict']), boolstr(line['licensed']),
                            leanlist('.' + license_map[name] for name in line['licenses']),
                            rhyme, selected]) + '⟩'


def generate():
    raw = json.loads((ROOT / 'data/sonnets.json').read_text())
    annotated = []
    for sonnet in raw:
        lines = [annotate(line) for line in sonnet['lines']]
        rs = [line['rhyme'] for line in lines]
        rhyme = len(lines) == 14 and all(rs) and all((rs[i] == rs[j]) == (SCHEME[i] == SCHEME[j]) for i in range(14) for j in range(14))
        annotated.append({'number': sonnet['number'], 'lines': lines,
                          'line_count': len(lines) == 14, 'rhyme': bool(rhyme),
                          'strict_meter': bool(lines) and all(l['strict'] for l in lines),
                          'licensed_meter': bool(lines) and all(l['licensed'] for l in lines)})
    model = inventory(load_review(), annotated)
    rows = model['sonnets']
    counts = {'sonnets': len(annotated), 'lines': sum(len(s['lines']) for s in annotated)}
    for key in ['line_count', 'rhyme', 'strict_meter', 'licensed_meter']:
        counts[key] = {'pass': sum(s[key] for s in annotated), 'fail': sum(not s[key] for s in annotated)}
    n_pass = sum(row['passes'] for row in rows.values())
    counts['licensed_rhyme'] = {'pass': n_pass, 'fail': len(rows) - n_pass}
    for key in ['strict', 'licensed']:
        counts['line_' + key] = {'pass': sum(l[key] for s in annotated for l in s['lines']),
                                 'fail': sum(not l[key] for s in annotated for l in s['lines'])}
    counts['unresolved_lines'] = sum(bool(l['unknown']) for s in annotated for l in s['lines'])
    counts['licenses'] = {name: sum(name in l['licenses'] for s in annotated for l in s['lines']) for _, name in LICENSES}
    unknowns, ending_unknowns = {}, {}
    for sonnet in annotated:
        for index, line in enumerate(sonnet['lines'], 1):
            for token in line['unknown']:
                normalized = token.lower().replace('’', "'")
                unknowns.setdefault(normalized, []).append([sonnet['number'], index])
            if line['words'] and line['words'][-1]['phonemes'] is None:
                normalized = line['words'][-1]['token'].lower().replace('’', "'")
                ending_unknowns.setdefault(normalized, []).append([sonnet['number'], index])
    outputs = {'data/rhyme-dispositions.json': json.dumps(model, indent=2) + '\n',
               'data/annotations.json': json.dumps(annotated, ensure_ascii=False, indent=2) + '\n',
               'data/pronunciation-unknowns.json': json.dumps(
                   {'unresolved_tokens': unknowns, 'unresolved_line_endings': ending_unknowns},
                   ensure_ascii=False, indent=2) + '\n',
               'data/conformance-summary.json': json.dumps(counts, indent=2) + '\n'}
    header = ('/- Generated by tools/generate.py; DO NOT edit.\n'
              'Text: Project Gutenberg eBook1041, retrieved2026-10-27; see PROVENANCE.md.\n'
              'Lexical/stress decisions: see PRONUNCIATION.md and SPEC.md. -/\n')
    corpus = [header, 'import SonnetForm.Phonology\n\nnamespace SonnetForm\n']
    for s in annotated:
        corpus.append(f'\ndef sonnet{s["number"]:03} : Sonnet :=\n  ⟨{s["number"]}, [\n')
        ll = []
        for l in s['lines']:
            rhyme = '(some ' + leanstr(l['rhyme']) + ')' if l['rhyme'] else 'none'
            masks = leanlist(['none' if v is None else 'some ' + boolstr(v) for v in l['masks']])
            starts = l['scans'][0].get('phrase_starts', []) if l['scans'] else []
            variants = l.get('variant_masks', [])
            suffix = ' ' + leanlist(map(str, starts))
            suffix += ' ' + leanlist(leanlist('none' if v is None else 'some ' + boolstr(v) for v in ms) for ms in variants)
            suffix += ' ' + leanlist(map(str, model['classes'][l['rhyme']]))
            ll.append(f'    lineFromMasks {leanstr(l["text"])} {rhyme} {masks} {leanlist(map(str, l["eligible_elisions"]))}{suffix}')
        corpus.append(',\n'.join(ll) + '\n  ]⟩\n')
    corpus.append('\ndef corpus : List Sonnet := ' + leanlist(f'sonnet{s["number"]:03}' for s in annotated) + '\n\nend SonnetForm\n')
    outputs['SonnetForm/Corpus.lean'] = ''.join(corpus)
    license_map = {name: ctor for ctor, name in LICENSES}
    theorem_names = []
    chunks = []
    for start in range(0, len(annotated), 14):
        part = annotated[start:start + 14]
        chunk_name = f'AuditPart{start // 14 + 1:02}'
        chunks.append(chunk_name)
        contents = [header, 'import SonnetForm.AuditTypes\n\nnamespace SonnetForm\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n']
        for s in part:
            n = s['number']
            v = ', '.join([str(n)] + [boolstr(s[k]) for k in ['line_count', 'rhyme', 'strict_meter', 'licensed_meter']])
            ds = leanlist(diagnostic_literal(l) for l in s['lines'])
            diffs = leanlist(f'⟨{i}, {j}, {boolstr(result == "LICENSED")}⟩'
                             for i, j, result in rows[n]['differences'])
            contents.append(f'\ndef expected{n:03} : AuditRow := ⟨⟨{v}⟩, {ds}, {boolstr(rows[n]["passes"])}, {diffs}⟩\n')
            name = f'sonnet{n:03}_checked'
            theorem_names.append(name)
            contents.append(f'theorem {name} : inspectSonnet sonnet{n:03} = expected{n:03} := by decide\n')
        contents.append('\nend SonnetForm\n')
        outputs[f'SonnetForm/{chunk_name}.lean'] = ''.join(contents)
    audit = [header] + [f'import SonnetForm.{c}\n' for c in chunks]
    audit += ['\nnamespace SonnetForm\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n',
              '\ndef fullTable : List AuditRow := corpus.map inspectSonnet\n',
              '\ndef expectedTable : List AuditRow := ' + leanlist(f'expected{s["number"]:03}' for s in annotated) + '\n',
              '\ntheorem full_table_checked : fullTable = expectedTable := by\n  simp only [fullTable, expectedTable, corpus, List.map_cons, List.map_nil,\n    ' + ',\n    '.join(theorem_names) + ']\n',
              '\ntheorem corpus_complete : corpus.length = 154 ∧ (corpus.map (·.number)) = List.range\' 1 154 := by decide\n',
              '\ntheorem calibration_99 : sonnet099.lines.length = 15 ∧ lineCount sonnet099 = false := by decide\n',
              '\ntheorem calibration_126 : sonnet126.lines.length = 12 ∧ lineCount sonnet126 = false := by decide\n',
              '\ntheorem calibration_145 : sonnet145.lines.length = 14 ∧ meterLicensed sonnet145 = false ∧\n    sonnet145.lines.all (fun l => !lineMeterLicensed l && l.scans.any tetrameterReading) = true := by decide\n',
              ]
    audit.append(f'\ntheorem count_licensed_rhyme_checked : (fullTable.filter (·.licensedRhyme)).length = {n_pass} := by\n  rw [full_table_checked]\n  decide\n')
    component_fields = [('line_count', 'lineCount'), ('rhyme', 'rhyme'),
                        ('strict_meter', 'strictMeter'), ('licensed_meter', 'licensedMeter')]
    for key, field in component_fields:
        passing = counts[key]['pass']
        failures = leanlist(str(s['number']) for s in annotated if not s[key])
        audit.append(f'\ntheorem count_{key}_checked : (fullTable.filter (fun r => r.components.{field})).length = {passing} := by\n  rw [full_table_checked]\n  decide\n')
        audit.append(f'\ntheorem failures_{key}_checked : ((fullTable.filter (fun r => !r.components.{field})).map (fun r => r.components.number)) = {failures} := by\n  rw [full_table_checked]\n  decide\n')
    for key in ['strict', 'licensed']:
        audit.append(f'\ntheorem count_line_{key}_checked : ((fullTable.flatMap (·.lines)).filter (·.{key})).length = {counts["line_"+key]["pass"]} := by\n  rw [full_table_checked]\n  decide\n')
    for ctor, name in LICENSES:
        audit.append(f'\ntheorem count_{ctor}_checked : ((fullTable.flatMap (·.lines)).filter (fun l => l.licenses.contains .{ctor})).length = {counts["licenses"][name]} := by\n  rw [full_table_checked]\n  decide\n')
    audit.append('\nend SonnetForm\n')
    outputs['SonnetForm/Audit.lean'] = ''.join(audit)
    outputs['DEVIATIONS.md'] = catalogue(annotated, counts, model)
    return outputs, counts


def catalogue(sonnets, counts, model):
    rows = model["sonnets"]
    review = load_review()
    historical = {s['number']: s for s in review['sonnets']}
    historical_evidence = {e['id']: e for e in review['evidence']}
    text = ['# Conformance and deviation catalogue\n\n',
            'Generated by `python3 tools/generate.py`; checked by `--check` and the kernel theorems in `SonnetForm/Audit.lean`. ',
            'The formal verdict rows and scan diagnostics are encoded in expected audit rows and proved equal to Lean predicates. ',
            'The separately labeled historical review is external evidence, not a kernel-certified linguistic result.\n\n',
            '**ANOMALOUS means failure of this explicitly bounded annotation model. It is not a claim that Shakespeare wrote bad verse.** ',
            'Modern American phonemes with sourced lexical choices, flexible monosyllabic stress, and a two-substitution budget produce additional failures. ',
            'See [SPEC.md](SPEC.md), [PRONUNCIATION.md](PRONUNCIATION.md), [PROVENANCE.md](PROVENANCE.md), and the separately measured [validation sample](VALIDATION.md).\n\n',
            '## Summary\n\n| Component | Pass | Fail |\n|---|---:|---:|\n']
    for key in ['line_count', 'rhyme', 'licensed_rhyme', 'strict_meter', 'licensed_meter', 'line_strict', 'line_licensed']:
        text.append(f'| {key} | {counts[key]["pass"]} | {counts[key]["fail"]} |\n')
    text.append(f'\n{counts["sonnets"]} sonnets, {counts["lines"]} lines; {counts["unresolved_lines"]} lines have unresolved pronunciation tokens.\n\n')
    text.append('License usage counts lines using each rule (rules can co-occur): ' + '; '.join(f'{k}={v}' for k,v in counts['licenses'].items()) + '.\n\n')
    text.append('## All 154 verdicts\n\nPASS means the component passes strictly; LICENSED means a named rule repairs the strict failure. RHYME_CORRESPONDENCE requires the complete scheme, including cross-letter distinctions. Line count has no license.\n\n| Sonnet | Lines | Line count | Rhyme | Meter |\n|---:|---:|---|---|---|\n')
    for s in sonnets:
        rhyme = 'PASS' if s['rhyme'] else 'LICENSED' if rows[s['number']]['passes'] else 'ANOMALOUS'
        meter = 'PASS' if s['strict_meter'] else 'LICENSED' if s['licensed_meter'] else 'ANOMALOUS'
        text.append(f'| {s["number"]} | {len(s["lines"])} | {"PASS" if s["line_count"] else "ANOMALOUS"} | {rhyme} | {meter} |\n')
    text.append('\n## Full anomaly lists\n\n')
    for key in ['line_count', 'licensed_meter']:
        text.append(f'- {key}: ' + ', '.join(str(s['number']) for s in sonnets if not s[key]) + '.\n')
    text.append('- licensed_rhyme: ' + ', '.join(str(n) for n,r in rows.items() if not r['passes']) + '.\n')
    text.append('\nThe 163 originally open relations now have these model dispositions: ' +
                ', '.join(f'{k} {v}' for k,v in model['original_open_dispositions'].items()) +
                '. See [class keys, evidence links and decisions](data/rhyme-dispositions.json). '
                'The historical evidence labels below describe the frozen review.\n')
    text.append('\nStrict rhyme failures before licensing: ' + ', '.join(str(s['number']) for s in sonnets if not s['rhyme']) + '.\n')
    text.append(render_sources(review))
    text.append('\n## Every failing component and line\n\nLine numbers are one-based. Each strict meter failure is listed, including licensed ones inside a sonnet with other anomalous lines. Stress notation: `u` weak, `S` strong; the displayed stress is before any explicitly indexed elision.\n')
    for s in sonnets:
        failed = not all(s[k] for k in ['line_count', 'rhyme', 'strict_meter'])
        if not failed and s['number'] not in historical:
            continue
        text.append(f'\n### Sonnet {s["number"]}\n\n')
        if s['number'] == 145:
            text.append('Every line has a four-foot iambic tetrameter reading (calibration_145). Line 12 uses elision of the second syllable of heaven for this diagnostic. The failed pentameter scan below retains nine syllables.\n\n')
        if not s['line_count']:
            text.append(f'- Line count: **ANOMALOUS**, {len(s["lines"])} rather than 14.\n')
        if not s['rhyme']:
            row = rows[s['number']]
            status = 'LICENSED (RHYME_CORRESPONDENCE)' if row['passes'] else 'ANOMALOUS'
            text.append(f'- Rhyme: **{status}**.\n')
            for i, j, decision in row['differences']:
                a, b = (s['lines'][k-1]['rhyme'] for k in (i,j))
                keys = sorted(set(row['families'][i-1]) & set(row['families'][j-1]))
                rule = 'RHYME_CORRESPONDENCE' if decision == 'LICENSED' else 'distinct required' if SCHEME[i-1] != SCHEME[j-1] else 'match required'
                text.append(f'- {i}/{j} {decision} ({rule}), `{a}` / `{b}`, shared keys {keys}.\n')
        if s['number'] in historical:
            text.append(render_sonnet(historical[s['number']], historical_evidence, rows[s['number']]['constraints']))
        if not s['strict_meter']:
            text.append('- Meter: **' + ('LICENSED' if s['licensed_meter'] else 'ANOMALOUS') + '** at poem level.\n\n')
            text.append('| Line | Strict-meter failure classification | Evidence |\n|---:|---|---|\n')
            for i,l in enumerate(s['lines'],1):
                if l['strict']:
                    continue
                scan = l['selected_scan']
                evidence = 'unresolved: ' + ', '.join(l['unknown']) if scan is None else '`' + ''.join('S' if v else 'u' for v in scan['stress']) + '` (' + str(len(scan['stress'])) + ' syllables)'
                if scan and scan['elision'] is not None:
                    evidence += f'; elide syllable {scan["elision"]+1}'
                category = 'LICENSED: ' + ', '.join(l['licenses']) if l['licensed'] else 'ANOMALOUS'
                text.append(f'| {i} | {category} | {evidence} |\n')
    return ''.join(text)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--corpus-only', action='store_true', help='emit only annotated corpus and evidence before audit integration')
    args = parser.parse_args()
    manifest = json.loads((ROOT / 'data/cmudict-source.json').read_text())
    for name, entry in manifest['files'].items():
        assert hashlib.sha256((ROOT / 'data' / name).read_bytes()).hexdigest() == entry['sha256'], name
    outputs, counts = generate()
    if args.corpus_only:
        outputs = {k:v for k,v in outputs.items() if k.startswith('data/') or k == 'SonnetForm/Corpus.lean'}
    for relative, text in outputs.items():
        path = ROOT / relative
        if args.check:
            assert path.read_text(encoding='utf-8') == text, f'stale generated file: {relative}'
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding='utf-8')
    print(json.dumps(counts, indent=2))
    print(('CHECKED' if args.check else 'GENERATED') + f' {len(outputs)} files')

if __name__ == '__main__':
    main()
