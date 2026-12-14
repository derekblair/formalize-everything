"""Shared alternative keys for modern sound classes. No per-poem fitting."""
from collections import Counter
from rhyme_review import SCHEME


def families(review, poems):
    tails = {line['rhyme'] for s in poems for line in s['lines']}
    assert all(tails)
    groups = {}

    def link(a, b, source):
        # A documented correspondence is symmetric, never transitive.
        key = ('terminal', b) if source.startswith(('terminal', 'promoted')) else tuple(sorted([a, b]))
        groups.setdefault(key, []).append([a, b, source])

    for s in review['sonnets']:
        for pair in s['unequal_pairs']:
            if pair['status'] == 'scholarly_pair_support':
                assert pair['evidence_ids']
                lines = poems[s['number'] - 1]['lines']
                link(*(lines[i-1]['rhyme'] for i in pair['lines']), pair['id'])

    # Limited final-syllable rhyme. Do not combine all weak vowels or
    # every final consonant cluster into an unrestricted slant rhyme.
    for tail in sorted(tails):
        for ending in ('IY', 'IY Z', 'IH NG', 'IH K', 'EH N T', 'EH K T', 'EH K T S'):
            if tail.endswith(' ' + ending) and ending in tails:
                link(tail, ending, 'terminal ' + ending)
        for suffix in ('N T', 'N T S', 'N S'):
            if tail.endswith(' AH ' + suffix) and 'EH ' + suffix in tails:
                link(tail, 'EH ' + suffix, 'promoted -ent/-ence')
        for suffix in ('Z', 'D'):
            if tail.endswith(' AH ' + suffix):
                variant = tail[:-len('AH ' + suffix)] + 'IH ' + suffix
                if variant in tails:
                    link(tail, variant, 'weak vowel')
    classes = {x: [] for x in sorted(tails)}
    links = {}
    for number, key in enumerate(sorted(groups), 1):
        links[number] = groups[key]
        for tail in {t for a, b, _ in groups[key] for t in (a, b)}:
            classes[tail].append(number)
    return {'classes': classes, 'links': links}


def classify(poem, classes):
    lines = poem['lines']
    ids = [classes[l['rhyme']] for l in lines]
    differences = []
    if len(lines) == 14:
        for i in range(14):
            for j in range(i + 1, 14):
                same = SCHEME[i] == SCHEME[j]
                exact = lines[i]['rhyme'] == lines[j]['rhyme']
                grouped = exact or (not poem['rhyme'] and bool(set(ids[i]) & set(ids[j])))
                if same != exact or same != grouped:
                    differences.append([i+1, j+1, 'LICENSED' if same == grouped else 'ANOMALOUS'])
    return {'families': ids, 'differences': differences,
            'passes': len(lines) == 14 and all(d[2] == 'LICENSED' for d in differences)}


def inventory(review, poems):
    model = families(review, poems)
    rows = {s['number']: classify(s, model['classes']) for s in poems}
    counts = Counter()
    for s in review['sonnets']:
        row = rows[s['number']]
        decisions = {(i, j): result for i, j, result in row['differences']}
        row['constraints'] = {}
        for p in s['unequal_pairs'] + s['cross_class_collisions']:
            result = decisions.get(tuple(p['lines']), 'PASS')
            row['constraints'][p['id']] = result
            if p['id'] in s['open_constraint_ids']:
                counts[result] += 1
    assert sum(counts.values()) == 163
    return {**model, 'original_open_dispositions': dict(counts), 'sonnets': rows}
