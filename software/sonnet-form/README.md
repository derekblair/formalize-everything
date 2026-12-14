# Shakespeare sonnets: an executable form model and full-corpus audit

**Milestone 1 model for [ticket #45](https://github.com/derekblair/formalize-everything/issues/45).**
All 154 sonnets from one frozen Gutenberg edition are encoded, and all component
verdicts and line diagnostics are kernel-checked. The linguistic model remains
an explicitly limited baseline: the validation sample exposes syllabification,
contextual stress, and substitution-scope failures. This does not establish
historical poetic conformance. See [MILESTONE1-STATUS.md](MILESTONE1-STATUS.md)
for scope and limitations.

Pure Lean, pinned to `leanprover/lean4:v4.34.1`, without Mathlib. Proofs use
kernel `decide` and ordinary theorem composition. There are no proof holes,
new axioms, or native-evaluation proofs.

## Reproduce

Use the already installed pinned toolchain and Python 3 standard library:

```sh
cd software/sonnet-form
lake --no-cache build
python3 tools/import_corpus.py --check
python3 tools/generate.py --check
python3 tools/validate_scansion.py --check
python3 tools/check_model.py
python3 tools/audit_axioms.py
```

No downloads or package installations are needed. `lake build` imports the
whole corpus audit through `SonnetForm.lean`. The source check compares every
verse line with the frozen edition. The generator check compares all committed
Lean data, expected audit rows, annotations, counts, and the deviation catalogue
with a fresh generation. The expected audit rows are proved equal to the Lean
specification; Python output alone is not the verification claim. The axiom
script invokes `#print axioms` on every project theorem and rejects dependencies
outside `propext`, `Classical.choice`, and `Quot.sound`.

To regenerate after an intentional annotation change, run the same Python
commands without `--check`, rebuild Lean, and inspect the changed catalogue and
validation disagreements. The manual validation TSV must not be rewritten to
make the model look more accurate.

## What is checked

- Exactly 14 verse lines, with no repair license.
- Exact phonetic equality signature ABAB CDCD EFEF GG, including distinct
  A–G classes, plus a separate RHYME_CORRESPONDENCE check.
- Strict iambic pentameter, and separately pentameter with named initial
  and third/fourth-foot interior inversion, feminine ending, pyrrhic/spondaic substitution, and eligible
  unstressed-elision rules. At least three of the five feet must be iambs.
- All 154 per-sonnet rows, every line's verdict and license list, selected
  stress/elision evidence, and rhyme class. The aggregate theorem
  `SonnetForm.full_table_checked` assembles the complete table. Further
  theorems check corpus numbering, summary counts, anomaly lists, and the
  99/126/145 calibration cases.

| Component | Passing sonnets | Failing sonnets |
|---|---:|---:|
| Line count | 152 | 2 |
| Rhyme under the recorded phonology | 21 | 133 |
| Rhyme including correspondence | 85 | 69 |
| Strict meter | 1 | 153 |
| Meter with licenses | 25 | 129 |

At line level, 1,252/2,155 pass strict meter and 1,855/2,155 pass with licenses.
A failed check is catalogued as **ANOMALOUS under this model**, not automatically
as a literary anomaly. Every strict meter failure rescued by a named rule is
**LICENSED**, including licensed lines inside otherwise failing sonnets.

Required calibration: 99 has 15 lines; 126 has 12; 145 has 14 lines, all rejected
as pentameter. Every line of 145 has an eight-syllable reading in the supplied
model (145.12 uses the explicitly recorded contraction of _heaven_). No poem
text was changed to obtain these results.

## Evidence map

- [SPEC.md](SPEC.md): named modeling decisions, license predicates, assurance boundary.
- [PROVENANCE.md](PROVENANCE.md): sole edition, frozen bytes, retrieval date,
  source hash, extraction rules, and all fidelity events.
- [PRONUNCIATION.md](PRONUNCIATION.md): pinned CMU source, explicit lexical
  overrides, modern pronunciation assumptions, and explicit source-token interpretations.
- [DEVIATIONS.md](DEVIATIONS.md): all 154 rows, complete anomaly lists, and every
  failing component/line with a LICENSED or ANOMALOUS classification.
- [VALIDATION.md](VALIDATION.md): 11 full sonnets / 154 hand-scanned lines,
  all comparison metrics and disagreements, and references.
- `data/annotations.json`: token-by-token pronunciation derivations, masks,
  finite readings, and results; original poem strings remain intact.
- [verification/README.md](verification/README.md): dated build/check logs and
  the current exhaustive axiom census; older baseline records remain labeled.

## Validation limits

See [the status report](MILESTONE1-STATUS.md) for the 163 original
dispositions and [the validation report](VALIDATION.md) for every measured
disagreement. On the 154-line development fixture, 143 lines have a
candidate with the hand syllable count, 78 match selected stress, and 144
agree on meter family. Six of eleven complete poems agree. The published
Folger quatrain overlaps that fixture and exposes four stress mismatches.

## What this does NOT show

The kernel cannot certify that an Internet edition is authoritative, that a
lexical dictionary describes Shakespeare's accent, that the chosen stress is
the unique right reading, or that the selected finite licenses capture every
accepted poetic practice. It proves exact facts about recorded data under a
named model. No claim of complete historical scansion, phonetic truth, or
independent scholarly validation is made.
