# FE #45 · Milestone 1 model results

PR #56 supplied the baseline. This revision classifies every constraint
under an explicit form model. Independent crossed review is pending.

## Rhyme dispositions

At 051c13b790c8 the review contained 236 unequal pairs, 83 cross-letter
collisions and two structural exclusions. The 163 originally open IDs across
81 poems are all classified in [the current inventory](data/rhyme-dispositions.json).
The archived review retains its original questions for provenance.

| Previously open evidence category | Before | Licensed | Anomalous | Unclassified |
|---|---:|---:|---:|---:|
| Open unequal pair | 87 | 52 | 35 | 0 |
| Modern collision | 58 | 0 | 58 | 0 |
| Rule inference | 8 | 7 | 1 | 0 |
| Partial support | 2 | 0 | 2 | 0 |
| Modern variant only | 2 | 0 | 2 | 0 |
| Imperfect analysis | 5 | 1 | 4 | 0 |
| Scholarly disagreement | 1 | 0 | 1 | 0 |
| Total | 163 | 60 | 103 | 0 |

Across all 319 original relations, 191 are licensed and 128 anomalous.
Rechecking the full signature exposes another 156 collisions under the
broader correspondence keys. These are included in the kernel-checked
difference lists and [catalogue](DEVIATIONS.md). The 21 strict successes
stand. A further 64 pass with RHYME_CORRESPONDENCE and 69 fail, including
99 (15 lines) and 126 (12). All 152 fourteen-line schemes were evaluated.
No historical dialect is independently reconstructed or validated. An
anomaly means a model failure, even when source evidence is inconclusive.

## Stress and meter

* Both 53.12 and 59.5 now admit strict readings. The corpus and the
  sourced pronunciation alias for 27.2 remain unchanged.
* Of 63 originally selected [interior inversions](verification/inversions.md),
  23 have qualifying breaks. Eighteen retain the license, two of the
  original 63 pass by other readings and 43 fail. The final strong mask
  eliminates all 98 baseline feminine endings on monosyllabic words.
* Strict line passes rose from 1,248 to 1,252. Licensed line passes fell
  from 1,960 to 1,855. One poem passes strictly and 24 more with licenses,
  down from 47 total passes. The other 129 include 145, whose 14 lines
  all have a checked tetrameter reading. Its twelfth line elides a weak
  syllable of *heaven* for that reading.
* [Validation](VALIDATION.md) records 78/154 selected stress matches,
  144/154 line-family matches and 6/11 whole-poem matches (previously
  8/11). On Folger's published four lines the syllable counts agree 4/4
  and exact selected stresses 0/4. The alternating realization routinely
  misses adjacent rhetorical stresses. This limits predictive use.

## Reproduction

[Build log](verification/clean-build-2026-12-14.txt) and
[check log](verification/checks-2026-12-14.txt) record a fresh 19-job
build on Lean 4.34.1, source and generator checks, validation, 19 regression
tests and 224 theorem audits. Only propext and Quot.sound occur in the
[Lean output](verification/axiom-audit.txt). See [README](README.md)
for commands. The proof covers the supplied annotations. Source fidelity,
lexical judgments and correspondence evidence are separate checks.
