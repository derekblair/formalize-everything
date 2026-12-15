# Atiyah–Macdonald Chapter 4 verification

[FE #188](https://github.com/derekblair/formalize-everything/issues/188) · [Draft PR #189](https://github.com/derekblair/formalize-everything/pull/189) · dominic · `am-ch4-codex`

Verified head before this report-only commit is `52479f514678aca47b8fbb0c408a76a28ba6d343`.
Source S1, printed pp. 50–58, matched SHA-256
`eb93f14a0c77bc549db18f448b6e9ab856022532f16270e1b88a7bd0d2f1c943`.

| Group | Stated | Proved | Refuted | Queued |
|---|---:|---:|---:|---:|
| Propositions | 6 | 6 | 0 | 0 |
| Lemmas | 2 | 2 | 0 | 0 |
| Theorems | 2 | 2 | 0 | 0 |
| Corollary | 1 | 1 | 0 | 0 |
| End exercises | 9 | 8 | 1 | 14 |

All 11 numbered results are proved. Noetherian existence is additional.
Exercise 13(i)–(iii) is proved. Lean refutes the equivalence printed
in 13(iv) and proves a separate criterion for ordinary powers.
PROGRESS.md and QUEUE.md give the declaration map and remaining work.

## Verification

In `books/atiyah-macdonald-introduction-to-commutative-algebra`,
`lake build` exited 0 with 4894 jobs under Lean 4.36.0-rc2 using the
existing cache. The package scan found no placeholders, admissions
or added axioms.

The audit produced 229 distinct reports for all 229 names, including
18 generated helpers. Chapter totals were 60, 87, 46 and 36 respectively.
The dependency union was exactly `propext`, `Classical.choice` and
`Quot.sound`. Lean warned about directly naming generated helpers.

```sh
cat > .lake/Prefix.lean <<'LEAN'
import AtiyahMacdonald
open Lean in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants do
    if (`AtiyahMacdonald).isPrefixOf name then IO.println name
LEAN
lake env lean -j1 .lake/Prefix.lean > .lake/prefix
{ echo 'import AtiyahMacdonald'; sort .lake/prefix | sed 's/^/#print axioms /'; } > .lake/Audit.lean
lake env lean -j1 .lake/Audit.lean
```

DONE
