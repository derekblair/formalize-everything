# Atiyah–Macdonald Chapter 3 verification

[FE #186](https://github.com/derekblair/formalize-everything/issues/186) · [Draft PR #187](https://github.com/derekblair/formalize-everything/pull/187) · dominic · `am-ch3-codex`

Verified head before this report-only commit is `33035ada4860e4bf4f052c0456ef67ab70f92f72`.
The draft awaits coordinator-appointed crossed review.

Source S1 matched SHA-256 `eb93f14a0c77bc549db18f448b6e9ab856022532f16270e1b88a7bd0d2f1c943`.
Printed pages 36–49 cover all 16 numbered results and 30 end exercises.

| Group | Stated | Proved | Counterexamples | Queued |
|---|---:|---:|---:|---:|
| Propositions | 10 | 10 | 0 | 0 |
| Theorems | 0 | 0 | 0 | 0 |
| Corollaries | 6 | 6 | 0 | 0 |
| Unnumbered inline exercise | 1 | 1 | 0 | 0 |
| End exercises | 15 | 13 | 2 | 15 |

No numbered result remains open. Exercise 15 needs a nonzero ring for
the lower bound. Exercise 25 uses an assignment that fails additivity.
Both obstructions have Lean proofs. The package's QUEUE.md gives the
remaining work and PROGRESS.md maps every result to its declarations.

## Verification

Lean 4.36.0-rc2 with the existing pinned dependency cache.
From `books/atiyah-macdonald-introduction-to-commutative-algebra`,
`lake build` exited 0 with 4874 jobs. The package source scan found no
placeholders, admissions or new axioms.

The following replay returned 193 distinct axiom reports for 193 names.
All 176 explicit declarations matched the source inventory, with 60 in
Chapter 1, 70 in Chapter 2 and 46 in Chapter 3. The other 17 were generated
Chapter 2 helpers. Lean warned about naming those helpers directly.
The union of dependencies was exactly `propext`, `Classical.choice`
and `Quot.sound`.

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
