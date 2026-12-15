# Atiyah–Macdonald Chapter 2 verification

[Issue #184](https://github.com/derekblair/formalize-everything/issues/184) · [Draft PR #185](https://github.com/derekblair/formalize-everything/pull/185) · dominic · `am-ch2-codex`

Verified head before this report-only commit is `04367fc95a2735579c708b73bc38bfc3363f2329`.
The draft awaits coordinator-appointed crossed review.

Source S1 matched SHA-256 `eb93f14a0c77bc549db18f448b6e9ab856022532f16270e1b88a7bd0d2f1c943`.
Coverage includes the starred proposition on printed p. 26 and exercises through p. 35.

| Group | Stated | Proved as printed | Proved with source correction | Queued |
|---|---:|---:|---:|---:|
| Propositions and corollaries | 18 | 17 | 1 | 0 |
| Inline exercises | 3 | 3 | 0 | 0 |
| End exercises | 22 | 22 | 0 | 6 |

All 16 propositions and 2 corollaries have proofs. In 2.12* the printed
equality compares maps with different targets. The formalization gives
the test map the same arbitrary target as the composite. See
[PROGRESS.md](books/atiyah-macdonald-introduction-to-commutative-algebra/PROGRESS.md#chapter-2--modules)
for the obstruction and [QUEUE.md](books/atiyah-macdonald-introduction-to-commutative-algebra/QUEUE.md#chapter-2-exercises)
for all 28 end exercises, including the reasons for queuing 23–28.

## Clean build

Lean 4.36.0-rc2, existing pinned dependencies, empty package build directory.
The following command exited 0.

```sh
cd books/atiyah-macdonald-introduction-to-commutative-algebra
lake build
```

```text
✔ [4824/4848] Built AtiyahMacdonald.Chapter02Flat (2.4s)
✔ [4826/4848] Built AtiyahMacdonald.Chapter01 (2.9s)
✔ [4828/4848] Built AtiyahMacdonald.Chapter02Limits (2.7s)
✔ [4830/4848] Built AtiyahMacdonald.Chapter02Bimodule (2.7s)
✔ [4832/4848] Built AtiyahMacdonald.Chapter02 (2.0s)
✔ [4834/4848] Built AtiyahMacdonald.Chapter02Exact (3.4s)
✔ [4836/4848] Built AtiyahMacdonald.Chapter02Tensor (3.5s)
✔ [4838/4848] Built AtiyahMacdonald.Chapter02RingLimits (3.6s)
✔ [4840/4848] Built AtiyahMacdonald.Chapter01Inline (1.8s)
✔ [4842/4848] Built AtiyahMacdonald.Chapter02Exercises (2.3s)
✔ [4844/4848] Built AtiyahMacdonald.Chapter01Exercises (2.7s)
✔ [4846/4848] Built AtiyahMacdonald (1.1s)
Build completed successfully (4848 jobs).
```

## Axiom audit

The imported namespace had 147 declarations. All 60 explicit declarations
in Chapter 1 and all 70 in Chapter 2 matched the source inventory. The
remaining 17 are generated proof helpers. Every name returned a
`#print axioms` result. The union was exactly `propext`, `Classical.choice`
and `Quot.sound`. Lean warned about referring to the 17 generated names,
which the replay enumerates afresh. The source scan found no placeholders,
admissions or added axioms.

Run the following from the book directory to repeat the audit.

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
{
  echo 'import AtiyahMacdonald'
  sort .lake/prefix | sed 's/^/#print axioms /'
} > .lake/Audit.lean
lake env lean -j1 .lake/Audit.lean
```

DONE
