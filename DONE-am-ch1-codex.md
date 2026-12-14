# Atiyah–Macdonald Chapter 1 verification

[Issue #182](https://github.com/derekblair/formalize-everything/issues/182) · [Draft PR #183](https://github.com/derekblair/formalize-everything/pull/183) · dominic · `am-ch1-codex`

Verified proof head before this report-only commit is `22b04f73561286286d4182d07ee2a30ae58dbe42`.
The draft awaits coordinator-appointed crossed review.

Source S1 matches SHA-256 `eb93f14a0c77bc549db18f448b6e9ab856022532f16270e1b88a7bd0d2f1c943`.
The inventory follows printed pp. 1–16.

| Group | Total | Proved as printed | Counterexample and conditional proof | Queued |
|---|---:|---:|---:|---:|
| Numbered results | 15 | 15 | 0 | 0 |
| Inline exercises | 3 | 3 | 0 | 0 |
| End exercises | 28 | 16 | 2 | 10 |

All 12 propositions, one theorem and two corollaries are stated and proved.
The zero ring invalidates Exercise 10’s equivalence and Exercise 14’s
existence assertion. Both obstructions and both nonzero versions are
formalized. See [PROGRESS.md](books/atiyah-macdonald-introduction-to-commutative-algebra/PROGRESS.md)
and [QUEUE.md](books/atiyah-macdonald-introduction-to-commutative-algebra/QUEUE.md).

## Clean package build

Used Lean 4.36.0-rc2 and the existing dependency cache at the Humphreys pins.
With no previous package build directory, the following command exited 0.

```sh
cd books/atiyah-macdonald-introduction-to-commutative-algebra
lake build
```

```text
✔ [4118/4126] Built AtiyahMacdonald.Chapter01 (1.6s)
✔ [4120/4126] Built AtiyahMacdonald.Chapter01Inline (1.5s)
✔ [4122/4126] Built AtiyahMacdonald.Chapter01Exercises (2.4s)
✔ [4124/4126] Built AtiyahMacdonald (1.2s)
Build completed successfully (4126 jobs).
```

## Axiom audit

The audit imported the root and ran `#print axioms` for all 56 theorems
and 4 definitions. Output names matched the 60 input names in order.
There were 54 reports of all three allowed axioms, 5 of only `propext`
and `Quot.sound`, and 1 of only `propext`. No other axioms, placeholders
or admissions were found. To reproduce from the book directory, run

```sh
{
  echo 'import AtiyahMacdonald'
  awk '/^namespace / {ns=$2}
       /^(theorem|def) / {print "#print axioms " ns "." $2}
       /^noncomputable def / {print "#print axioms " ns "." $3}' AtiyahMacdonald/*.lean
} > .lake/Replay.lean
lake env lean .lake/Replay.lean
```

DONE
