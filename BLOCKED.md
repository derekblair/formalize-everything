# Humphreys Chapter IV verification

Draft PR [#168](https://github.com/derekblair/formalize-everything/pull/168) contains the verified work through commit `8dc46a0`. The full-book Lake build and verification of the §16.5 semidirect product through its original imports are blocked on the pinned TauCeti checkout.

## Chapter inventory

| Item | Proved | Held with counterexample and guarded repair | Open |
|---|---:|---:|---:|
| Headed results in §§14–16 | 19 | 0 | 0 |
| Numbered exercises in §§14–16 | 20 | 1 | 0 |

Exercise 15.1 is the held item. Its characteristic-two counterexample and repaired statement are recorded in the [book inventory](books/humphreys-lie-algebras/PROGRESS.md). The prose correction to §16.1 also has a kernel-proved counterexample and repair. The printed source is the staged revised third printing, pp. 73–88, SHA-256 `7e8bb8e186027e3051c3fb78713ce9fa6fe358577970930c0ba00df044a625b5`.

## Verification

Pinned Lean `v4.36.0-rc2` rebuilt the §16 exercise module, conjugacy proofs, diagram stabilizers, and their local book dependencies in a fresh output directory. All 30 source modules passed. Their 47 transitive TauCeti modules came from local source files matching the pinned Git blob IDs. The audit covered all 459 book constants in that environment, including 408 theorems. The axiom union was exactly `propext`, `Classical.choice`, and `Quot.sound`. The individual §16 exercise declarations also have exactly this axiom set. A source scan of Chapter IV found zero occurrences of `sorry`, `admit`, or `native_decide`.

The committed §16.5 results include elementary innerness of diagonal automorphisms, equality of the elementary and inner groups, and the action of the Cartan–Borel stabilizer on the diagram. The final proof in the worktree's untracked `books/humphreys-lie-algebras/Humphreys/Ch4/ConjugacyTheorems16.lean` assembles these with Exercise 14.6 and the highest-weight existence and uniqueness theorems. Its two proof bodies passed separate checks with the unavailable library statements supplied as hypotheses. The complete file still requires a kernel check through its original imports.

## Build blocker

The worktree's original Lake package path points into a deleted worktree. Mathlib `1b1ccf4b088b32fa3f23f2de1127433254a81e1e` and its eight supporting packages were restored from local caches. Searches of existing sources, Git objects, compiled modules, build archives and previous CI caches did not recover the full TauCeti checkout at `83769e442d55cda9d85b3927a93b286831c595ff`.

A fresh full-book `lake --keep-toolchain --no-cache build` using the locked manifest, installed packages and disabled network retrieval exited **1** while Lake tried to materialize TauCeti. Direct Lean imports also stopped at missing modules, including `TauCeti.Algebra.Lie.GeneralLinear.Borel` and `TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional`.

Permission to restore the exact pinned TauCeti checkout into the ignored project-local `.lake` directory is pending. Once that checkout is available, the remaining checks are the original-import §16.5 compilation, its axiom audit, and the clean full-book build. The PR remains a draft.
