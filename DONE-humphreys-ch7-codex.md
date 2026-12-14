# Humphreys Chapter VII verification

Branch `humphreys-ch7-codex` · [Draft PR #172](https://github.com/derekblair/formalize-everything/pull/172) · [Issue #69](https://github.com/derekblair/formalize-everything/issues/69)

The coordinator-prepared worktree started clean at `0b443306c9f0b98096e2ccee6bab2de92548896a`. The branch head before the report-only commit is `6d015df9971118fb648366897d80143fa44f792d`. The PR remains a draft. No merge or review was performed.

## Source and inventory

J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Springer, revised third printing, 1980. The staged file `/root/projects/formalize-everything/tasks/neon-review-humphreys-ch7-remainder-pins-20261120/humphreys-uci.pdf` matched the supplied SHA-256 before and after formalization.

```text
7e8bb8e186027e3051c3fb78713ce9fa6fe358577970930c0ba00df044a625b5
```

The contents on pp. xi–xii delimit Chapter VII on pp. 145–164 (PDF pages 157–176). References start on p. 165. Commit `58f6a76` recorded the [node inventory](books/humphreys-lie-algebras/PROGRESS.md) before the first proof commit. The counting unit is a headed result or numbered exercise. The construction and survey in §§27.4–5 have no additional headed result.

| Section | Headed results done | Exercises done | Held | Open | Total |
|---|---:|---:|---:|---:|---:|
| §25 Chevalley basis of L | 5 | 12 | 0 | 0 | 17 |
| §26 Kostant’s Theorem | 9 | 1 | 1 | 0 | 11 |
| §27 Admissible lattices | 5 | 10 | 0 | 0 | 15 |
| **Chapter VII** | **19** | **23** | **1** | **0** | **43** |

**42 done, 1 held, 0 open.** Exercise 26.1 on p. 157 requires a ruling. At highest weight zero the two spans agree. `exercise_26_1_counterexample` proves stability there, `exercise_26_1_guarded` proves noninvariance for every positive highest weight, and `exercise_26_1_first` proves the first assertion for all weights.

Both [QUEUE.md](books/humphreys-lie-algebras/QUEUE.md) and [PROGRESS.md](books/humphreys-lie-algebras/PROGRESS.md) record Exercise 24.2 as closed by coordinator ruling 2026-12-14. Chapter VI has 91 done, 0 held and 0 open. Chapters I–VI have no code changes.

## Scope of the statements

The inventory gives the declarations and individual scope notes. In particular, Exercise 25.2 gives a uniform change of basis from nonzero root eigenvectors and simple coroots. Exercise 25.5 fixes the Cartan subalgebra. The type A and G₂ calculations use the trace-zero and split octonion derivation models directly. They do not construct new identifications with scalar extensions of arbitrary integral forms.

Exercise 26.2 proves integrality for balanced divided-power words in the simple module and the rank formula given the spanning and separation tests. The A₂ example computes the two-by-two matrix at zero in the adjoint representation. The general theorem does not enumerate PBW words or construct a Verma basis algorithm. Exercise 27.5 uses the rank-one decomposition from Proposition 27.2 as a hypothesis. Exercises 27.6–7 use the monomial lattice model. The book states independence of the abstract group from the chosen admissible lattice without proof in §27.5(1).

## Verification

- Lean `v4.36.0-rc2`, TauCeti `83769e442d55cda9d85b3927a93b286831c595ff`, Mathlib `1b1ccf4b088b32fa3f23f2de1127433254a81e1e`. The pins are unchanged.
- The book-local build directory was moved aside and the dependencies were preserved. The fresh rebuild resumed after process interruptions. An aggregate import caught a duplicate instance name, fixed in `6d015df`. The final `LEAN_NUM_THREADS=4 GIT_ALLOW_PROTOCOL=file lake --keep-toolchain --no-cache build` exited **0** with 9,509 jobs, including `Humphreys`. Linter and module-system warnings remain. Root free space stayed above the guard and ended at 113 GiB.
- The Chapter VII source scan found **0** occurrences of `sorry`, `admit` or `native_decide`. A separate Lean file importing `Humphreys` ran `#print axioms` on all 70 distinct declarations in the Chapter VII inventory. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. The audit exited **0**.
- `git diff --check 0b443306c9f0` passed. Build logs and verification scratch files remain in the ignored book-local `.lake/h7/` directory.
