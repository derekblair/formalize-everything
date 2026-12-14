# Humphreys Chapter VI verification

Branch `humphreys-ch6-codex` · [Draft PR #171](https://github.com/derekblair/formalize-everything/pull/171) · [Issue #69](https://github.com/derekblair/formalize-everything/issues/69)

The worktree started clean at `3ab8e874b8e06bdd48aff4816a33c97c991cec1a`. The branch head before the report-only commit is `c4e0ef6af4221b2b1e5ad7963d0a484d21de3005`.

## Source and scope

J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer GTM 9 (1972), revised third printing (1980). The staged copy at `/root/projects/formalize-everything/tasks/neon-review-humphreys-ch7-remainder-pins-20261120/humphreys-uci.pdf` matched the supplied SHA-256 on both checks.

```text
7e8bb8e186027e3051c3fb78713ce9fa6fe358577970930c0ba00df044a625b5
```

The contents on p. xi place Chapter VI, *Representation Theory*, on printed pp. 107–144 (PDF pp. 119–156). I recorded the [inventory](books/humphreys-lie-algebras/PROGRESS.md) in `8f336f0` before starting the proofs. The count includes both headed results in the §23 appendix. The §24 appendix outlines an alternate proof and has no additional headed results.

| Section | Headed results done | Exercises done | Held | Open | Total |
|---|---:|---:|---:|---:|---:|
| §20 Weights and maximal vectors | 5 | 11 | 0 | 0 | 16 |
| §21 Finite dimensional modules | 7 | 11 | 0 | 0 | 18 |
| §22 Multiplicity formula | 4 | 8 | 0 | 0 | 12 |
| §23 Characters | 9 | 10 | 0 | 0 | 19 |
| §24 Formulas of Weyl, Kostant, and Steinberg | 13 | 12 | 1 | 0 | 26 |
| **Chapter VI** | **38** | **52** | **1** | **0** | **91** |

**90 done, 1 held, 0 open.** Exercise 24.2 awaits a coordinator ruling. For sl₂ × sl₂, the left-minus-right action on 2×2 matrices gives a faithful simple module. A minimum faithful simple degree therefore exists. Neither Cartan generator can kill a highest vector in a faithful simple module, yet each fundamental weight has a zero coordinate. [Pair.lean](books/humphreys-lie-algebras/Humphreys/Ch6/Pair.lean) verifies the obstruction. [Minimum.lean](books/humphreys-lie-algebras/Humphreys/Ch6/Minimum.lean) gives the Weyl product argument with zero weight excluded and all fundamental modules faithful.

The inventory records statement differences, including the field universe in the pinned Harish-Chandra results. In §24 the denominator includes the factor e(−δ), the partition function P(ν) is Humphreys’s p(−ν), and infinite character identities are coefficientwise.

**Chapter V** has 33 done, 0 held and 0 open in both the inventory and [queue](books/humphreys-lie-algebras/QUEUE.md). Exercise 19.6 closed by coordinator ruling 2026-12-14 on the verified obstruction, corrected basis, derivation action and G₂ identification. No Lean code in Chapters I–V changed.

## Verification

The book retains Lean `v4.36.0-rc2`, TauCeti `83769e442d55cda9d85b3927a93b286831c595ff` and Mathlib `1b1ccf4b088b32fa3f23f2de1127433254a81e1e`.

I moved the book build outputs aside, retained the pinned dependencies and ran `GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=4 lake --keep-toolchain --no-cache build` at `6d53a9f`. The clean full-book build completed 9,409 jobs with exit 0. The first audit covered 207 declarations.

After adding the character calculation and central lifts, I moved aside every Chapter VI and root output and repeated the full command at `c4e0ef6`. All 56 Chapter VI modules and the root import recompiled. Other chapters reused the unchanged outputs of the clean build. Lake completed 9,413 jobs with exit 0 and issued module-system import warnings.

- Chapter VI has zero occurrences of `sorry`, `admit` or `native_decide` and no new axioms.
- The final `#print axioms` audit imported `Humphreys` and checked 210 public theorem and alias names, including all 160 cited in the inventory. Lean exited 0. The union was exactly `propext`, `Classical.choice` and `Quot.sound`.
- The root import reaches all 56 Chapter VI files. All 91 inventory rows have distinct labels and verified references. The pin checks and `git diff --check` passed.
