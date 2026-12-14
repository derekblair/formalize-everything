# Humphreys Chapter V verification

Branch `humphreys-ch5-codex` · [Draft PR #170](https://github.com/derekblair/formalize-everything/pull/170) · [Issue #69](https://github.com/derekblair/formalize-everything/issues/69)

The verified branch head before the report-only commit is `8bca96bd236f633f033bcb3c3cc538dbe9fa8ed1`. The starting commit was `a169fe64cf8d`.

## Source and scope

J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer GTM 9 (1972), revised third printing (1980). The staged PDF at `/root/projects/formalize-everything/tasks/neon-review-humphreys-ch7-remainder-pins-20261120/humphreys-uci.pdf` matched the supplied SHA-256 on verification and recheck.

```text
7e8bb8e186027e3051c3fb78713ce9fa6fe358577970930c0ba00df044a625b5
```

The contents on pp. x–xi place §§17–19 in Chapter V, *Existence Theorem*, printed pp. 89–106 (PDF pp. 101–118). Chapter VI starts with §20. The [inventory](books/humphreys-lie-algebras/PROGRESS.md) was recorded before the proofs in commit `46110cb`.

| Section | Headed results done | Exercises done | Held | Open | Total |
|---|---:|---:|---:|---:|---:|
| §17 Universal enveloping algebras | 10 | 6 | 0 | 0 | 16 |
| §18 Generators and relations | 6 | 4 | 0 | 0 | 10 |
| §19 The simple algebras | 1 | 5 | 1 | 0 | 7 |
| **Chapter V** | **17** | **15** | **1** | **0** | **33** |

**32 done, 1 held, 0 open.** Exercise 19.6 awaits a coordinator ruling. The printed basis of the commutator space is valid, but the claimed matrix identification fails in that basis. For r² = 2, the entries required by g₁ give −r = 2r. The Lean proofs verify the obstruction, the corrected basis (−r(c₁−c₂)/2, −c₃, −c₄, −c₅, c₆, c₇, c₈) and the full derivation action. They also identify the based Cartan matrix of type G₂. The [queue](books/humphreys-lie-algebras/QUEUE.md) details the conventions and proof differences.

**Chapter IV** has 40 done, 0 held and 0 open in both tracking documents. Exercise 15.1 closed by coordinator ruling 2026-12-14 with the characteristic-two counterexample, guard `¬ (ringChar F = 2 ∧ n = 2)` and characteristic-zero specialization. Chapters I–IV have no Lean changes.

## Verification

The book-local pins are unchanged. Lean is `v4.36.0-rc2`, TauCeti is `83769e442d55cda9d85b3927a93b286831c595ff` and Mathlib is `1b1ccf4b088b32fa3f23f2de1127433254a81e1e`. Both dependency checkout heads matched the manifest.

From `books/humphreys-lie-algebras`, with a fresh book output directory and the pinned dependency checkouts, the verification command was

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=3 lake --keep-toolchain --no-cache build
```

- **Clean build exit 0.** Lake completed 8,675 jobs. All 94 modules under `Humphreys/` produced compiled outputs, including all 24 Chapter V modules. The root import compiled successfully. Import-style and linter warnings remain. Root free space stayed above 117 million KiB during the build.
- **Zero proof placeholders.** Chapter V has zero matches for `sorry`, `admit` or `native_decide`. The only textual match in the rest of the book is in a pre-existing Chapter VII documentation comment at `BinomialBasis26_1.lean:646`.
- **Axiom audit exit 0.** After importing `Humphreys`, 46 individual `#print axioms` checks covered all headings, all exercises, both sides of the Exercise 19.6 correction and supporting results. The union was exactly `propext`, `Classical.choice` and `Quot.sound`.
