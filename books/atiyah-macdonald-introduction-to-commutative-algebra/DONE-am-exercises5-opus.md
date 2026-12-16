# Atiyah–Macdonald exercises from 7.26 through 11.1

[Draft PR #208](https://github.com/derekblair/formalize-everything/pull/208) · nibbles · `am-exercises5-opus`

Base `ee291c01c5588421eebf9dc6ea330e4408508f9f`, the merge of PR #207.
Verified proof revision `2a19b2a1df2797dd143d5bc86379fa64afd887c3`.
Claude Opus 5.5 in Claude Code ran the lane. Crossed review on another
machine is pending, and this PR is not self-merged.

This file sits in the book directory, as the brief asks. Earlier
tranches put their DONE files at the repository root.

The private S1 PDF is not on nibbles. Statements follow the exercise
inventory, the queue rows and the printed text, and crossed review with
S1 should confirm the wording.

## End exercises

Twelve exercises were resolved in queue order: 7.26, 7.27, 8.5, 8.6,
9.6, 10.1, 10.2, 10.5, 10.9, 10.10, 10.11 and 11.1. Four remain queued
with precise notes: 10.8, 11.2, 11.4 and 11.5. The book now has
**204 proved, 9 counterexamples and 4 queued** out of 217 end
exercises. The next queued exercise is 10.8, convergent power series.

| Chapter | Proved | Counterexample | Queued | Total |
|---|---:|---:|---:|---:|
| 1 | 26 | 2 | 0 | 28 |
| 2 | 28 | 0 | 0 | 28 |
| 3 | 28 | 2 | 0 | 30 |
| 4 | 22 | 1 | 0 | 23 |
| 5 | 33 | 2 | 0 | 35 |
| 6 | 12 | 0 | 0 | 12 |
| 7 | 26 | 1 | 0 | 27 |
| 8 | 6 | 0 | 0 | 6 |
| 9 | 8 | 1 | 0 | 9 |
| 10 | 11 | 0 | 1 | 12 |
| 11 | 4 | 0 | 3 | 7 |
| Total | 204 | 9 | 4 | 217 |

The starting counts were 192 proved, 9 counterexamples and 16 queued.
Rows 10 and 11 are the Completions and Dimension Theory exercises of
printed Chapters 10 and 11. Inline exercises and numbered results are
excluded. No exercise in this tranche was false as printed, so there
are no new refutations or corrections.

- **7.26** builds a quotient `C/D` for any class of modules containing
  zero, with carriers in the universe of `A`. It proves the universal
  property, generation by the classes of `A/p` through Mathlib's prime
  filtrations, `K(A) ≅ ℤ` for principal ideal domains and fields, and
  restriction `f_!` with `(g ∘ f)_! = f_! ∘ g_!`.
- **7.27** reuses the quotient for finitely generated flat modules. One
  tensor pairing gives the ring `K₁(A)` and the `K₁(A)`-module `K(A)`.
  Over a local ring the rank gives `K₁(A) ≃+* ℤ`. Base change gives
  `f^!`, and the projection formula holds. The book's Noetherian
  hypotheses are not needed.
- **8.5** extracts the construction of Chapter 5 Exercise 16 into
  `Normalization.projection`, which 5.16 now uses. Dedekind independence
  of characters bounds each fiber.
- **8.6** identifies the primary ideals between `q` and `p` with ideals
  of the Artinian ring `A_p/q_p`. Jordan–Hölder then equates the lengths
  of maximal chains.
- **9.6** splits a finite torsion module over a Dedekind domain into
  primary components and applies the structure theorem over each `A_p`.
  Lengths of `(A/pᵏ) ⊗ M` prove uniqueness.
- **10.1–2** use `A = ⊕ ℤ/p` and `B = ⊕ ℤ/pᵏ⁺¹`. The point `(1, 1, …)`
  of `B̂` shows that completion is not right exact. `lim¹` of the
  induced chain is `(∏ ℤ/p)/(⊕ ℤ/p)`.
- **10.5** identifies the `b`-adic completion of `M̂ᵃ` with the
  `(a + b)`-adic completion of `M`, compatibly with the maps from `M`.
  Mathlib's exactness of completion needs the ring and the module in
  one universe, so 10.5 is stated that way.
- **10.9** lifts a coprime monic factorization over a complete local
  ring, correcting the factors one power of the maximal ideal at a
  time.
- **10.10** derives three results from Newton's method for arbitrary
  polynomials. Part (i) lifts a simple root without the monic
  hypothesis. Part (ii) shows that `2` is a square in `ℤ_[7]`. Part
  (iii) gives a formal branch `y(x)` of `f(x, y) = 0` through a simple
  root of `f(0, y)`.
- **10.11** refutes the converse of 10.26 with `ℤ_[2] ⊕ ℚ_[2]`, with
  zero multiplication on `ℚ_[2]`. The hint's smooth germs would need
  Borel's theorem, which Mathlib lacks, but the hint's argument carries
  over unchanged.
- **11.1** shows that `A_𝔪` is regular iff some `∂f/∂xᵢ(P) ≠ 0`. The
  proof works over any field and for any nonzero `f`.

## Still queued

- **10.8** needs a ring of convergent power series, which Mathlib does
  not have. That local ring, its completion and its flatness over
  `k[x]_𝔪` would all be new.
- **11.2** needs the map `k[[t₁, …, t_d]] → A`. Mathlib's
  `MvPowerSeries.aeval` requires `A` as a complete uniform ring with a
  linear topology, which must first be built from `IsAdicComplete`.
  The lowest-term argument and the generator lifting would follow.
- **11.4** is Nagata's example. It needs prime avoidance for the
  infinite block family, Noetherianity of the localization through 7.9
  and the height of each block.
- **11.5** needs a refactor. `GradedData.hilbertSerre` fixes integer
  weights and `PowerSeries ℤ`. Generalizing `AdditiveWeight`, `series`,
  `IntervalLaw` and `rational` to values in an additive group, with
  `ℤ⟦t⟧` acting on group-valued series by convolution, would give the
  `K(A₀)` reformulation with the integer case as a special case. Under
  the standing clean-architecture rule the refactor is flagged here
  rather than built as a parallel copy.

## Verification

Ran `lake build` from `books/atiyah-macdonald-introduction-to-commutative-algebra`
with Lean 4.36.0-rc2 and Mathlib `1b1ccf4b`, after moving aside the book
build directory, with `LEAN_NUM_THREADS=2`. The pinned dependency
packages were reused offline from review worktree `am-exercises4-review9`.
Mathlib modules first imported in this tranche were compiled locally
from the pinned sources. They are `Polynomial.Bivariate`,
`Padics.PadicIntegers` and `RegularLocalRing.Polynomial`, with their
dependencies.

The clean book build passed all 7,654 jobs without warnings and rebuilt
all 122 book modules. The axiom audit matched 2,133 of 2,133
declarations, including 594 private declarations. The only axioms were
`propext`, `Classical.choice` and `Quot.sound`. All 122 Lean files
passed the source scan for `sorry`, `admit`, `native_decide` and
standalone `axiom`.

The audit has 514 more declarations than the 1,619 at base. The ten new
modules hold 498 of them.

| Module | Declarations |
|---|---:|
| Chapter07Grothendieck | 103 |
| Chapter07GrothendieckRing | 128 |
| Chapter08Covering | 5 |
| Chapter08PrimaryChains | 15 |
| Chapter09Torsion | 56 |
| CompletionsExactness | 78 |
| CompletionsSuccessive | 34 |
| CompletionsHensel | 40 |
| CompletionsConverse | 23 |
| Chapter10Hypersurface | 16 |

The other 16 are in `CompletionsLimits`, which gained the difference
map, `lim¹` and the `p`-adic chain for 10.1–2, and in
`Chapter05Normalization`, where 8.5 extracted the projection of 5.16.

See the [audit replay procedure](../../DONE-am-completions-codex.md).
The ledger check verified the counts in all 11 chapters against
QUEUE.md. `git diff --check ee291c0` passed.

DONE
