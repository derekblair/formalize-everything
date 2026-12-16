# Atiyah–Macdonald exercises 10.8 and 11.5

[Draft PR #209](https://github.com/derekblair/formalize-everything/pull/209) · nibbles · `am-exercises6-opus`

Base `3a6a07da2f1226efa8351217c4bf90606ab34196`, the merge of PR #208.
Verified proof revision `3f891d1095034f1d9937713271c8c2bdc74b796b`.
Later commits change only PROGRESS.md and this file. Claude Opus 5.5 in
Claude Code ran the lane. Crossed review on another machine is pending,
and this PR is not self-merged.

The private S1 PDF is not on nibbles, so neither statement was checked
against the printed page. Statements follow the queue notes, the exercise
inventory's pages and topics, and the exercise text as quoted in public
solution notes. Crossed review with S1 should confirm the wording.

## End exercises

The last two queued exercises, 10.8 and 11.5, were resolved. The book now
has **208 proved, 9 counterexamples and 0 queued** out of 217 end
exercises.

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
| 10 | 12 | 0 | 0 | 12 |
| 11 | 7 | 0 | 0 | 7 |
| Total | 208 | 9 | 0 | 217 |

The starting counts were 206 proved, 9 counterexamples and 2 queued.
Rows 10 and 11 are the Completions and Dimension Theory exercises of
printed Chapters 10 and 11. Inline exercises and numbered results are
excluded. Neither exercise was false as printed, so there are no new
refutations or corrections.

- **10.8** is `Completions.Convergent.exercise10_8`, in the new module
  `CompletionsConvergent`. Mathlib has no ring of convergent power series
  in several variables. Here `B` is `Convergent.series n`, the subalgebra
  of `C = ℂ⟦z₁, …, zₙ⟧` of series that converge at every point of some
  neighbourhood of the origin. Convergence at `z` means that the family
  `f_α z^α` is summable over all multi-indices, which in `ℂ` is absolute
  convergence. `A` is `Convergent.Origin n`, the localization of `ℂ[z]`
  at the polynomials with `g(0) ≠ 0`: the book's ring of rational
  functions `f/g`. The theorem states that `B` is local, that its
  completion is `C` as a `B`-algebra, that `A → B` is injective, and that
  `B` is flat over `A` if `B` is Noetherian. The last hypothesis is the
  exercise's own.
  - The weight `∑ ‖f_α‖ r^{|α|}` in `[0, ∞]` is finite for some `r > 0`
    exactly when `f` converges. It is submultiplicative, and the
    geometric series bounds the weight of `(1 - g)⁻¹` when `g(0) = 0`.
    So a series with `f(0) ≠ 0` is a unit, and `B` is local.
  - Dividing each monomial by its first variable writes a series of order
    `≥ k + 1` as `∑ zᵢ gᵢ` with convergent `gᵢ` of order `≥ k`. So
    `𝔪_Bᵏ` consists of the convergent series of order `≥ k`. The general
    criterion `completionEquiv` then builds the completion from
    total-degree truncations.
  - The queued plan took the flatness of `C` over `A` from 10.14 by
    identifying `C` with `Â`. Instead, `C` is identified with the
    completion of `ℂ[z]` at the origin through Mathlib's
    `MvPowerSeries.toAdicCompletionAlgEquiv`. So `C` is flat over `ℂ[z]`
    and therefore over its localization `A`. Then `C = B̂` is faithfully
    flat over `B` by 10.7, and descent (3.17) makes `B` flat over `A`.
- **11.5** is `Chapter10.GradedData.grothendieckSeries`, in the new module
  `Chapter10Grothendieck`. The tranche-5 note asked for a refactor, not a
  parallel copy. `Chapter10Hilbert` now proves Hilbert–Serre for additive
  weights in any abelian group as `GradedData.hilbertSerreGroup`, with
  `ℤ[t]` acting on coefficient sequences by `convolve`. The integral
  `hilbertSerre` (11.1) and the Samuel function of 11.4 are its integer
  case. `Chapter10Pole` names the integer weight type, and
  `Chapter10Samuel` adapts its interval law.
  - The class map `γ` into `K(A₀)` is an additive weight. So
    `∏ (1 - t^{kᵢ}) · P(M, t)` has finitely many nonzero coefficients,
    with `P(M, t) = ∑ γ(Mₙ) tⁿ`, and lies in `K(A₀)[t]`.
  - Every additive `λ` with values in `ℤ` induces `λ₀` with
    `λ₀(γ(Mₙ)) = λ(Mₙ)`. Applying `λ₀` coefficientwise recovers 11.1
    for `λ`.
  - The printed cross-reference names Chapter 7, Exercise 25. `K(A)` is
    constructed in 7.26, here `Chapter07.Grothendieck`.

## Verification

Ran `lake build --no-cache` from
`books/atiyah-macdonald-introduction-to-commutative-algebra` with Lean
4.36.0-rc2 and Mathlib `1b1ccf4b`, after removing the book build
directory, with `LEAN_NUM_THREADS=2`. The pinned dependency packages were
already built in this worktree. Every dependency `.olean` predates the
base merge: the newest is from 02:02 on 2026-12-16, and the merge from
04:55. The build compiled no dependency module, and the new Mathlib
imports of 10.8 were already built.

The clean book build passed all 7,662 jobs without warnings and rebuilt
all 126 book modules. No module was replayed from a cache. The axiom
audit matched 2,351 of 2,351 declarations, including 634 private
declarations, in 125 modules. The only axioms were `propext`,
`Classical.choice` and `Quot.sound`. All 126 Lean files passed the source
scan for `sorry`, `admit`, `native_decide` and standalone `axiom`.

The audit has 132 more declarations than the 2,219 at base. The base
counts come from the tranche-5 audit log, whose Lean sources are
identical to base.

| Module | Base | Now | Change |
|---|---:|---:|---:|
| CompletionsConvergent | 0 | 85 | +85 |
| Chapter10Grothendieck | 0 | 14 | +14 |
| Chapter10Hilbert | 74 | 106 | +32 |
| Chapter10Samuel | 27 | 28 | +1 |

`Chapter10Pole` changed in source only and keeps its 13 declarations. No
other module's count changed, and the root file only gained imports.

See the [audit replay procedure](../../DONE-am-completions-codex.md).
The ledger check verified the counts in all 11 chapters against QUEUE.md
and PROGRESS.md. `git diff --check 3a6a07d` passed, and no Lean line
added in this tranche is longer than 100 characters.

DONE
