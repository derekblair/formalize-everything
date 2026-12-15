# Atiyah–Macdonald exercises through Chapter 5

[Draft PR #206](https://github.com/derekblair/formalize-everything/pull/206) · dominic · `am-exercises3-codex`

Base `10f2c719152c87553b802d96b2b71058a3e7b730`.
Verified proof revision `a00cb449d90eb5e5edd0d59c79d13c07073ffa0a`.
The session footer showed GPT-6.3-Astra medium without fast mode.
The S1 PDF matched the inventory SHA-256. The seven new proofs cover
the remaining exercises on printed pp. 68–73. No new corrections were
needed. Crossed review on another machine is pending.

## End exercises

| Chapter | Proved | Counterexample | Queued | Total |
|---|---:|---:|---:|---:|
| 1 | 26 | 2 | 0 | 28 |
| 2 | 28 | 0 | 0 | 28 |
| 3 | 28 | 2 | 0 | 30 |
| 4 | 22 | 1 | 0 | 23 |
| 5 | 33 | 2 | 0 | 35 |
| 6 | 12 | 0 | 0 | 12 |
| 7 | 17 | 1 | 9 | 27 |
| 8 | 4 | 0 | 2 | 6 |
| 9 | 7 | 1 | 1 | 9 |
| 10 | 5 | 0 | 7 | 12 |
| 11 | 3 | 0 | 4 | 7 |
| Total | 185 | 9 | 23 | 217 |

The tranche began at 178 proved, 9 counterexamples and 30 queued.
Inline exercises are excluded. Numbered results are unchanged.
Chapter 6 was already complete. The next queued exercise is 7.4,
on five complex function rings.

## Proofs and audit coverage

| Exercise | Chapter05 module suffix | Declarations | Proof detail |
|---|---|---:|---|
| 12 | Invariants | 6 | Orbit products clear the denominator and all errors in the numerator, even with zero divisors. |
| 15 | FiniteFibers | 2 | Contract one prime along field embeddings and use prime avoidance. Repeated roots are allowed. |
| 16 | Normalization | 11 | The general result uses Mathlib. The infinite-field proof uses the top homogeneous component and induction. Lifting points gives the geometric projection. |
| 20 | Relative | 5 | Clear the independent family in the generic fiber, then invert a product of constants from the monic equations. |
| 26 | VeryDense | 5 | Both lists of equivalences are proved. The spectral converse uses Exercise 23. |
| 32 | Isolated | 30 | Nonnegative cones specify the orders on Δ for the quotient and Γ/Δ for the localization. |
| 33 | Prescribed | 12 | A unique least pair controls products. Extension to fractions fixes the same default at zero, with the valuation laws restricted to nonzero arguments as in Exercise 31. |

## Verification

From `books/atiyah-macdonald-introduction-to-commutative-algebra`, a
clean `lake build` with Lean 4.36.0-rc2 completed 7,600 jobs without
warnings. The previous book build directory was moved aside and the
pinned dependency caches were reused.

The full `#print axioms` audit matched all 1,516 book declarations,
including 457 private declarations. Chapter 5 contributed 186, of which
71 are in the seven new modules. The axiom union was exactly
`propext`, `Classical.choice` and `Quot.sound`. See the
[replay procedure](DONE-am-completions-codex.md).

All 107 Lean sources passed the scan for `sorry`, `admit`,
`native_decide` and standalone `axiom`. Ledger numbering and counts
were checked by chapter. `git diff --check 10f2c719` passed.

DONE
