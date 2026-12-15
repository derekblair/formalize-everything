# Atiyah–Macdonald exercises through 5.10

[Draft PR #205](https://github.com/derekblair/formalize-everything/pull/205) · dominic · `am-exercises2-codex`

Base `82ea0d20`. Proof revision `7d7f3c556e864b5ea766452043c9da1ce49e0104`.
The launch footer showed GPT-6.3-Astra medium without fast mode.
The cached S1 PDF matched the inventory SHA-256.

## Scope and counts

This tranche resolved 16 queued exercises in order. It proved 4.4–4.11,
4.17–4.21, 4.23 and 5.4, and refuted 5.10(ii) with a proved correction.
Chapter 4 has no remaining queue. The next exercise is 5.12 on finite
group invariants. Crossed review on another machine is pending.

| Chapter | Proved | Counterexample | Queued | Total |
|---|---:|---:|---:|---:|
| 1 | 26 | 2 | 0 | 28 |
| 2 | 28 | 0 | 0 | 28 |
| 3 | 28 | 2 | 0 | 30 |
| 4 | 22 | 1 | 0 | 23 |
| 5 | 26 | 2 | 7 | 35 |
| 6 | 12 | 0 | 0 | 12 |
| 7 | 17 | 1 | 9 | 27 |
| 8 | 4 | 0 | 2 | 6 |
| 9 | 7 | 1 | 1 | 9 |
| 10 | 5 | 0 | 7 | 12 |
| 11 | 3 | 0 | 4 | 7 |
| Total | 178 | 9 | 30 | 217 |

Numbered results are unchanged. Inline exercises are excluded from the
end exercise totals above.

| Chapter | Propositions | Corollaries | Theorems | Lemmas | Total |
|---|---:|---:|---:|---:|---:|
| 4 | 6 | 1 | 2 | 2 | 11 |
| 5 | 9 | 8 | 4 | 3 | 24 |

## Proof choices

- Exercise 4.8 covers any subset of coordinates and positive powers.
- In 4.17 a maximal overideal avoiding a given element is primary by L1.
  For 4.18, maximal complementary ideals and prime avoidance produce
  strictly decreasing saturations if no finite decomposition exists.
- Exercise 4.20 uses scalar colons for products, sums and powers.
  It also proves the inclusion for submodule sums and the equality for
  intersections. Exercise 4.23 treats arbitrary modules.
- Exercise 5.4 asks a question, so its negative answer counts as proved.
  Over ℚ[X² − 1] the inverse of X + 1 at 1 cannot be integral. Otherwise
  X + 1 would already be a unit in the intermediate localization that
  still admits evaluation at −1.
- Exercise 5.10 on p. 68 uses the image f(A) for going down. The quotient
  ℤ → ℤ/(2) satisfies that condition, yet the zero prime of ℤ has no lift.
  The proof recovers the equivalence over A and proves the implications
  for the image, including the full going-up equivalence.

## Verification

From `books/atiyah-macdonald-introduction-to-commutative-algebra`, the
clean `lake build` with Lean 4.36.0-rc2 completed all 7,582 jobs without
warnings. The book build directory was moved aside and pinned dependency
caches were reused. A repeat build passed after a comment edit.

The full `#print axioms` audit matched 1,445 declarations, including 426
private declarations. Chapter 4 contributed 178 and Chapter 5 contributed
115. The dependency union was exactly `propext`, `Classical.choice` and
`Quot.sound`. The replay procedure is in
[DONE-am-completions-codex.md](DONE-am-completions-codex.md).

All 100 Lean source files were scanned with no occurrences of `sorry`,
`admit`, `native_decide` or standalone `axiom`. The queue rows matched
each chapter and the overall totals. `git diff --check 82ea0d20` passed.

DONE
