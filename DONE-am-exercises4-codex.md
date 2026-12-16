# Atiyah–Macdonald exercises through 7.22

[Draft PR #207](https://github.com/derekblair/formalize-everything/pull/207) · dominic · `am-exercises4-codex`

Base `2f2ab8b0fa92ea0805fdca959fe75e9a2ddcba94`.
Verified proof revision `7ba9ab3ab25b6b8b2f6892618b7f77c4e5e0c636`.
The footer showed GPT-6.3-Astra medium without fast mode.
The private S1 PDF matched the inventory SHA-256. The new exercises
appear on printed pp. 84–87. Crossed review on another machine is pending.

## End exercises

Seven Chapter 7 exercises were proved in queue order. The book now has
**192 proved, 9 counterexamples and 16 queued** out of 217 end exercises.
The next exercise is 7.26, the Grothendieck group of finite modules.

| Chapter | Proved | Counterexample | Queued | Total |
|---|---:|---:|---:|---:|
| 1 | 26 | 2 | 0 | 28 |
| 2 | 28 | 0 | 0 | 28 |
| 3 | 28 | 2 | 0 | 30 |
| 4 | 22 | 1 | 0 | 23 |
| 5 | 33 | 2 | 0 | 35 |
| 6 | 12 | 0 | 0 | 12 |
| 7 | 24 | 1 | 2 | 27 |
| 8 | 4 | 0 | 2 | 6 |
| 9 | 7 | 1 | 1 | 9 |
| 10 | 5 | 0 | 7 | 12 |
| 11 | 3 | 0 | 4 | 7 |
| Total | 192 | 9 | 16 | 217 |

The starting counts were 185 proved, 9 counterexamples and 23 queued.
Inline exercises and numbered results are excluded.

- **7.4** gives yes, yes, no, yes, no. The two analytic rings are represented by germs and entire functions. Their membership criteria prove uniqueness of the series and the required radius conditions.
- **7.10** reduces scalars modulo the annihilator and transports the polynomial action.
- **7.15** uses the Chapter 2 free-resolution construction of first Tor, with the quotient test factored out of 2.26.
- **7.19** proves the exchange argument for modules and ideals, preserving multiplicities in the multiset of radicals.
- **7.20–22** use every open set as a Boolean generator. Closed-set induction proves the two criteria in Noetherian spaces.

## Verification

Ran `lake build` from `books/atiyah-macdonald-introduction-to-commutative-algebra`
with Lean 4.36.0-rc2 after moving aside the book build directory.
The pinned dependency caches were reused.

The clean book build passed all 7,610 jobs without warnings.
The axiom audit matched 1,619 of 1,619 declarations, including 524 private
declarations. The only axioms were `propext`, `Classical.choice` and
`Quot.sound`. All 112 Lean files passed the source scan for `sorry`,
`admit`, `native_decide` and standalone `axiom`.

Chapter 7 contributed 153 declarations. Comparing the full audit with
the preceding tranche identified 103 new declarations.

| Module | New declarations |
|---|---:|
| Chapter02Tor | 1 |
| Chapter07Analytic | 37 |
| Chapter07Constructible | 17 |
| Chapter07Exchange | 16 |
| Chapter07Jets | 30 |
| Chapter07Modules | 2 |

See the [audit replay procedure](DONE-am-completions-codex.md).
The ledger check verified numbering and counts in all 11 chapters.
`git diff --check 2f2ab8b` passed.

DONE
