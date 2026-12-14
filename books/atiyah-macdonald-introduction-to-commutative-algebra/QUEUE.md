# Chapter 1 exercises

IDs in the second table refer to the [end-of-chapter inventory](EXERCISE_INVENTORY.md#chapter-1-rings-and-ideals).
A proved row covers the whole numbered exercise. Names below are relative
to `AtiyahMacdonald.Chapter01`.

## Inline exercises

All **3 proved** in `Chapter01Inline.lean`, namespace `Inline`.

| Item | Topic | Status | Lean names |
|---|---|---|---|
| 1.12 | Five ideal quotient laws | Proved | colonLaws |
| 1.13 | Six radical laws | Proved | radicalLaws |
| 1.18 | Extension and contraction for five ideal operations, including closure | Proved | mapLaws, comapLaws, closureLaws |

## Exercises on pp. 10–16

Of **28** exercises, **16 proved as printed**, **2 with counterexamples and nonzero versions proved**, **10 queued**.
The namespace is `Exercises` in `Chapter01Exercises.lean`.

| No. | Topic | Status | Proof or remaining work |
|---|---|---|---|
| 1 | Units and nilpotents | Proved | exercise01 |
| 2 | Polynomial criteria | Proved | exercise02 uses the coefficient ideal for primitivity and McCoy’s theorem for zero-divisors |
| 3 | Several variables | Queued | Extend all four criteria, including the scalar annihilator argument, to multivariate polynomials |
| 4 | Polynomial radicals | Proved | exercise04 |
| 5 | Power series | Queued | Resolve the nilpotence converse and prove all five claims including the maximal ideal generators |
| 6 | Idempotents outside the nilradical | Proved | exercise06 |
| 7 | Power identities | Proved | exercise07 |
| 8 | Minimal primes | Proved | exercise08 |
| 9 | Radical ideals | Proved | exercise09 |
| 10 | Unique prime | Counterexample | exercise10Obstruction and exercise10 for nonzero rings |
| 11 | Boolean rings | Proved | exercise11 states the two-element field property by exhaustion by 0 and 1 in a field |
| 12 | Local idempotents | Proved | exercise12 |
| 13 | Algebraic closure | Queued | Formalize Artin’s simultaneous root adjunction and iteration, including properness at each step |
| 14 | Ideals of zero-divisors | Counterexample | exercise14Obstruction and exercise14 for nonzero rings |
| 15 | Closed sets | Proved | exercise15 |
| 16 | Spectrum pictures | Queued | Give explicit point and specialization descriptions for all five examples |
| 17 | Basic opens | Proved | exercise17 |
| 18 | Point closures | Proved | exercise18 |
| 19 | Irreducibility | Proved | exercise19 |
| 20 | Components | Proved | exercise20, exercise20Spectrum |
| 21 | Spectral maps | Queued | Include all seven parts, especially the final bijection that fails to be a homeomorphism |
| 22 | Products and disconnectedness | Proved | exercise22Product, exercise22, exercise22Local. Disconnected means admitting a nontrivial clopen partition. The empty spectrum has no such partition |
| 23 | Boolean spectra | Proved | exercise23 |
| 24 | Boolean lattices | Queued | Verify the two constructions and their inverse laws |
| 25 | Stone representation | Queued | Transport the Boolean spectrum result along the lattice correspondence of 24 |
| 26 | Continuous functions | Queued | Prove the maximal ideal classification and recover the topology |
| 27 | Affine varieties | Queued | Develop the coordinate ring and point correspondence for the given base field |
| 28 | Regular maps | Queued | Build on 27 to compare maps with homomorphisms of coordinate rings |
