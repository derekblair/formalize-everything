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

# Chapter 2 exercises

Source S1, printed pp. 20–35. Names below are relative to
`AtiyahMacdonald.Chapter02`. All **3 inline exercises proved**.

| Item | Topic | Status | Lean names |
|---|---|---|---|
| 2.2 | Annihilator of a sum and colon as a quotient annihilator | Proved | Exercises.annihilators |
| 2.15 | Associativity across a bimodule | Proved | insertMiddle, exchange, exchangeTwice, bimoduleAssoc, bimoduleAssoc_apply |
| 2.20 | Flatness under extension of scalars | Proved | flatExtension |

In 2.15, commute the first two factors before forming the outer product.
This puts the bimodule first, so its B-action gives the tensor product
its B-module structure. The result on pure tensors specifies the map.
The two commutation instances express the same law in opposite orders
(`SMulCommClass.symm`). No map between the rings is assumed.

## Exercises on pp. 31–35

**22 proved, 6 queued** out of 28. Names are in the `Exercises` namespace.
The source's direct limit construction starts at 14. We count that entry
once, in line with the inventory.

| No. | Topic | Status | Proof or remaining work |
|---|---|---|---|
| 1 | Coprime cyclic factors | Proved | exercise01 uses Bézout on pure tensors |
| 2 | Tensor with a residue ring | Proved | exercise02 |
| 3 | Vanishing over a local ring | Proved | exercise03 reduces both factors to the residue field |
| 4 | Flatness of a direct sum | Proved | exercise04 |
| 5 | Polynomial algebra is flat | Proved | exercise05 |
| 6 | Polynomials with module coefficients | Proved | exercise06 uses the polynomial module and its polynomial-linear equivalence |
| 7 | Extension of prime and maximal ideals to polynomials | Proved | exercise07 gives primality and strict containment in the constant-term preimage |
| 8 | Flat tensor products and towers | Proved | exercise08a, exercise08b |
| 9 | Finite generation in an extension | Proved | exercise09 |
| 10 | Surjectivity detected modulo a Jacobson ideal | Proved | exercise10 tests the composite into the target quotient, equivalent since the source projection is onto |
| 11 | Free ranks under isomorphisms, surjections and injections | Proved | exercise11, including the affirmative answer for injections |
| 12 | Kernel of a surjection to a finite free module | Proved | exercise12 |
| 13 | Split embedding after restriction and extension | Proved | exercise13 gives a complement over the original ring |
| 14 | Direct sum quotient construction | Proved | exercise14 verifies compatibility for Module.DirectLimit |
| 15 | Representatives and eventual zero | Proved | exercise15 |
| 16 | Universal property | Proved | exercise16 gives the unique mediating map |
| 17 | Directed unions and finite submodules | Proved | exercise17, exercise17Finite |
| 18 | Maps of systems | Proved | exercise18 |
| 19 | Exactness of directed limits | Proved | exercise19 |
| 20 | Tensor commutes with a directed limit | Proved | exercise20 |
| 21 | Ring structure and detection of the zero ring | Proved | identifyLimit, exercise21, exercise21Zero identify the additive limit with the ring limit compatibly on every component |
| 22 | Nilradicals and domains under directed limits | Proved | nilTransition, exercise22, exercise22Domain |
| 23 | Tensor product of an arbitrary family of algebras | Queued | Construct the finite-subset transition homomorphisms and verify coherence before forming the algebra limit |
| 24 | Flatness via higher Tor and first Tor | Queued | Relate module-level tensor exactness to derived functors and the long exact sequence |
| 25 | Flatness in a short exact sequence with flat quotient | Queued | Requires the kernel and extension arguments for flat modules, or the Tor criterion from 24 |
| 26 | First Tor tested on finitely generated ideals | Queued | Identify first Tor for the cyclic quotient with the kernel in the ideal tensor criterion |
| 27 | Absolute flatness and splitting ideals | Queued | Prove the principal-to-finite ideal step and connect idempotent generators to the tensor test |
| 28 | Examples and consequences of absolute flatness | Queued | Apply 27 to both examples, quotients, local rings and nonunits |
