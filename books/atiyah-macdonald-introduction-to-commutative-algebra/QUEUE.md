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

Of **28** exercises, **26 proved as printed**, **2 with counterexamples and nonzero versions proved**, **0 queued**.
The namespace is `Exercises` in `Chapter01Exercises.lean`, `Chapter01Several.lean`, `Chapter01Series.lean`, `Chapter01Artin.lean`, `Chapter01Pictures.lean`, `Chapter01Spectral.lean`, `Chapter01Stone.lean`, `Chapter01Functions.lean` and `Chapter01Affine.lean`.

| No. | Topic | Status | Proof or remaining work |
|---|---|---|---|
| 1 | Units and nilpotents | Proved | exercise01 |
| 2 | Polynomial criteria | Proved | exercise02 uses the coefficient ideal for primitivity and McCoy’s theorem for zero-divisors |
| 3 | Several variables | Proved | exercise03, scalarAnnihilator, mvPrimitive |
| 4 | Polynomial radicals | Proved | exercise04 |
| 5 | Power series | Proved | exercise05, exercise05Converse (the converse is a question) |
| 6 | Idempotents outside the nilradical | Proved | exercise06 |
| 7 | Power identities | Proved | exercise07 |
| 8 | Minimal primes | Proved | exercise08 |
| 9 | Radical ideals | Proved | exercise09 |
| 10 | Unique prime | Counterexample | exercise10Obstruction and exercise10 for nonzero rings |
| 11 | Boolean rings | Proved | exercise11 states the two-element field property by exhaustion by 0 and 1 in a field |
| 12 | Local idempotents | Proved | exercise12 |
| 13 | Algebraic closure | Proved | Artin.step_spec, Artin.descend, Artin.unionClosed, Artin.exercise13 |
| 14 | Ideals of zero-divisors | Counterexample | exercise14Obstruction and exercise14 for nonzero rings |
| 15 | Closed sets | Proved | exercise15 |
| 16 | Spectrum pictures | Proved | exercise16PID, exercise16Base, exercise16Lines, polynomialFiber, exercise16Plane |
| 17 | Basic opens | Proved | exercise17 |
| 18 | Point closures | Proved | exercise18 |
| 19 | Irreducibility | Proved | exercise19 |
| 20 | Components | Proved | exercise20, exercise20Spectrum |
| 21 | Spectral maps | Proved | exercise21, exercise21vii |
| 22 | Products and disconnectedness | Proved | exercise22Product, exercise22, exercise22Local. Disconnected means admitting a nontrivial clopen partition. The empty spectrum has no such partition |
| 23 | Boolean spectra | Proved | exercise23 |
| 24 | Boolean lattices | Proved | exercise24 |
| 25 | Stone representation | Proved | stoneIso, exercise25 |
| 26 | Continuous functions | Proved | pointIdeal, exercise26 |
| 27 | Affine varieties | Proved | value_coord, evalIdeal, exercise27 |
| 28 | Regular maps | Proved | regularOfHom_bijective, exercise28 |

## Exercise 16 · Specialization diagrams

An arrow points from a point to a distinct point in its closure. Each
branch in a row represents a family of arrows. Generators differing by
a unit label the same point.

```text
Spec ℤ       (0) ──→ (p)                 p a positive prime
Spec ℝ       (0)
Spec ℂ[x]    (0) ──→ (x − a)             a complex
Spec ℝ[x]    (0) ─┬→ (x − a)             a real
                  └→ (q)                 q irreducible quadratic

Spec ℤ[x]                    generic fiber over (0)
                    (0) ─────────────────→ (g)
                     │                       │
                     ↓                       ↓
                    (p) ─────────────────→ (p, h)
                             fiber over (p)
```

In the last diagram g is primitive and irreducible over ℚ. The right
arrow exists precisely when the irreducible h over 𝔽p divides g modulo p.
There is a row for each prime p. Include transitive arrows. In Lean
`polynomialFiber` identifies every row with the spectrum of a polynomial
ring over the residue field. `exercise16PID` describes the points within
each row. `exercise16Plane` tests every arrow by divisibility of the images
of all integer polynomials, without choosing integral representatives.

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

# Chapter 3 exercises

S1, printed pp. 37 and 43–49. Names are relative to
`AtiyahMacdonald.Chapter03`. The unnumbered exercise on p. 37 is
**proved** by `fractionOperations`. Both formulas compute operations
in the commutative ring on equivalence classes.

Of 30 end exercises, **13 proved, 2 with counterexamples, 15 queued**.
A counterexample takes precedence in the count even when other parts
are proved. Exercise 5 asks whether an implication holds, so its negative
answer counts as a proof.

| No. | Topic | Status | Proof or remaining work |
|---|---|---|---|
| 1 | Finite module vanishing | Proved | exercise01 uses 3.14 and the unit ideal test |
| 2 | Nakayama without determinants | Queued | Show the extended ideal lies in the Jacobson radical and track the determinant-free argument back to 2.5 |
| 3 | Successive localizations | Proved | exercise03 uses the join for the product of multiplicative sets |
| 4 | Localization through a map | Proved | exercise04 identifies the module and ring constructions over the localized base |
| 5 | Reducedness and domains | Proved | exercise05, exercise05Domain. The zero ring has no primes and is not a domain |
| 6 | Maximal sets avoiding zero | Proved | primeEnvelope, exercise06, exercise06Exists |
| 7 | Saturation | Proved | outsideSaturation, exercise07, exercise07Least, exercise07Translate. For 1 + I take the preimage of the units modulo I |
| 8 | Comparing nested sets | Proved | exercise08 gives all five criteria for the canonical map |
| 9 | Total fractions | Proved | exercise09 includes the union of primes, minimal primes, greatest set, regular elements and bijectivity |
| 10 | Absolute flatness | Queued | Connect the all-modules definition to fields at maximal ideals and transport across localization |
| 11 | Zero-dimensional spectra | Queued | Relate absolute flatness of the reduction to maximality and prove the separation and disconnectedness claims |
| 12 | Torsion | Queued | Establish the four functorial and fraction field statements for the same submodule |
| 13 | Torsion and localization | Queued | Compare torsion submodules across scalar rings before applying the local test |
| 14 | Vanishing above an ideal | Proved | exercise14 adds each element's annihilator to the ideal |
| 15 | Generators of a finite free module | Counterexample | exercise15 proves independence given spanning. exercise15Bound and exercise15Obstruction cover the cardinality claim below |
| 16 | Faithful flatness | Proved | exercise16 gives all five tests. Module quantifiers use the maximum of the two ring universes as in Mathlib's tensor criterion |
| 17 | Descent of flatness | Proved | exercise17 compares the two tensor maps inside the further scalar extension |
| 18 | Local spectra under flat maps | Proved | exercise18 uses the canonical algebra at a prime over its contraction |
| 19 | Support | Queued | Assemble all eight identities including arbitrary direct sums and inverse image under base change |
| 20 | Spectral maps | Queued | Complete both implications and the converse question with an explicit example |
| 21 | Localizations and fibers | Queued | Check the restriction diagrams and topological identification with the residue field fiber |
| 22 | Local spectra and neighborhoods | Proved | exercise22 identifies the image by specialization |
| 23 | Structure presheaf | Queued | Build coherent restrictions independent of generators and identify the stalk |
| 24 | Gluing | Queued | Requires the restriction maps in 23 and descent for a basic-open cover |
| 25 | Spectrum of a tensor product | Counterexample | exercise25Obstruction rules out the printed map. The corrected image equality remains queued pending the fiber calculation in 21 |
| 26 | Direct limits | Queued | Compare fibers with the directed limit using 21 and Chapter 2 |
| 27 | Constructible closed sets | Queued | Requires the infinite coproduct in Chapter 2 Exercise 23 and the image identities in 25–26 |
| 28 | Constructible topology | Queued | Compare the clopen-generated topology to the closed sets in 27 |
| 29 | Spectral maps in the constructible topology | Queued | Apply the compact Hausdorff description from 28 to prove closedness |
| 30 | Agreement with Zariski | Queued | Combine the separation criterion of 11 with 28 |

## Source obstructions

In 15, over ℤ/1 the empty set spans the one-coordinate free module.
The lower bound therefore needs a nonzero ring. The formal bound treats
finite sets, the only possible counterexamples to a finite lower bound.
The spanning hypothesis and independence in the first assertion together
give a basis even over the zero ring.

In 25 (printed p. 48), take both maps to be the identity of ℤ. Under
ℤ ⊗ ℤ ≃ ℤ the displayed assignment becomes squaring. It sends 1 + 1
to 4 while adding the two images gives 2. Thus it cannot induce the
stated spectral map. The canonical algebra map would send x to
f(x) ⊗ 1 = 1 ⊗ g(x).

# Chapter 4 exercises

[Inventory](EXERCISE_INVENTORY.md#chapter-4-primary-decomposition), pp. 55–58.
Of **23** exercises, **8 proved**, **1 with a counterexample**, **14 queued**.
Names are relative to `AtiyahMacdonald.Chapter04.Exercises`.
For exercises 1 and 12, use `Chapter04.reduceDecomposition` first if the
given decomposition is redundant.

| No. | Topic | Status | Proof or remaining work |
|---|---|---|---|
| 1 | Irreducible components | Proved | exercise01 transfers finiteness through quotient primes |
| 2 | Radical ideals | Proved | exercise02 excludes embedded primes directly |
| 3 | Absolute flatness | Proved | exercise03 uses the equational criterion on a residue field |
| 4 | Primary ideal in ℤ[t] | Queued | Separate the proposed ideal from every maximal ideal power by coefficient tests |
| 5 | Three-variable example | Queued | Compute the monomial intersection and supply witnesses for irredundancy |
| 6 | Continuous functions | Queued | Construct arbitrarily large families of disjointly supported nonzero functions |
| 7 | Polynomial extension | Queued | Lift the zero-divisor criterion through polynomial quotients and reflect irredundancy |
| 8 | Coordinate primes | Queued | Apply 7 repeatedly after identifying the initial coordinate subring |
| 9 | Primes minimal over annihilators | Queued | Compare the minimal-over-annihilator definition with radical colons and prove localization compatibility |
| 10 | Localization kernels | Queued | Relate the kernel radical to minimality and prove separation using the primes in 9 |
| 11 | Least primary ideals | Queued | Pass 10 to minimal primes and characterize the intersection using isolated components |
| 12 | Saturation | Proved | exercise12, finiteSaturations |
| 13 | Symbolic powers | Counterexample | symbolicPrimary, symbolicComponent, symbolicProduct prove (i)–(iii), symbolicObstruction refutes (iv) |
| 14 | Maximal colons | Proved | exercise14 proves primality without decomposability |
| 15 | Isolation by one element | Proved | exercise15 selects by avoidance of f and bounds the exponents uniformly |
| 16 | Localization | Proved | exercise16 applies 4.9 to a contraction |
| 17 | Condition L1 | Queued | Construct a maximal complementary ideal and justify the limit stages of the intersection argument |
| 18 | L1 and L2 | Queued | Use 17 and prove termination from stabilization of saturations |
| 19 | Prescribed primes | Queued | Inductively choose primary ideals retaining irredundancy at earlier primes |
| 20 | Module radical | Queued | Identify the quotient annihilator and translate the full list of radical identities |
| 21 | Primary submodules | Queued | Derive the primary ideal and colon tests from the quotient endomorphism criterion |
| 22 | Module uniqueness | Proved | exercise22 also identifies the primes of zero in the quotient |
| 23 | Module versions of 4.6–4.11 | Queued | Transfer the zero-divisor and localization arguments, including both minimality checks |

## Exercise 13(iv)

The printed right side tests the symbolic power for primarity. For a
counterexample take the trivial square-zero extension R = ℤ ⋉ (ℤ/2)
and P the kernel of projection to ℤ. Then P is prime and P² = 0.
The element (2,0) lies outside P and kills (0,1), so (0,1) belongs
to the second symbolic power but is nonzero. Part (i) still gives
P-primarity of the symbolic power. The separate theorem
`ordinaryPowerCriterion` proves the equivalence with primarity of
the **ordinary** power for positive exponents.

# Chapter 5 exercises

Source S1, printed pp. 67–73. Of **35 units, 25 proved, 9 queued and 1
refuted as printed**. The corrected version of 31 is separate. All names
are relative to `AtiyahMacdonald.Chapter05`.

| Exercise | Topic | Status | Declaration or remaining work |
|---|---|---|---|
| 1 | Closed spectral map | Proved | exercise01 |
| 2 | Extending maps to algebraically closed fields | Proved | exercise02, liftQuotient |
| 3 | Base change along an algebra map | Proved | exercise03 uses induction on tensors for the actual map f ⊗ id |
| 4 | Localization at one maximal ideal upstairs | Queued | Verify the proposed polynomial example with distinct points and exclude integrality of the extra inverse |
| 5 | Reflection of units and contraction of the Jacobson radical | Proved | exercise05 |
| 6 | Finite products | Proved | exercise06 multiplies a finite family of monic witnesses |
| 7 | Multiplicatively closed complement | Proved | exercise07 |
| 8 | Monic factors, both cases | Proved | exercise08 works for arbitrary commutative rings |
| 9 | Polynomial extension of the closure | Proved | exercise09 gives the coefficientwise criterion |
| 10 | Going up and down versus topology | Queued | Prove both implications from closed or open maps and both equivalences with surjectivity on the specified spectra |
| 11 | Flat maps | Proved | exercise11 uses the one-step going-down property, iterated by extendChain |
| 12 | Finite group invariants | Queued | Mathlib gives integrality via Algebra.IsInvariant.isIntegral. The extended action and localization isomorphism remain |
| 13 | Prime orbits and finiteness | Proved | exercise13 identifies each orbit with the whole fiber over the invariant ring |
| 14 | Galois stability and fixed elements | Proved | exercise14 |
| 15 | Finite fibers of normalization | Queued | Handle inseparability and descent from a normal extension without a module-finiteness assumption |
| 16 | Noether normalization | Queued | The general existence theorem in Mathlib does not supply the linear choices and geometric projection requested for infinite and algebraically closed fields |
| 17 | Nonempty affine sets and maximal ideals | Proved | exercise17and19, pointIdeal |
| 18 | Field-algebra lemma | Proved | finiteFieldExtension |
| 19 | Deduction of 17 from 18 | Proved | exercise17and19 applies finiteFieldExtension to the residue field and gives explicit coordinate generators |
| 20 | Relative normalization | Queued | Descend both an independent family and the integral equations to a single principal localization |
| 21 | Extension after removing a closed subset | Proved | exercise21, clearGenerators |
| 22 | Vanishing Jacobson radical | Proved | exercise22 |
| 23 | Three Jacobson criteria | Proved | exercise23, jacobsonOfStrict |
| 24 | Integral and finite-type extensions, integer and field cases | Proved | exercise24, exercise24Int, exercise24Field |
| 25 | Finite-type fields over a Jacobson ring | Proved | exercise25 tests closed points after localization in the converse |
| 26 | Very dense subsets and spectra | Queued | Supply the three general topological equivalences and the converse from locally closed singletons |
| 27 | Maximality under domination | Proved | exercise27 |
| 28 | Ordered ideals, localization and quotient | Proved | exercise28 |
| 29 | Valuation overrings | Proved | exercise29 identifies the overring inside the field with the localization at a prime |
| 30 | Ordered quotient group | Proved | exercise30 constructs the order on the quotient by the unit group. See the domain convention below |
| 31 | Ring from an additive valuation | Refuted | exercise31Obstruction, corrected exercise31WithZero |
| 32 | Isolated subgroups | Queued | Establish the prime correspondence and identify both induced value groups |
| 33 | Prescribed value groups | Queued | Prove the least-support multiplication rule for the group algebra and extend uniquely to fractions |
| 34 | Closed spectral maps to a valuation base | Proved | exercise34 contracts a maximal ideal containing the kernel |
| 35 | Universal closedness | Proved | exercise35 uses polynomial base change for the converse with no restriction on minimal primes |

## Exercises 30 and 31

On p. 72 the value map is defined on the multiplicative group. The
sum inequality has a left side in that group only for nonzero sums.
In 30 the variable z represents the sum as a unit. For a zero sum
one can instead use the extended value at zero, where the inequality
is automatic. Mathlib uses a multiplicative valuation with the opposite
order, so the proof reverses that order on the quotient.

In 31 the stated set lies in the nonzero elements of the field. Even the
constant-zero additive valuation gives the whole multiplicative group,
which lacks the additive identity. Taking 1 and −1 also exhibits failure
of closure under addition. The obstruction holds over every field.
The corrected theorem includes zero and requires the valuation laws only
where their arguments are nonzero. It does not depend on any chosen value
of v at zero.

## Chapter 6 exercises

S1, pp. 78–79. **12 proved, 0 queued.** Names are relative to
`AtiyahMacdonald.Chapter06`. Negative answers are proved by counterexample
and counted with the positive part of their exercise.

| Exercise | Topic | Status | Lean proof |
|---|---|---|---|
| 1 | Endomorphism criteria | Proved | exercise01 gives bijectivity in both cases |
| 2 | Maximal finitely generated submodules | Proved | exercise02 uses well-foundedness on their subtype |
| 3 | Quotient by an intersection | Proved | exercise03 embeds the quotient into the product for both conditions |
| 4 | Annihilator quotient | Proved | exercise04Noetherian embeds into endomorphisms. exercise04Artinian disproves the analogue over a discrete valuation ring |
| 5 | Subspaces and quasi-compactness | Proved | exercise05 gives both conclusions without separation assumptions |
| 6 | Compactness criteria | Proved | exercise06 compares open sets and arbitrary subsets |
| 7 | Irreducible decomposition | Proved | exercise07 gives a finite closed cover and finiteness of components |
| 8 | Noetherian spectrum | Proved | exercise08Forward and exercise08Converse use a square-zero extension by an infinite-dimensional vector space for the negative direction |
| 9 | Minimal primes | Proved | exercise09 gives finiteness of the set of minimal ideals among primes |
| 10 | Support | Proved | exercise10 identifies the closed support with the image of the spectrum of the annihilator quotient |
| 11 | Closed spectral maps | Proved | exercise11 translates going up to lifting specializations, then decomposes closed subsets into finitely many point closures |
| 12 | ACC on primes | Proved | exercise12Forward and exercise12Converse use an infinite product of rational fields to refute the converse |

In Exercise 4 let A be a discrete valuation ring with fraction field K.
A proper submodule of K/A misses some class x. By comparability it lies
in the cyclic submodule generated by x, a quotient of A modulo a nonzero
denominator. Thus a descending chain stabilizes once it leaves the top.
The annihilator is zero, and A is a domain that is not a field. The Lean
example instantiates this argument with rational formal power series.

In Exercise 11 the one-step form of going up suffices. Iterating it
extends any nonempty prescribed chain prefix. Conversely a two-term
chain tests exactly this step. Above a contracted prime, every larger
prime contains the kernel, so passing to the image ring leaves these
comparisons unchanged.

# Chapter 7 exercises

Source S1, pp. 84–88 (PDF 93–97). All 27 [inventory entries](EXERCISE_INVENTORY.md#chapter-7-noetherian-rings)
are accounted for. **17 proved as printed, 1 refuted as printed and
proved for proper ideals, 9 queued.** Names are relative to
`AtiyahMacdonald.Chapter07`.

| Exercise | Topic | Status | Lean name or remaining work |
|---|---|---|---|
| 7.1 | Maximal ideals among those lacking finite generators, and Cohen's criterion | proved | exercise01 |
| 7.2 | Nilpotent power series | proved | exercise02 |
| 7.3 | Irreducibility, primary ideals, saturation and stationary colons | refuted as printed, proved for proper ideals | exercise03Exception, exercise03 |
| 7.4 | Five complex function rings | queued | Formalize the pole and convergence conditions and the two derivative-defined subrings before classifying them. |
| 7.5 | Finite group invariants | proved | exercise05 |
| 7.6 | Fields finitely generated as rings | proved | exercise06 |
| 7.7 | Finite subfamily of defining equations | proved | exercise07 |
| 7.8 | Descent from the polynomial ring | proved | exercise08 |
| 7.9 | Local Noetherianity with finite maximal support | proved | exercise09 |
| 7.10 | Polynomial module over a general base | queued | A Noetherian module need not have a Noetherian base. Pass to the quotient by its annihilator and transport the polynomial action, or prove a module version of the basis theorem. |
| 7.11 | Localizations at all primes do not suffice | proved | exercise11 |
| 7.12 | Faithfully flat descent | proved | exercise12 |
| 7.13 | Noetherian fibers on spectra | proved | exercise13 |
| 7.14 | Strong Nullstellensatz | proved | exercise14 |
| 7.15 | Four local freeness tests | queued | Relate the first Tor group over the residue field to the kernel of the tensor map from the maximal ideal. The flat-to-free implication alone is insufficient. |
| 7.16 | Flatness and local freeness | proved | exercise16 |
| 7.17 | Primary decomposition for submodules | proved | exercise17 |
| 7.18 | Element annihilators, cyclic submodules and prime filtration | proved | exercise18, exercise18Filtration |
| 7.19 | Irreducible decompositions of ideals and submodules | queued | Prove the exchange argument with multiplicities. Equality of the associated prime sets loses repeated radicals. |
| 7.20 | Boolean combinations of opens and density | queued | Construct the finite union normal form for arbitrary spaces. Mathlib uses retrocompact opens, which can restrict the generators here. |
| 7.21 | Constructibility on irreducible closed subsets | queued | Prove the relative density criterion by induction on closed subsets, including the reduction to the irreducible case. |
| 7.22 | Openness on irreducible closed subsets | queued | Show the relative interior condition at every nonempty intersection forces openness by closed-set induction. |
| 7.23 | Constructible images | proved | exercise23 |
| 7.24 | Openness equivalent to going down | proved | exercise24 |
| 7.25 | Openness for flat finite type maps | proved | exercise25 |
| 7.26 | Grothendieck group of finite modules | queued | Build the exact-sequence quotient and prove universality, generation, the PID computation and functorial restriction. |
| 7.27 | Grothendieck ring of finite flat modules | queued | Requires the preceding quotient, tensor operations on classes, the local calculation, extension of scalars and the projection formula. |

In 7.3 the unit ideal of ℤ meets the printed irreducibility condition
and both colon tests, but fails primaryness. See the discussion of
Lemma 7.12 in PROGRESS.md. In 7.6 Chapter 5 supplies the Jacobson
property of ℤ. Module finiteness and a nonzero integer in the kernel
then give a finite torsion group. In 7.9 the bound on stabilization
indices is taken over just the maximal ideals containing one nonzero
element. In 7.11 the product of countably many copies of ℚ has field
localizations and a nonstationary chain of coordinate ideals.

In 7.13 and 7.23–25 an algebra structure encodes the ring map.
For 7.23–25 finite type implies finite presentation over the given
Noetherian base. Both spectra are Noetherian, so all opens are
retrocompact and Mathlib's constructible sets agree with the book's.
In 7.24 the reverse implication uses the finite cover of each fiber
closure by closures of its minimal points.

# Chapter 8 exercises

S1, pp. 91–92 (PDF 100–101). Six exercises, four proved and two
queued. Names are relative to `AtiyahMacdonald.Chapter08.Exercises`.

| Exercise | Topic | Status | Proof or remaining work |
|---|---|---|---|
| 1 | Replacing primary components by symbolic powers | Proved | eventualContainment, replacements, embeddedPowers, infiniteDecompositions |
| 2 | Discrete spectrum of a Noetherian ring, with or without explicit finiteness | Proved | discreteSpectrum |
| 3 | Artinian finite-type algebras over a field | Proved | finiteAlgebra |
| 4 | Discrete fibers, finite fiber algebras and finite fibers | Proved | fibers, finiteIntegral, integralCounterexample |
| 5 | Uniform bound for the normalization projection | Queued | Chapter 5 Exercise 16 still needs the geometric projection. Exercise 4 gives individual finiteness. A uniform bound needs a comparison of point counts with the size of a single module generating family after base change. |
| 6 | Bounded lengths and equal maximal lengths of primary chains | Queued | Transport the interval of primary ideals by localization at the radical to the submodule lattice of the local quotient. Prove that this correspondence preserves maximal chains before applying Chapter 6 length theory. |

Exercise 1 uses Chapter 4's saturation definition. Shrinking one
component with unchanged radical preserves minimality by first
uniqueness. Isolated components are fixed by second uniqueness.
For an embedded prime, localization gives strictly decreasing powers,
and contraction gives an injective family of replacements.

In Exercise 4 the algebra structure specifies the ring map. The final
question has two readings. With finite type retained, integrality
already implies finiteness. Without finite type, an algebraic closure
of a finite field gives an integral extension with singleton spectrum
and infinite vector space dimension. Both readings are formalized.

# Chapter 9 exercises

S1, printed p. 99 (PDF 108). Of the [nine exercises](EXERCISE_INVENTORY.md#chapter-9-discrete-valuation-rings-and-dedekind-domains),
**7 are proved as printed, 1 has a proved correction and obstruction,
and 1 is queued**. Names are relative to `AtiyahMacdonald.Chapter09.Exercises`.

| Exercise | Topic | Status | Lean names or remaining work |
|---|---|---|---|
| 1 | Localization and class groups | Proved with correction | localizationCases, classSurjection, zeroDenominator |
| 2 | Multiplication of polynomial content ideals | Proved | gauss |
| 3 | Noetherian valuation rings other than fields | Proved | valuationCriterion |
| 4 | Principal maximal ideal and separated powers in a local nonfield domain | Proved | separated |
| 5 | Flatness and torsion-freeness of finite modules | Proved | flatCriterion |
| 6 | Classification of finite torsion modules | Queued | Decompose into primary summands, transport the local PID decompositions back to the base ring and prove uniqueness of the multiset of prime powers. The local PID result alone does not supply these steps. |
| 7 | Principal quotient ideals and two generators | Proved | quotientPrincipal, twoGenerators |
| 8 | Both ideal distributivity laws | Proved | distributivity |
| 9 | Pairwise compatibility criterion for simultaneous congruences | Proved | compatible |

Exercise 1 uses a multiplicatively closed set. Chapter 3 allows such a
set to contain zero. Taking the whole ring gives the zero localization,
which is neither a domain nor a field. For sets avoiding zero,
`localizationCases` separates the fraction field from the dimension-one
case. Extension induces a surjection on class groups even without the
additional restriction on the set in the second part. Contracting a
nonzero integral representative gives a preimage.

# Completions exercises · printed Chapter 10 · FE #202

S1 pp. 113–115, PDF 122–124. **5 proved, 7 queued** out of 12.
Names are relative to `AtiyahMacdonald.Completions`. Each row covers
the entire numbered exercise.

| Exercise | Topic | Status | Lean names or remaining work |
|---|---|---|---|
| 10.1 | Failure of right exactness | Queued | Compute both completions of the direct sum of cyclic groups, including the product arising from the induced filtration. |
| 10.2 | Derived inverse limit | Queued | Requires the tower from 10.1 and a cokernel calculation for the difference map on its product. |
| 10.3 | Krull intersection and support | Proved | exercise10_3_kernel, exercise10_3_support |
| 10.4 | Regular elements and domains | Proved | exercise10_4, exercise10_4_counterexample. The class of 3 modulo 6 lifts to a nontrivial idempotent in the completion of ℤ. |
| 10.5 | Successive completions | Queued | Construct the comparison through the two-index quotient system and prove cofinality for the sum ideal. |
| 10.6 | Closed maximal ideals | Proved | exercise10_6 |
| 10.7 | Faithfully flat completion | Proved | exercise10_7 |
| 10.8 | Convergent series | Queued | Needs the convergent local algebra, its completion comparison and flat descent along the analytic inclusion. |
| 10.9 | Hensel factorization | Queued | The simple-root API used in 10.4 does not supply lifts of arbitrary coprime monic factors. A polynomial correction argument is needed. |
| 10.10 | Root lifting and formal branches | Queued | Requires the simple-root specialization, a 7-adic square root and a two-variable evaluation argument in formal series. |
| 10.11 | Converse to 10.26 | Queued | Needs a non-Noetherian local example with both Noetherian completion and module finiteness of that completion. |
| 10.12 | Faithful flatness of power series | Proved | exercise10_12. Flatness passes through the polynomial completion and constant coefficients detect proper extended ideals. |

# Dimension Theory exercises · FE #200 · Chapter10 modules

The brief names Dimension Theory, which is Chapter 11 in S1. These are
the seven [source exercises](EXERCISE_INVENTORY.md#chapter-11-dimension-theory)
on pp. 125–126. **3 proved, 4 queued.** Names are relative to
`AtiyahMacdonald.Chapter10`. The separate Completions exercises are
outside this topic.

| S1 exercise | Topic | Status | Lean name or remaining work |
|---|---|---|---|
| 11.1 | Hypersurface nonsingularity | Queued | Relate the cotangent class of the defining polynomial at a translated point to its partial derivatives, then compute the rank after quotient and localization. Dimension drop alone does not establish the criterion. |
| 11.2 | Complete ring over a parameter power-series subring | Queued | Extend the lowest homogeneous term argument to infinite series and lift a finite basis modulo the parameter ideal to module generators. The residue surjection in completeQuotient need not hold modulo the parameter ideal. |
| 11.3 | Arbitrary ground field | Proved | affineDimension proves the function-field formula for all maximal ideals over any field. |
| 11.4 | Nagata's Noetherian domain of infinite dimension | Queued | Establish prime avoidance for the infinite block family and Noetherianity after localization, then compute each surviving height. |
| 11.5 | Grothendieck-group series | Queued | Exercise 7.26's universal group remains open. The current induction uses integer-valued additive weights. The reformulation needs coefficients in the group with the polynomial variable acting by index shift. |
| 11.6 | Polynomial dimension bounds without Noetherianity | Proved | polynomialBounds |
| 11.7 | One and finitely many variables over a Noetherian ring | Proved | polynomialDimension |
