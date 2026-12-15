# Chapter 1 · Rings and ideals

Source S1, pp. 2–10, verified against the SHA-256 in [the inventory](EXERCISE_INVENTORY.md).
Numbers 1.12, 1.13 and 1.18 are inline exercises. The remaining 15 results
comprise 12 propositions, one theorem and two corollaries.
Names are relative to `AtiyahMacdonald.Chapter01`.

| Item | Statement | Lean name | Status |
|---|---|---|---|
| 1.1 | Quotient ideals correspond by inverse image to ideals above the kernel | quotientIdeals | proved |
| 1.2 | Field iff only trivial ideals iff all maps to nonzero rings inject | fieldCriteria | proved |
| 1.3 | A nonzero ring has a maximal ideal | existsMaximal | proved |
| 1.4 | A proper ideal lies in a maximal ideal | maximalAbove | proved |
| 1.5 | A nonunit belongs to a maximal ideal | maximalContaining | proved |
| 1.6 | Locality from units outside a proper ideal or on 1 plus a maximal ideal | localOfOutside, localOfTranslate | proved |
| 1.7 | Nilpotents form an ideal with reduced quotient | nilpotents | proved |
| 1.8 | The nilradical is the intersection of all primes | nilradicalPrimes | proved |
| 1.9 | Jacobson membership by invertibility of every 1 − xy | jacobsonTest | proved |
| 1.10 | Coprime product, surjectivity and injectivity criteria for the residue map | coprimeProduct, residueSurjective, residueInjective | proved |
| 1.11 | Prime avoidance and prime containment of a finite intersection, including equality | primeAvoidance, primeIntersection, primeIntersectionEq | proved |
| 1.14 | Radical as intersection of overlying primes | radicalPrimes | proved |
| 1.15 | Zero-divisors as union of radicals of annihilators of nonzero elements | zeroDivisors | proved |
| 1.16 | Coprimality descends from radicals | coprimeOfRadicals | proved |
| 1.17 | Extension and contraction inequalities, triple identities, fixed points and inverse bijections | extensionContraction, contractedIff, extendedIff, idealEquiv | proved |

**15 stated, 15 proved, 0 held.** All rings are commutative with identity.
Maps are unital. Only 1.2 and 1.3 assume a nonzero source explicitly.

## Statement choices

- 1.1 gives an order isomorphism with contraction as its forward function.
- 1.2 combines Mathlib’s simple-order criterion with a kernel argument. The
  reverse implication tests maps in the source universe, which contains
  every quotient. `injectiveOfTrivialIdeals` proves the forward implication
  for targets in any universe.
- 1.6 derives locality by uniqueness of the maximal ideal. In (ii) the
  inverse modulo that ideal produces a product in its translate by 1.
- 1.7 uses the canonical nilradical ideal and proves its membership rule.
  In 1.9 the substitution −y converts Mathlib’s xy + 1 test to 1 − xy.
- 1.10 proves necessity of coprimality by lifting a tuple with residues
  0 and 1. The kernel formula works even for infinite families. In 1.11
  the finite index set may be empty.
- 1.15 uses the book’s nonzero witness convention, including zero as a
  zero-divisor precisely in nontrivial rings. The colon of zero by a
  singleton is the annihilator of the generated principal ideal.
- 1.17 uses the actual ranges of contraction and extension for the two
  sets. The equivalence acts by extension with contraction as inverse.

## Exercises and source exceptions

[QUEUE.md](QUEUE.md) tracks all 3 inline exercises and 28 exercises in the
final block. All 3 inline and 16 final exercises are proved as printed.
10 final exercises remain queued. Two more final exercises have both
formal counterexamples and proofs under a nonzero-ring hypothesis.

Page 1 permits the zero ring. On p. 11, Exercise 10(ii) holds there since
every element is nilpotent, while no prime exists and the reduced quotient
is not a field. On p. 12, Exercise 14 has no eligible ideal there. Even
zero has no nonzero annihilating witness. The declarations
`Exercises.exercise10Obstruction` and `Exercises.exercise14Obstruction`
cover every subsingleton commutative ring. The corresponding positive
results explicitly require `Nontrivial R`.

## Verification

Run `lake build` here. The three chapter modules contain 60 explicit
declarations (24 core, 9 inline, 27 final exercise declarations).
A separate `#print axioms` check of each found only `propext`,
`Classical.choice` and `Quot.sound`.

# Chapter 2 · Modules

Source S1 matches the SHA-256 in [the inventory](EXERCISE_INVENTORY.md).
The numbered results run from printed pp. 19–29. The end exercises
continue through p. 35. Names are relative to `AtiyahMacdonald.Chapter02`.

**18 results stated and proved** across 15 propositions (counting 2.12*
separately) and 3 corollaries. Of these, 17 follow the printed statements
and one requires a documented correction to a codomain. No mathematical
result is pending. The [queue](QUEUE.md#chapter-2-exercises) covers all
3 inline exercises and all 28 end exercises.

| Item | Statement | Lean name | Status |
|---|---|---|---|
| 2.1 | Iterated quotient and quotient of a sum by a summand | successiveQuotient, sumQuotient | proved |
| 2.2 | Annihilators of sums and quotient images | Exercises.annihilators | inline exercise proved |
| 2.3 | Finite generation iff a quotient of a positive finite power of the ring | finiteIffQuotient | proved |
| 2.4 | Endomorphism with image in IM satisfies a monic equation with lower coefficients in I | determinantTrick | proved |
| 2.5 | If IM is all of the finite module, an element congruent to one annihilates it | annihilatorWitness | proved |
| 2.6 | Nakayama vanishing for an ideal inside the Jacobson radical | nakayama | proved |
| 2.7 | A submodule spanning modulo such an ideal is the whole module | nakayamaSup | proved |
| 2.8 | Lifts of a basis modulo the maximal ideal generate the finite module | liftBasis | proved |
| 2.9 | Right and left exactness detected by contravariant and covariant Hom respectively | homOut, homIn | proved |
| 2.10 | Exact kernel-to-cokernel sequence for a commuting diagram with short exact rows | snake | proved |
| 2.11 | Alternating sum of additive values on a finite exact sequence vanishes | alternatingSum | proved |
| 2.12 | Bilinear universal property and unique comparison of any two representing pairs | tensorLift, tensorRepresents, tensorUnique | proved |
| 2.12* | Multilinear universal property and unique comparison | manyLift, manyUnique | proved with codomain correction below |
| 2.13 | A vanishing finite sum of pure tensors already vanishes in finite submodules of both factors | finiteRelation | proved |
| 2.14 | Unique swap, both associativity arrows, distribution over a binary sum and unit map | swapUnique, assocUnique, tripleUnique, distributeUnique, unitUnique | proved |
| 2.15 | Associativity over two rings acting compatibly | bimoduleAssoc, bimoduleAssoc_apply | inline exercise proved |
| 2.16 | Finite generation passes down a finite scalar extension | finiteRestriction | proved |
| 2.17 | Extension of scalars preserves finite generation | finiteExtension | proved |
| 2.18 | Tensoring on the right preserves right exactness | rightExact | proved |
| 2.19 | Flatness tested on short exact sequences, injections or injections between finite modules | PreservesExact, flatCriteria | proved |
| 2.20 | Extension of scalars preserves flatness | flatExtension | inline exercise proved |

## Statement choices and source obstruction

- The rings are commutative with identity. Finite means finitely generated.
  In 2.1(ii) the surviving summand comes first in the sum. In 2.3 the
  library allows rank zero, so we precompose the surjection with a
  projection that drops one coordinate. This also handles the zero module.
- In 2.4 Mathlib gives membership in the appropriate ideal powers. Each
  power below the leading term has positive exponent and lies in the
  original ideal. Evaluation in the endomorphism algebra expresses the
  equation. In 2.8 the basis lives directly in the quotient vector space.
- In 2.9 the test modules share a universe with the sequence, which contains
  both kernels and cokernels. For the converses we test identities, kernel
  inclusions and quotient projections. In 2.10 the four squares specify
  the induced maps. The conclusion includes the boundary value on lifts
  as well as exactness at all six terms.
- In 2.11 only the terms indexed from 0 through n and their outgoing
  kernels must belong to the class. The last outgoing map is zero.
  The function takes values in any abelian group. Its values outside the
  class are immaterial. The proof derives the zero value from additivity.
- **2.12*, printed p. 26, PDF p. 35.** The scan gives the test map f
  codomain T, while the proposed factor has codomain P. Thus the
  composite lands in P and cannot be equated with f for arbitrary P.
  For example, take a single factor and T equal to the integers, f the
  identity, and P the zero module. Even comparing via the zero map back
  to T would send 1 to 0. The preceding discussion and 2.12 identify
  P as the intended codomain of f. `RepresentsMany` uses that target
  (named X), with no restriction on it. The literal equality is ill-typed.
- In 2.12 and 2.12* the canonical tensors witness existence. The comparison
  proofs apply to arbitrary representing pairs. In 2.13 the library
  enlarges one finite submodule at a time. Flipping twice retains every
  original summand. In 2.14 the ternary product is specified by its
  universal property in curried notation. Binary direct sums use products.
- In 2.16–2.17 an algebra structure and scalar tower encode the given
  homomorphism and restricted action. In 2.19 the definition using all
  exact pairs is explicitly related to Mathlib's finite submodule test.

## Package verification

A clean `lake build` with the pinned compiler and cached dependencies
passed (4848 jobs). The imported namespace contains 60 explicit Chapter 1
declarations, 70 explicit Chapter 2 declarations and 17 generated proofs.
All 147 passed `#print axioms` with only `propext`, `Classical.choice` and
`Quot.sound`. The worktree report includes a replay command.

# Chapter 3 · Rings and modules of fractions

S1, printed pp. 36–43, verified against the inventory SHA-256.
**16 stated and proved.** The 10 propositions are 3.1, 3.3, 3.5, 3.7–11,
3.14 and 3.16. The 6 corollaries are 3.2, 3.4, 3.6, 3.12, 3.13 and 3.15.
There are no numbered theorems or numbered inline exercises.
Names are relative to `AtiyahMacdonald.Chapter03`.

| Item | Statement | Lean name | Status |
|---|---|---|---|
| 3.1 | A map inverting S factors uniquely through localization | factor | proved |
| 3.2 | Kernel killed elementwise by S and fraction representatives make this factor a unique isomorphism | characterize | proved |
| 3.3 | Localization preserves exactness | exactFractions | proved |
| 3.4 | Sums, intersections and quotient modules commute with localization | operations | proved |
| 3.5 | Unique scalar extension isomorphism sending (a/s) ⊗ m to am/s | baseChange | proved |
| 3.6 | The localized ring is flat over A | flatRing | proved |
| 3.7 | Unique tensor comparison multiplying denominators, including S the complement of a prime | tensorFractions | proved |
| 3.8 | Vanishing detected at primes or maximals | localZero | proved |
| 3.9 | Injectivity and surjectivity detected at primes or maximals | localInjective, localSurjective | proved |
| 3.10 | Flatness detected over local rings at primes or maximals | localFlat | proved |
| 3.11 | Extension, union of colons, unit ideal test, contracted ideals, prime correspondence and four ideal operations | extended, saturation, contracted, primes, idealOperations | proved |
| 3.12 | Nilradical localizes | nilradicalMap | proved |
| 3.13 | Primes of the local ring correspond to primes below its center | primesBelow | proved |
| 3.14 | Annihilators localize for finite modules | annihilatorMap | proved |
| 3.15 | Colons localize when the second submodule is finitely generated | colonMap | proved |
| 3.16 | A prime contracts from a prime iff extension followed by contraction fixes it | primeContraction | proved |

In 3.2 the unit denominator is cleared. Mathlib's lift injectivity test
compares two elements, so the proof applies the printed kernel condition
to their difference. In 3.4 and 3.11 the binary formulas are the ones
specified in the text. For 3.5 and 3.7 the underlying equivalences come
from base change. Tensor induction proves uniqueness in both cases.
In 3.10 the maximal test in Mathlib uses flatness over A. We transport
flatness over each local ring back to A before applying it.

In 3.11(iii) the test is that multiplication by each denominator has
zero kernel in A/I, also valid for the zero quotient. The order
isomorphisms in 3.11 and 3.13 go from local primes to contractions.
For 3.15 we compare contractions and multiply finitely many denominators
on generators. Taking zero and the whole module gives 3.14. For 3.16
we lift a minimal prime over the contraction of the extended ideal.

# Chapter 4 · Primary decomposition

Source S1, printed pp. 50–55, matched the SHA-256 in [the inventory](EXERCISE_INVENTORY.md).
All **11 numbered results proved**. There are six propositions, two lemmas,
two theorems and one corollary. Names are relative to `AtiyahMacdonald.Chapter04`.

| Item | Kind | Statement | Lean name | Status |
|---|---|---|---|---|
| 4.1 | Proposition | The radical of a primary ideal is the least prime above it | leastPrime | proved |
| 4.2 | Proposition | A maximal radical implies primarity, including positive powers of a maximal ideal | maximalRadical, maximalPower | proved |
| 4.3 | Lemma | A nonempty finite intersection of P-primary ideals is P-primary | primaryIntersection | proved |
| 4.4 | Lemma | Colons by elements inside Q, outside Q and outside its radical | primaryColon | proved |
| 4.5 | Theorem | Component radicals are exactly the prime radicals of element colons | firstUniqueness | proved |
| 4.6 | Proposition | Every prime above I contains a minimal associated prime, and these are precisely the minimal primes over I | minimalPrimes | proved |
| 4.7 | Proposition | Component radicals cover exactly the multipliers changing the colon, giving the zero-divisors for I = 0 | colonLocus, zeroDivisors | proved |
| 4.8 | Proposition | Localization kills components meeting the denominators and preserves primary ideals with disjoint radical, with contraction and correspondence | meetsRadical, avoidsRadical, primaryCorrespondence | proved |
| 4.9 | Proposition | The surviving components give minimal decompositions of the extension and its contraction | localDecomposition | proved |
| 4.10 | Theorem | The intersection selected by an isolated set agrees across minimal decompositions | secondUniqueness | proved |
| 4.11 | Corollary | Components at minimal primes are unique | isolatedComponent | proved |

A finite set represents an unordered decomposition. For a decomposable
ideal, `reduceDecomposition` supplies a minimal witness from any finite
primary decomposition. A family of length zero has intersection ⊤.
The powers in 4.2 have positive exponent since the zeroth power is ⊤.
No numbered result requires a Noetherian ring. The additional
`noetherianDecomposition` specializes the later existence theorem.

Mathlib treats an ideal as a submodule of the ring. Its colon by the
whole module equals the ideal, so 4.5 specializes directly with the
radical retained in `Submodule.IsAssociatedPrime`. In 4.7 the printed
comparison is with I. The general proof cancels powers using equality
of the colon with I, without a Noetherian assumption. For 4.9 the proof
uses contraction to recover both distinct radicals and irredundancy.
For 4.10 Mathlib identifies a selected intersection with a contraction
of a localized submodule. Comparing those contractions proves equality
for any two decompositions. The lower set is relative to the associated
primes and is finite by 4.5.

Exercise 13(iv) on p. 56 has a false equivalence. See [the counterexample](QUEUE.md#chapter-4-exercises).

# Chapter 5 · Integral dependence and valuations

Source S1, printed pp. 59–67, matched the [inventory](EXERCISE_INVENTORY.md)
SHA-256. **24 stated and proved**, comprising **9 propositions, 8 corollaries,
4 theorems and 3 lemmas**. Names are relative to `AtiyahMacdonald.Chapter05`.

| Item | Kind | Statement | Lean name | Status |
|---|---|---|---|---|
| 5.1 | Proposition | Integrality of x, module finiteness of A[x], containment in a finite subalgebra and existence of a faithful A[x]-module finite over A are equivalent | integralCriteria, integralOfAction | proved |
| 5.2 | Corollary | Adjoining finitely many integral elements gives a finite module | finiteAdjoin | proved |
| 5.3 | Corollary | Integral elements form a subring containing the base image | closureSubring | proved |
| 5.4 | Corollary | Integrality passes up a tower of two integral extensions | transitive | proved |
| 5.5 | Corollary | The relative integral closure is closed under further integrality in B | closureClosed | proved |
| 5.6 | Proposition | Integrality descends to quotients by an ideal and its contraction, and to localization at base denominators | quotientIntegral, localizationIntegral | proved |
| 5.7 | Proposition | For integral inclusions of domains, either ring is a field iff the other is | fieldCriterion | proved |
| 5.8 | Corollary | A prime upstairs is maximal iff its contraction is maximal | maximalCriterion | proved |
| 5.9 | Corollary | Comparable primes over the same prime coincide | incomparable | proved |
| 5.10 | Theorem | Every base prime has a prime above it in an integral extension | lyingOver | proved |
| 5.11 | Theorem | A lift of an initial segment of an ascending prime chain extends to the full chain | goingUp | proved |
| 5.12 | Proposition | Integral closure in an arbitrary extension commutes with localization | localClosure | proved |
| 5.13 | Proposition | A domain is integrally closed iff all prime localizations are, equivalently all maximal localizations | normalLocal | proved |
| 5.14 | Lemma | Integrality over I cuts out the radical of its extension to the relative closure, hence is stable under sums and products | idealClosure, idealOperations | proved |
| 5.15 | Proposition | Over a normal domain, an element integral over I is algebraic over the fraction field with every lower minimal-polynomial coefficient in the image of √I | minpolyRadical | proved |
| 5.16 | Theorem | For an integral inclusion of domains with integrally closed base, partial descending prime chains extend | goingDown | proved |
| 5.17 | Proposition | In a finite separable extension of the fraction field of a normal domain, some field basis spans a base module containing the integral closure | boundingBasis | proved |
| 5.18 | Proposition | A valuation ring is local and integrally closed, and all intermediate subrings of the field are valuation rings | valuationProperties | proved |
| 5.19 | Lemma | A maximal pair has local source with maximal ideal the kernel | localPair | proved |
| 5.20 | Lemma | For nonzero x the maximal ideal stays proper on adjoining x or its inverse | properSide | proved |
| 5.21 | Theorem | A maximal subring and map into an algebraically closed field has valuation-ring source | maximalValuation | proved |
| 5.22 | Corollary | Relative integral closure in a field is the intersection of all valuation overrings there | valuationIntersection | proved |
| 5.23 | Proposition | For a finite-type inclusion of domains and nonzero v upstairs, one nonzero base element suffices to extend every field-valued map avoiding it to a map avoiding v, for algebraically closed targets | extension | proved |
| 5.24 | Corollary | A field of finite type over a field is finite dimensional and algebraic | finiteFieldExtension | proved |

## Statement and proof choices

* Base maps are unital algebra maps. `FaithfulSMul` expresses injectivity
  where needed. Results valid for arbitrary maps specialize to the printed
  inclusions. In 5.1 the witness lives in B's universe. The separate action
  lemma works in any universe, by embedding A[x] in the endomorphism ring.
* Mathlib's one-step lifting results feed `extendChain` for 5.11 and 5.16.
  A length n chain uses indices 0 through n−1 of a sequence of prime ideals.
  Entries beyond the bound are ignored. The comparisons are weak and every
  entry of the prescribed prefix is preserved.
* In 5.12 the localized subring is described by fractions with numerators
  in the closure. Clearing a second denominator handles possible zero divisors.
  For 5.14, `IntegralOverIdeal` puts **every non-leading coefficient in I**.
  The proof reduces modulo the extended ideal in the closure, and in the
  converse substitutes a power of X into a monic equation.
* In 5.15 compatible maps to a common field express the fraction-field
  polynomial of x. One can take the fraction field of B. Mathlib gives a
  coefficient bound for a monic divisor over A. We transport that bound
  to the fraction field. In 5.17 the trace-dual basis gives containment
  without assuming the base is Noetherian.
* `MaximalPair` uses actual extensions of the given map. In 5.19 both maps
  extend to the localization at the kernel. In 5.20 locality suffices.
  The proof of 5.21 extends the map via a residue field of a simple algebra.
* Mathlib's finiteness theorem over Jacobson rings gives 5.24 independently.
  For 5.23 we invert v, take a closed point after passing to the fraction
  field, then clear denominators for finitely many generators. The witness
  precedes the quantifier over target fields.

See [the exercise ledger](QUEUE.md#chapter-5-exercises) for the zero conventions
in Exercises 30–31 and the obstruction to the printed Exercise 31.

## Chapter 6 — Chain Conditions

S1, pp. 74–79 (PDF 83–88). All **11 numbered results** are proved,
comprising **9 propositions, 2 corollaries and 0 theorems**. Names are
relative to `AtiyahMacdonald.Chapter06` in Chapter06 and Chapter06Length.

| Node | Kind | Statement | Lean name | Status |
|---|---|---|---|---|
| 6.1 | Proposition | Increasing sequences stabilize iff each nonempty subset of a poset has a maximal element | stationaryIffMaximal | proved |
| 6.2 | Proposition | ACC on submodules iff every submodule is finitely generated | stationaryIffFG | proved |
| 6.3 | Proposition | In a short exact sequence the middle module satisfies ACC (resp. DCC) iff both ends do | shortExact | proved |
| 6.4 | Corollary | Each condition passes to finite direct sums | finiteSum | proved |
| 6.5 | Proposition | A finite module over a Noetherian (resp. Artinian) ring has the corresponding property | finiteModule | proved |
| 6.6 | Proposition | Both ring conditions descend to quotients | quotientRing | proved |
| 6.7 | Proposition | Given a composition series, all have its length and every strict chain admits a composition refinement | compositionSeriesLength | proved |
| 6.8 | Proposition | Existence of a composition series iff both chain conditions hold | compositionSeriesIff | proved |
| 6.9 | Proposition | Length adds across short exact sequences of finite-length modules | lengthAdditive | proved |
| 6.10 | Proposition | Over a field finite dimension, finite length, ACC and DCC are equivalent, with length equal to dimension | vectorSpace | proved |
| 6.11 | Corollary | If zero is a product of maximal ideals, the ring is Noetherian iff Artinian | maximalProduct | proved |

Mathlib defines Noetherianity by finite generation, so 6.2 explicitly
starts with stabilization. In 6.4 the finite dependent product is the
direct sum. In 6.7–8 the series run upwards and consecutive terms are
covers. The refinement even allows partial chains. Its index embedding
preserves all terms and hence their order by strict monotonicity.
The unnumbered Jordan–Hölder observation on p. 77 adds no node.

Mathlib's length takes values in the extended naturals. In 6.9 the
finite-length hypothesis on the middle term gives finiteness at both
ends, and the general additivity theorem specializes to these modules.
For 6.10 we reorder the criteria from Mathlib's Artinian-base theorem
and specialize to fields. In 6.11 a multiset allows repeated maximal
ideals. The product condition forces every prime to be maximal, so
the dimension-zero criterion applies without any extra ring hypothesis.

# Chapter 7 · Noetherian rings

Source S1, pp. 80–84 (PDF 89–93), verified against the SHA-256 in
[the inventory](EXERCISE_INVENTORY.md). Names are relative to
`AtiyahMacdonald.Chapter07`. There are **17 numbered results**, comprising
7 propositions, 6 corollaries, 2 theorems and 2 lemmas. All 15 propositions,
corollaries and theorems are proved. Of the two lemmas, 7.11 is proved
and 7.12 is refuted as printed and proved for proper ideals.

| Item | Kind | Statement | Lean name | Status |
|---|---|---|---|---|
| 7.1 | Proposition | Surjective images of Noetherian rings are Noetherian | image | proved |
| 7.2 | Proposition | A ring finite as a module over a Noetherian subring is Noetherian | extension | proved |
| 7.3 | Proposition | Localizing a Noetherian ring at any multiplicative set preserves Noetherianity | localization | proved |
| 7.4 | Corollary | In particular this holds at a prime | atPrime | proved |
| 7.5 | Theorem | Hilbert basis theorem in one indeterminate | polynomial | proved |
| 7.6 | Corollary | Polynomial rings in finitely many variables over a Noetherian ring are Noetherian | polynomials | proved |
| 7.7 | Corollary | Finite type algebras over a Noetherian base are Noetherian, including the integer and field cases | finiteType, finiteTypeRing, finiteTypeOverField | proved |
| 7.8 | Proposition | In A ⊆ B ⊆ C with A Noetherian and C of finite type over A, finiteness or integrality over B implies B is of finite type over A | artinTate | proved |
| 7.9 | Proposition | A field of finite type over a field is a finite algebraic extension | finiteFieldExtension | proved |
| 7.10 | Corollary | Maximal residue fields of finite type field algebras are finite algebraic, and equal the base up to algebra isomorphism over an algebraically closed field | residueExtension | proved |
| 7.11 | Lemma | Every ideal in a Noetherian ring is a finite intersection of irreducible ideals | irreducibleDecomposition | proved |
| 7.12 | Lemma | In a Noetherian ring irreducibility implies primaryness | unitIdealException, primaryOfIrreducible | false as printed, proved for proper ideals |
| 7.13 | Theorem | Every ideal in a Noetherian ring admits primary decomposition | primaryDecomposition | proved |
| 7.14 | Proposition | Every ideal in a Noetherian ring contains a positive power of its radical | radicalPower | proved |
| 7.15 | Corollary | The nilradical of a Noetherian ring is nilpotent | nilradicalNilpotent | proved |
| 7.16 | Corollary | For maximal m, being m-primary, having radical m and lying between a positive power of m and m are equivalent | maximalPrimary | proved |
| 7.17 | Proposition | For a proper ideal I in a Noetherian ring the associated primes are the prime colons (I : x) | primeColons | proved |

**Statement conventions.** In 7.2 and 7.8 the inclusions are injective
algebra maps. Mathlib also allows a noninjective bottom map in these proofs.
The Artin–Tate lemma in Mathlib takes module finiteness. For the integral
alternative, finite type over A gives finite type over B, hence finiteness.
In 7.7 finite generation as a ring means finite type over ℤ. In 7.9–10
we specialize the Jacobson ring result to fields and include algebraicity
and the isomorphism in the closed case explicitly.

**The unit ideal.** The binary intersection condition on p. 82
(`IrreducibleIdeal`) holds for the unit ideal of ℤ, since both factors of
such an intersection must be the unit ideal. Chapter 4 (p. 50) excludes
this ideal from primary ideals. Mathlib's `InfIrred` already requires
properness. For 7.11 we forget that extra condition after decomposing.
For 7.12 we prove the obstruction and supply properness explicitly in
the corrected statement. For 7.13 the empty intersection represents
the unit ideal, as in 7.11. The Chapter 4 result used here even supplies
a minimal decomposition. For 7.17 Chapter 4 identifies the component
radicals with associated primes. The Noetherian characterization removes
the radical from the colon expression.

The chapter ends with Exercise 27 on p. 88. Artin–Rees and Krull
intersection have no numbered entries here.

# Chapter 8 · Artin rings

Source S1, printed pp. 89–91 (PDF 98–100), verified against the
[recorded SHA-256](EXERCISE_INVENTORY.md). All eight numbered results
are stated and proved under the source conventions. There are five
propositions, one corollary, two theorems and no lemmas. Names are
relative to `AtiyahMacdonald.Chapter08`.

| Item | Statement | Lean name | Status |
|---|---|---|---|
| Proposition 8.1 | In an Artinian ring every prime is maximal | primeMaximal | Proved |
| Corollary 8.2 | The nilradical equals the Jacobson radical in an Artinian ring | radicals | Proved |
| Proposition 8.3 | An Artinian ring has finitely many maximal ideals | finiteMaximals | Proved |
| Proposition 8.4 | The nilradical of an Artinian ring is nilpotent | nilpotentRadical | Proved |
| Theorem 8.5 | Artinian iff Noetherian of dimension zero | artinianCriterion, dimensionCriterion, zeroRingDimension | Proved with the dimension convention detailed below |
| Proposition 8.6 | In a Noetherian local ring either every consecutive pair of maximal ideal powers differs or some power vanishes and the ring is Artinian, exclusively | powerDichotomy | Proved |
| Theorem 8.7 | Every Artinian ring is a finite product of Artinian local rings, uniquely up to reindexing and isomorphism | decomposition, uniqueFactors | Proved |
| Proposition 8.8 | For an Artinian local ring, principality of all ideals, principality of the maximal ideal and cotangent dimension at most one are equivalent | principalCriteria | Proved |

For 8.5 the dimension discussion on p. 90 assumes a nonzero ring.
`dimensionCriterion` gives equality to zero in that setting. Mathlib's
Hopkins–Levitzki criterion uses `Ring.KrullDimLE 0`. We also give the
unrestricted formulation in terms of maximality of every prime, as
used in the proof. The distinction matters for the zero ring. Its
spectrum is empty, so Mathlib assigns dimension ⊥. The ring is
Artinian, disproving a literal extension of the numerical equality
to this case (`zeroRingDimension`).

For 8.6 the nilpotence criterion alone leaves the case of stabilization
at a nonzero power open. Nakayama excludes it. For 8.7 Mathlib's
localization equivalence on a discrete spectrum gives the product,
including the empty product. Given two decompositions, compose one
with the inverse of the other and apply `uniqueFactors`. Each output
coordinate depends on a single input coordinate because one of the
coordinate idempotents maps to a unit in the local target. Applying
this argument to the inverse yields inverse index maps and factor
isomorphisms. This uniqueness argument only needs locality and finiteness.

For 8.8 Mathlib's cotangent criterion applies by Noetherianity. To
pass from a principal maximal ideal to all ideals, 8.1 and locality
make every prime principal, so `IsPrincipalIdealRing.of_prime` applies.

# Chapter 9 · Discrete valuation rings and Dedekind domains

Checked S1, printed pp. 93–98 (PDF 102–107), against the SHA-256 in
[the inventory](EXERCISE_INVENTORY.md). The nine numbered results comprise
**4 propositions, 3 theorems, 2 corollaries and 0 lemmas**. Eight have
proofs under the conventions below. Proposition 9.7 has a proved
counterexample and a proved nonfield version. Names are relative to
`AtiyahMacdonald.Chapter09`.

| Item | Statement | Lean name | Status |
|---|---|---|---|
| Proposition 9.1 | In a one-dimensional Noetherian domain every nonzero ideal has a unique product decomposition into primary ideals with distinct radicals | primaryProduct, primaryProductOfBound | Proved |
| Proposition 9.2 | For a one-dimensional Noetherian local domain, the DVR condition, integral closure, principal maximal ideal, cotangent dimension one, maximal-ideal powers and powers of a single generator are equivalent | dvrCriteria | Proved |
| Theorem 9.3 | In a one-dimensional Noetherian domain, integral closure, primary ideals being prime powers and DVR localizations at all nonzero primes are equivalent | dedekindCriteria, dedekindCriteriaOfBound | Proved |
| Corollary 9.4 | Each nonzero ideal in a Dedekind domain factors uniquely into prime ideals | primeProduct | Proved |
| Theorem 9.5 | The integers of a number field form a Dedekind domain of dimension one | integersDedekind | Proved |
| Proposition 9.6 | For a fractional ideal, invertibility is equivalent to finite generation and invertibility at all primes, or finite generation and invertibility at all maximals | invertibilityCriteria | Proved |
| Proposition 9.7 | A local domain is a DVR iff every nonzero fractional ideal is invertible | fieldObstruction, localFractionalCriterion | False for fields. Proved for nonfields |
| Theorem 9.8 | A domain is Dedekind iff every nonzero fractional ideal is invertible | fractionalCriterion, strictFractionalCriterion | Proved with the prime criterion on p. 93. See field case below |
| Corollary 9.9 | Nonzero fractional ideals of a Dedekind domain form a multiplicative group | fractionalGroup | Proved |

## Dimension and fields

Page 93 glosses dimension one for domains as maximality of every
nonzero prime. Mathlib calls that property `Ring.DimensionLEOne`.
It includes fields, whereas numerical equality to one excludes them.
The two versions of 9.1 and 9.3 cover both readings. In 9.2 we use
numerical equality, since a field is integrally closed but has cotangent
dimension zero and cannot support the surjective discrete valuation of
p. 94. Mathlib's DVR equivalences take a nonfield hypothesis and omit
the single generator clause. We derive the hypothesis from dimension
and prove the clause with one generator independent of the ideal.

In 9.7 take any field, for instance ℚ. It is local and its only
nonzero fractional ideal is the unit ideal, yet its maximal ideal is
zero. No nonfield assumption occurs in the statement. For 9.8,
`IsDedekindDomain` uses the prime criterion, so the equivalence holds
for every domain. If the definition following 9.3 requires numerical
dimension one, the same field refutes that reading of 9.8.
`dimensionOne` and `strictFractionalCriterion` give the exact distinction.
The proof of 9.5 includes numerical equality.

## Proof representations

For 9.1 the factors form a finite set with injective radical map.
Pairwise comaximality turns the product into an intersection. Every
factor is essential and isolated, so Chapter 4 gives uniqueness.
For 9.4 a multiset records repetitions. The empty product covers the
unit ideal in both results. In 9.3 the Mathlib localization criterion
omits primary ideals. We identify the prime factors of a nonzero
primary ideal via its radical. Conversely, every nonzero proper ideal
in the localization has maximal radical. Contracting it gives a primary
ideal whose prime power expression extends back to the required power.

For 9.6, `localize p M` represents the extended module inside the
original fraction field by clearing one denominator outside p.
`stable` proves closure under the local ring. Products of these
modules may be computed over the base ring since local scalars can
be absorbed into either factor. `locallyInvertible` asks for an inverse
with product the extended unit ideal. Every local submodule is its
own extension after restriction of scalars. Finite generation lets
`clear` choose a common denominator for each local inverse element.
The result includes the zero ideal. For global units Mathlib's
`FractionalIdeal.unitsMulEquivSubmodule` identifies the two notions of
invertibility. In 9.8 we convert Mathlib's inverse identity to unit
membership. In 9.9 the canonical homomorphism from the unit group is
injective with image precisely the nonzero fractional ideals.
