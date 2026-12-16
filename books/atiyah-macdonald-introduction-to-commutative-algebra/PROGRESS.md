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
final block. All 3 inline and 26 final exercises are proved as printed.
No exercises remain queued. Two more final exercises have both
formal counterexamples and proofs under a nonzero-ring hypothesis.

For end exercise 13, `Artin.relations_proper` evaluates any proposed
finite expression for 1 in the splitting field of the product of the
polynomials involved. `Artin.step_spec` gives roots in every maximal
quotient above the relations. `Artin.select` supplies one choice, and
`Artin.exercise13` works for any sequence of choices. The directed limit
identifies the stages along their field embeddings. Every polynomial over
the union descends to a stage, so a monic irreducible has a root at the
next stage. The elements algebraic over the base form an algebraic closure.

Page 1 permits the zero ring. On p. 11, Exercise 10(ii) holds there since
every element is nilpotent, while no prime exists and the reduced quotient
is not a field. On p. 12, Exercise 14 has no eligible ideal there. Even
zero has no nonzero annihilating witness. The declarations
`Exercises.exercise10Obstruction` and `Exercises.exercise14Obstruction`
cover every subsingleton commutative ring. The corresponding positive
results explicitly require `Nontrivial R`.

## Verification

Run `lake build` here. The original three chapter modules contain 60 explicit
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
3 inline exercises and all 28 end exercises. All are proved.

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

Exercises 24 and 26 compute Tor by resolving the test module in the
ring universe and tensoring on the right by M in any universe.
`FreeResolution.exactChain` proves exactness of the spliced resolution.
`FreeResolution.Tor M Q n` is the quotient of cycles by boundaries in
degree n + 1 after tensoring. `FreeResolution.tor_zero_iff` uses
`homologyTest` to reduce vanishing to injectivity on the corresponding
syzygy. `FreeResolution.positiveTorZero_iff` proves that the recursive
presentation test is equivalent to trivial homology for every such
resolution. The reverse implication extends a prescribed presentation
by free covers or by a given resolution of its kernel.

Exercise 25 uses the equational criterion directly. In 27 the definition
tests modules in the ring universe and `flatOfSummands` gives the result
in any universe.

## Package verification

At the original Chapter 2 milestone, a clean `lake build`
passed (4848 jobs). The imported namespace contained 60 explicit Chapter 1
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

Chapter 3 has 28 end exercises proved as printed, 2 with counterexamples
and proved corrections, and none queued. Exercise 2 uses the module radical
acting on a finite localized module. Exercise 25 uses the canonical map
to the tensor product and the criterion that a fiber be nonzero.

Exercise 24 indexes the basic open cover by a set of ring elements.
For 26, ideal membership in the direct limit descends to a stage.
For 27–29, we generate the topology by principal opens and their complements.
We prove that its closed sets are exactly the spectral images, with a witness
algebra in the universe of the base ring. The identity homeomorphism
identifies this topology with any topology defined by those images.
Exercise 30 then applies the Hausdorff criterion of Exercise 11.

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

Chapter 4 has 22 end exercises proved, 1 with a counterexample and none queued.
Exercise 17 uses maximal overideals omitting individual elements.
Exercise 18 uses maximal complementary ideals and finite prime avoidance.
In Exercise 20 the sum formula for scalar ideals is an equality. The
corresponding comparison with the radical of a submodule sum is an
inclusion. Exercise 23 works for arbitrary modules.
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

Chapter 5 has **33 end exercises proved, 2 with counterexamples and 0 queued**.

- Exercise 4 uses ℚ[X² − 1] inside ℚ[X]. An integral inverse of X + 1
  at the point 1 would force X + 1 to be invertible at −1.
- The [Exercise 10(ii) correction](QUEUE.md#exercise-10ii) distinguishes
  going down over A from going down over its image.
- Exercise 12 uses orbit products twice to clear denominators and then
  make the numerator fixed, even in the presence of zero divisors.
- Exercise 15 contracts one prime in the absolute integral closure along
  the finitely many embeddings. Prime avoidance and 5.9 give equality.
- Exercise 16 proves the infinite-field linear refinement by induction on
  the given generators. Exercise 2 lifts all points of the target space.
- Exercise 20 descends a normalization of the generic fiber to one
  principal open by clearing monic equations over the polynomial ring.
- Exercise 26 proves the three topological tests and uses the strict
  prime intersection test of Exercise 23 for the spectral converse.
- Exercise 32 identifies the ordered groups by their nonnegative cones.
  The localization gives Γ/Δ and the quotient gives Δ.
- Exercise 33 proves the least-exponent laws and uniqueness on fractions.
  Each exponent occurs on a nonzero monomial.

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

The [Chapter 7 exercises](QUEUE.md#chapter-7-exercises) have **26 proved,
1 with a counterexample and 0 queued**.

Exercise 7.4 uses fractions with denominators nonvanishing on the unit
circle and represents the two power series rings by analytic germs at
zero and entire functions, respectively. The two membership theorems identify each
element with a unique series of the specified radius class. The proof for germs chooses
a nonzero element of least vanishing order. For entire functions the
principal ideals generated by exp(z/2ⁿ) − 1 increase strictly. For the
two polynomial rings, the derivative conditions are proved equivalent
to the membership tests. The fourth case uses Artin–Tate and the fifth
bounds the w-degree of the coefficient of z in polynomials vanishing
along the axis.

Exercise 7.10 passes to the quotient by the module annihilator using
6.4 and transports the polynomial action coefficientwise. Exercise 7.15
uses the Chapter 2 free-resolution construction of Tor. For 7.19 the
exchange proof keeps the matched components in a common intersection.
Both the module and ideal statements compare multisets of radicals.

Exercises 7.20–22 generate the Boolean algebra from all opens. In the
Noetherian case this agrees with Mathlib's constructible sets. The
last two criteria share an induction on closed sets.

Exercises 7.26 and 7.27 share one construction `C/D` for any class of
modules containing zero, with carriers in the universe of `A`. Every
finitely generated module has an isomorphic copy there. Exercise 26(ii)
uses Mathlib's prime filtration induction. The PID case computes ranks
through the fraction field and kills `A/(a)` by multiplication by `a`.
In 27 one pairing `γ₁(M)·γ(N) = γ(N ⊗ M)` gives both the ring and the
module structure. Flatness of the fixed factor keeps `N ⊗ −` exact.
Exactness of `− ⊗ N` uses flatness of the last term of the sequence.
Over a local ring, finitely generated flat modules are free and short
exact sequences of them split, so the rank identifies `K₁(A)` with `ℤ`.
No part of 27 needs the book's Noetherian hypotheses.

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

The [Chapter 8 exercises](QUEUE.md#chapter-8-exercises) have **6 proved
and 0 queued**.

Exercise 5 extracts the construction of Chapter 5 Exercise 16, which
also records that the projection of a point fixes the values of the
normalizing family. Dedekind independence of characters then bounds
each fiber by the size of a module generating family over the
normalizing subalgebra. In Exercise 6 extension to `A_p` identifies the
primary ideals between `q` and `p` with the ideals from `q_p` to the
maximal ideal, by 4.8 and contraction. Coverings are preserved because
this image is an interval. `A_p/q_p` is Artinian, so its length bounds
every chain, and Jordan–Hölder in the modular lattice of ideals of `A_p`
equates the lengths of maximal chains.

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

The [Chapter 9 exercises](QUEUE.md#chapter-9-exercises) have **8 proved,
1 with a proved correction and 0 queued**.

For Exercise 6 Mathlib splits a finite torsion module into its primary
components. A component killed by `pᵉ` equals its localization at `p`,
because elements outside `p` are units modulo `pᵉ`. The structure
theorem over the discrete valuation ring `A_p` then gives summands
`A_p/mⁿ ≅ A/pⁿ`. For uniqueness, `ℓ((A/pᵏ) ⊗ A/qⁿ)` is `min(k, n)` when
`q = p` and 0 otherwise, so the lengths `ℓ((A/pᵏ) ⊗ M)` count, through
second differences in `k`, the summands `A/pⁿ` for each `n`.

# Completions · printed Chapter 10 · FE #202

S1, printed pp. 100–115 (PDF 109–124), matched the
[recorded SHA-256](EXERCISE_INVENTORY.md#source-identity-and-verification).
Names are relative to `AtiyahMacdonald.Completions`. The existing
`AtiyahMacdonald.Chapter10` modules retain printed Chapter 11, Dimension Theory.

**27 stated and proved** across 11 propositions, 9 corollaries, 4 lemmas
and 3 theorems. There are no held or corrected numbered results.
The [exercises](QUEUE.md) are counted separately.

| S1 item | Statement | Lean name | Status |
|---|---|---|---|
| Lemma 10.1 | The intersection of zero neighborhoods is the closure subgroup of zero. Its quotient is Hausdorff and triviality characterizes Hausdorffness. | lemma10_1 | proved |
| Proposition 10.2 | Inverse limits of short exact towers are left exact and preserve surjectivity when the kernel tower has surjective transitions. | proposition10_2 | proved |
| Corollary 10.3 | Completion preserves short exact sequences with the induced subgroup and quotient filtrations. | Chain.corollary10_3 | proved |
| Corollary 10.4 | Each completed filtration term embeds with quotient the original discrete quotient. | Chain.corollary10_4 | proved |
| Proposition 10.5 | The canonical map from the completion to its completion is bijective. | Chain.proposition10_5 | proved |
| Lemma 10.6 | Stable filtrations have bounded difference and give the adic topology. | lemma10_6, lemma10_6_topology | proved |
| Proposition 10.7 | A graded ring is Noetherian iff its degree-zero ring is Noetherian and the algebra over it is of finite type. | proposition10_7 | proved |
| Lemma 10.8 | For a finite module over a Noetherian ring, the Rees module is finite iff the filtration is stable. | lemma10_8 | proved |
| Proposition 10.9 | Artin–Rees gives stability on intersecting a stable filtration with a submodule. | proposition10_9 | proved |
| Corollary 10.10 | Beyond a fixed index, intersections with adic powers are obtained by multiplying the intersection at that index. | corollary10_10 | proved |
| Theorem 10.11 | The intrinsic and induced adic filtrations on a submodule have bounded difference and identical topologies. | theorem10_11, theorem10_11_topology | proved |
| Proposition 10.12 | Adic completion is exact on finite modules over a Noetherian ring. | proposition10_12 | proved |
| Proposition 10.13 | The tensor comparison is onto for finite modules and bijective over a Noetherian base. | proposition10_13 | proved |
| Proposition 10.14 | Completion of a Noetherian ring is flat over the base. | proposition10_14 | proved |
| Proposition 10.15 | Completion of the ideal agrees with extension and tensor product. Powers and their successive quotients correspond, and the extended ideal lies in the Jacobson radical. | proposition10_15, reflectPower, densePower | proved |
| Proposition 10.16 | Maximal-adic completion of a Noetherian local ring is local with the extended maximal ideal. | proposition10_16 | proved |
| Theorem 10.17 | The kernel of completion equals the intersection of the powers acting on the module and consists of elements killed by some member of 1 + I. | theorem10_17 | proved |
| Corollary 10.18 | The powers of a proper ideal in a Noetherian domain intersect trivially. | corollary10_18 | proved |
| Corollary 10.19 | An ideal in the Jacobson radical gives a separated filtration on finite modules over a Noetherian ring. | corollary10_19 | proved |
| Corollary 10.20 | Maximal-adic separation holds for finite modules over a Noetherian local ring and for the ring itself. | corollary10_20, corollary10_20_ring | proved |
| Corollary 10.21 | The intersection of all primary ideals with a given prime radical equals the kernel of localization there. | corollary10_21 | proved |
| Proposition 10.22 | The associated graded ring is Noetherian and unchanged by completion. Stable filtrations of finite modules give finite graded modules. | proposition10_22_i, proposition10_22_ii, proposition10_22_iii | proved |
| Lemma 10.23 | Injectivity or surjectivity on graded groups implies the corresponding property on completions. | Chain.lemma10_23 | proved |
| Proposition 10.24 | Over a complete base, finite generation of the associated graded lifts for separated filtered modules. | proposition10_24 | proved |
| Corollary 10.25 | Under the same completeness and separation conditions, graded Noetherianity implies Noetherianity. | corollary10_25 | proved |
| Theorem 10.26 | Adic completion preserves Noetherianity. | theorem10_26 | proved |
| Corollary 10.27 | Formal power series in finitely many variables over a Noetherian ring, including a field, form a Noetherian ring. | corollary10_27 | proved |

## Representations and comparison with Mathlib

* `CompletionsLimits` uses abelian groups as ℤ-modules. A tower starts at
  index zero and has consecutive transition maps. Its limit is the
  submodule of compatible families. The completion uses the book's
  quotient tower. The evaluation kernels form its induced filtration.
  In 10.23 the two conditions on each graded map are written on
  representatives. The zero terms are the whole groups.
* `Completions` uses Mathlib's `Ideal.Filtration`, which permits an
  arbitrary initial submodule. The whole-module starting condition is
  explicit where the book uses it. Submodule filtrations are written
  inside the ambient module, so their initial term is the submodule.
  Equality of neighborhood bases means that exactly the same sets
  contain a basic neighborhood. Mathlib's fixed-point description in
  10.17 is converted to the printed annihilator condition by negation.
* In `CompletionsIdeals`, 10.15 gives injectivity and the image of the
  map on completed powers for every n, including n = 1. For successive
  quotients the algebra map reflects membership in the next power
  and lifts every class modulo that power. In 10.21 the symbolic
  powers from Chapter 4 give the upper bound after localization.
* `CompletionsRees` realizes the graded ring as the Rees algebra modulo
  the extended ideal. Mathlib's coefficient criterion identifies the
  relations in degree n with the next ideal power. The ring equivalence
  in 10.22 agrees on every representative with coefficientwise base
  change, preserving degrees.
* `CompletionsGraded` expresses finite generation directly on homogeneous
  representatives. In degree n a generator lifted in degree i contributes
  the power I^(n−i) times that lift modulo the next term. `GradedFinite`
  groups finitely many lifts by degree. `GradedNoetherian` tests finite
  generation for every homogeneous submodule, represented by the images
  of a subfiltration in the successive quotients. Every homogeneous
  submodule admits this description by taking degreewise preimages.
  For 10.25 only the images of intersections with ordinary submodules
  are needed. The proof of 10.24 sums corrections in a finite module
  using precompleteness derived from 10.13.
* For 10.26 the proof uses `Chapter10.completeQuotient` with the extended
  ideal and the residue surjection. This gives a power-series proof
  independent of the graded lifting argument.

The [Completions exercises](QUEUE.md#completions-exercises--printed-chapter-10--fe-202)
have **12 proved and 0 queued**.

Exercises 10.1 and 10.2 take `A = ⊕ ℤ/p` and `B = ⊕ ℤ/pᵏ⁺¹` with
summands indexed from `k = 0`, so `αₖ(1) = pᵏ` is the book's `αₙ` for
`n = k + 1`. `Chain.padic` is the `p`-adic filtration and
`Chain.hatMap` completes a homomorphism. The subgroup `α⁻¹(pⁿB)`
consists of the elements whose first `n` coordinates vanish, so its
completion is `∏ ℤ/p`. The point `(1, 1, …)` gives an element of `B̂`
that dies in the completion of `B/α(A)` but does not come from
`Â = A`. `limOne` is the cokernel of the difference map `diff`, whose
kernel is the limit.

Exercise 10.5 is stated for Mathlib's `AdicCompletion`, with `a ⊔ b` for
the sum of ideals. The isomorphism is compatible with the maps from `M`.
`Successive.comparison` maps a compatible family in `M̂ᵃ / bⁿ M̂ᵃ` to
`M / (a + b)ⁿ M`. It is bijective because `(a + b)ⁿ⁺ᵐ ⊆ aⁿ + bᵐ` and
`aⁿ + bⁿ ⊆ (a + b)ⁿ`, and because `bᵐ M̂ᵃ` is the kernel of
`M̂ᵃ → (M / bᵐ M)^ᵃ`. That kernel uses Mathlib's exactness of completion
and its tensor description. Mathlib proves exactness with the ring and
modules in one universe, so 10.5 is stated that way.

Exercise 10.8 is `Convergent.exercise10_8`. `Convergent.series n` is the
subalgebra of `ℂ⟦z₁, …, zₙ⟧` of series that converge at every point of
some neighbourhood of the origin. Convergence at `z` means that the
family `f_α z^α` is summable over all multi-indices, which in `ℂ` is
absolute convergence. `Convergent.Origin n` localizes `ℂ[z]` at the
polynomials with `g(0) ≠ 0`, which is the book's ring of rational
functions `f/g`. The weight `∑ ‖f_α‖ r^{|α|}` in `[0, ∞]`
is finite for some `r > 0` exactly when `f` converges. It is
submultiplicative, and the geometric series bounds the weight of
`(1 - g)⁻¹` when `g(0) = 0`. So a convergent series with `f(0) ≠ 0` is a
unit, and `B` is local. Each monomial divided by its first variable
writes a series of order `≥ k + 1` as `∑ zᵢ gᵢ`, with convergent `gᵢ` of
order `≥ k`. Hence `𝔪_Bᵏ` consists of the convergent series of order
`≥ k`. `Convergent.completionEquiv` then builds the completion from
total-degree truncations. The queued plan took the flatness of `C` over
`A` from 10.14 by identifying `C` with `Â`. Instead, `C` is the
completion of `ℂ[z]` at the origin, through Mathlib's
`MvPowerSeries.toAdicCompletionAlgEquiv`. So `C` is flat over `ℂ[z]` and
therefore over its localization `A`. If `B` is Noetherian, `C = B̂` is
faithfully flat over `B` by 10.7, and 3.17 makes `B` flat over `A`.
The Noetherian hypothesis is assumed, as in the exercise.

Exercises 10.9 and 10.10 assume a local ring that is complete for its
maximal ideal. In 10.9 the factors are corrected one power of the
maximal ideal at a time, as in the hint. The corrections have degree
below the factors, so the factors stay monic and converge
coefficientwise. `Hensel.exists_isRoot_sub_mem` is Newton's method for
any polynomial over an `I`-adically complete ring. Mathlib's
`IsAdicComplete.henselianRing` uses the same argument but states it for
monic polynomials only. 10.10(iii) needs the general version, because
`f(x, y)` need not be monic in `y`. In 10.10(i) a simple root has root
multiplicity one, and the lifted root also has a unit derivative. The
monic hypothesis that (i) inherits from 10.9 is not needed. In (iii),
`f` lies in `k[X][Y]` with `x` the inner variable.

Exercise 10.11 asks for a local ring that is not Noetherian although
its completion is Noetherian and finite over it. The hint's example,
germs of smooth functions, needs Borel's theorem, which Mathlib lacks.
`Converse.exercise10_11` uses `ℤ_[2] ⊕ ℚ_[2]` instead, with zero
multiplication on `ℚ_[2]`. The hint's argument goes through unchanged.
Since `2` divides every element of `ℚ_[2]`, each power of the maximal
ideal contains `ℚ_[2]`. So the intersection of the powers is nonzero,
Krull's intersection theorem fails and the ring is not Noetherian. The
ring maps onto its completion, and the completion is a quotient of
`ℤ_[2]`. The general construction is stated for any complete Noetherian
local ring `R` and nonzero module `M` on which some element of the
maximal ideal acts surjectively.

# Dimension Theory · FE #200 · Chapter10 modules

The ticket and author brief name Dimension Theory, Hilbert functions and
systems of parameters. They label this Chapter 10. In the supplied S1
these are **Chapter 11**, printed pp. 116–126 (PDF 125–135). Chapter 10
is Completions, pp. 100–115. This work follows the named topic and the
requested Lean path, keeping S1 numbers throughout. It does not claim
coverage of Completions or its exercises. The private copy matched the
[recorded SHA-256](EXERCISE_INVENTORY.md#source-identity-and-verification).

Names below are in `AtiyahMacdonald.Chapter10`. The 27 numbered results
comprise **4 theorems, 9 propositions, 12 corollaries and 2 lemmas**.
All have Lean treatments. There are 25 proofs under the source conventions
and two propositions with a corrected result and obstruction. Exercises
are counted separately in [QUEUE.md](QUEUE.md).

| S1 | Kind | Statement | Lean name | Status |
|---|---|---|---|---|
| 11.1 | Theorem | Integral Hilbert series has denominator given by the positive generator weights | GradedData.hilbertSerre, GradedData.accOfFinite | Proved |
| 11.2 | Corollary | Unit weights give an eventual rational polynomial of degree pole order minus one | GradedData.hilbertFunction, coefficientPolynomial | Proved |
| 11.3 | Proposition | Regular homogeneous multiplication lowers pole order by one | regularPole, zeroPoleObstruction | Corrected and obstruction proved |
| 11.4 | Proposition | Stable primary filtrations have finite quotient lengths, eventual polynomial of bounded degree and invariant leading term | filtrationLength, filtrationPolynomial, filtrationInvariance | Proved |
| 11.5 | Corollary | Ring colengths of primary powers have polynomial degree at most the generator count | characteristicPolynomial | Proved |
| 11.6 | Proposition | Changing the ideal with maximal radical preserves degree | degreeInvariance | Proved |
| 11.7 | Proposition | The common degree bounds the minimum generator count from below | degreeUpper | Proved |
| 11.8 | Proposition | Modding out a finite module by a regular scalar strictly drops characteristic degree | regularModuleDrop, degreeDrop, zeroModuleObstruction | Corrected and obstruction proved |
| 11.9 | Corollary | Regular principal quotient drops the ring degree by at least one | regularCharacteristic | Proved |
| 11.10 | Proposition | Chain dimension is bounded above by characteristic degree | dimensionLower | Proved |
| 11.11 | Corollary | Noetherian local rings have finite dimension | finiteDimension | Proved |
| 11.12 | Corollary | Prime heights are finite and strict descent is well founded | primeDescent | Proved |
| 11.13 | Proposition | A primary ideal with maximal radical can be generated by a system of parameters | parameters | Proved |
| 11.14 | Theorem | Krull dimension, characteristic degree and least primary generator count coincide | dimensionTheorem, characteristicPolynomial | Proved |
| 11.15 | Corollary | Cotangent dimension bounds Krull dimension | embeddingDimension | Proved |
| 11.16 | Corollary | Minimal primes over r generators have height at most r | heightBound | Proved |
| 11.17 | Corollary | Minimal primes over a regular nonunit have height one | principalHeight | Proved |
| 11.18 | Corollary | A regular element of the maximal ideal cuts dimension by one | hypersurfaceDimension | Proved |
| 11.19 | Corollary | Maximal-adic completion preserves dimension | completionDimension | Proved |
| 11.20 | Proposition | A homogeneous relation on parameters vanishing to one higher order has all coefficients in the maximal ideal | parameterCoefficients | Proved |
| 11.21 | Corollary | Parameters are algebraically independent over a coefficient field | parameterIndependence | Proved |
| 11.22 | Theorem | Polynomial associated graded ring, cotangent dimension d and d generators of the maximal ideal are equivalent | PolynomialGraded, regularEquivalences | Proved |
| 11.23 | Lemma | Separated powers and a domain associated graded ring imply a domain | InitialForms, domainOfGraded | Proved |
| 11.24 | Proposition | Regularity is equivalent before and after completion | completionRegular | Proved |
| 11.25 | Theorem | At every closed point of an irreducible affine variety the local dimension equals function-field transcendence degree | affineDimension | Proved |
| 11.26 | Lemma | Under an integral extension of domains over a normal base, maximal ideals contract to maximal ideals of equal local dimension | integralLocalDimension | Proved |
| 11.27 | Corollary | Every maximal localization of the affine coordinate domain has full dimension | closedPointDimension | Proved |

## Source conventions and obstructions

On p. 117 the degree of the zero polynomial is −1. `degreeSucc` encodes
degree plus one. For strict degree comparisons `Polynomial.degree` puts
zero below every nonzero polynomial. For ring characteristic polynomials
the local ring is nontrivial, so one can use `natDegree` directly.

* **11.3.** The additive invariant is arbitrary. Take it identically zero
  on finite modules over a field, with the graded polynomial ring in one
  variable as module over itself and multiplication by the variable.
  The map is injective. Both series vanish, so neither has a pole and the
  integer equality would say 0 = −1. If order at zero is left undefined,
  the conclusion is undefined instead. The Lean obstruction works for
  every family and operator. The corrected theorem assumes positive pole
  order and positive homogeneous degree. Degree zero also needs care if
  allowed in the statement on p. 118. Multiplication by 1 on a polynomial
  ring in two variables with ordinary vector-space dimension gives the
  zero quotient, dropping the order from 2 to 0. For positive degree k the
  proof removes a single factor of 1−t, since the geometric sum evaluates
  to k at 1.
* **11.8.** The zero module is finite and multiplication by 1 is injective.
  Its quotient is again zero, so the asserted strict drop fails. The proof
  for a nonzero module uses Nakayama to exclude zero characteristic
  polynomial. The unrestricted version gives the precise exceptional
  alternative. In 11.9 even a unit is allowed. The quotient length is
  then constantly zero, which satisfies the inequality.

## Representations and Mathlib differences

* In 11.1–3 the degree-zero ring acts on an ambient module. `GradedData`
  records the finite homogeneous components and commuting generator
  actions. `Coordinates` supplies the degree projections and algebra
  generation. `accOfFinite` derives graded ACC from finite generation
  over the Noetherian algebra. The component finiteness and Noetherian
  degree-zero ring established in the introduction on p. 116 are explicit
  in this interface. There is no separate conversion from a bundled
  Mathlib grading. An additive invariant is restricted to submodules,
  evaluated on a subquotient by subtraction. Its exactness law is the
  first isomorphism theorem for a map into a quotient. The invariant may
  take values in any abelian group. Integral polynomials act on its
  coefficient sequences through the shift (`convolve`), which for integer
  values is multiplication in `ℤ⟦t⟧`. The induction
  passes to the graded kernel and cokernel of the last operator.
  Mathlib's Hilbert polynomial starts with a rational series. The
  denominator proof precedes that step here, and truncation detects
  full cancellation, including a zero numerator.
* A filtration in Mathlib may start below the whole module. The source's
  initial term is explicit. For 11.4 the interval between consecutive
  terms carries negative colength as weight. Stability of subfiltrations
  supplies the base case of the same induction. Summing the layers adds
  one denominator factor. Leading terms are compared using eventual
  inequalities under shifts. For 11.8–10 the Artin–Rees estimate is
  applied to the image of an injection. The resulting difference of
  shifted polynomials bounds growth even after further quotienting.
  In 11.9 lengths are taken over the original ring, which gives the same
  length by surjectivity onto the quotient. Powers of the image maximal
  ideal act by the images of the original powers. The source's primary
  condition is expressed by maximal radical, which implies primary.
* In 11.11–18 Mathlib's chain dimension lives in `WithBot ℕ∞`. Height
  and generator bounds use explicit casts. The parameter construction
  upgrades a minimal-prime witness to the required primary ideal.
  For 11.19 and 11.24, `completeQuotient` presents the completion as a
  quotient of a Noetherian finite-variable power-series ring by lifting
  the residue surjection. Flatness and the closed fibre compute its
  dimension. Mathlib supplies equality of maximal-ideal generator counts.
* In 11.20 a generic direction in the polynomial ring over the base
  gives a height contradiction with d−1 equations, valid over finite
  residue fields too. In 11.21 the lowest homogeneous terms suffice even
  for a subfield whose residue map is not onto. In 11.22 the graded
  isomorphism is written componentwise. Surjectivity means homogeneous
  representatives exist in each degree. The kernel consists exactly of
  forms with coefficients in the maximal ideal. Evaluation respects
  products and the variables have degree one. In 11.23 `InitialForms`
  records the unit, kernels and multiplication of the homogeneous class
  maps into a graded ring. The proof works for any such realization and
  does not construct a general associated-graded ring functor.
* In 11.25–27 the integral finite-type algebra is the coordinate ring
  and a maximal ideal represents a closed point. Normalization and
  going down yield the result over every field. The contraction lemma
  uses faithful scalar action to express an inclusion and needs no
  Noetherian hypothesis.

The [Dimension Theory exercises](QUEUE.md#dimension-theory-exercises--fe-200--chapter10-modules)
have **7 proved and 0 queued**. Across the book this gives **208 proved,
9 with counterexamples and 0 queued** out of 217 end exercises.

Exercise 11.1 is `nonsingularRegular`. The maximal ideal of
`A = k[x]/(f)` at `P` is given by its preimage, the ideal `M` of
polynomials vanishing at `P`. The map `k[x]_M → A_𝔪` is onto with
kernel `(f)`. `quotientRegular` shows that the quotient of a regular
local ring by a non-zero-divisor `x` of its maximal ideal is regular
exactly when `x ∉ 𝔪²`. It combines Mathlib's dimension drop with its
count of generators under a surjection. Mathlib supplies the regularity
of `k[x]_M`. `taylorRemainder` is the first-order Taylor expansion at
`P`, so `f ∈ M²` iff every `∂f/∂xᵢ` vanishes at `P`. The proof needs
only `f ≠ 0` and works over any field. The book's hypotheses that `k`
is algebraically closed and `f` irreducible are not used.

Exercise 11.2 is `parameterSeries`. `substitute` sends a series to the
`𝔪`-adic limit of the values at `x` of its truncations. It is built from
Mathlib's `AdicCompletion.liftRingHom` and the total-degree truncations
of `MvPowerSeries`. Krull's intersection theorem shows that every ideal
is `𝔪`-adically closed. So the value of a series differs from that of
its truncation below degree `n` by an element of `(x)ⁿ`. For a nonzero
series in the kernel, the lowest homogeneous part of degree `s` then
takes a value in `(x)ˢ⁺¹`. By `parameterCoefficients` (11.20) its
coefficients lie in `𝔪`, and since they come from `k` they vanish. For
finiteness, monomials in generators of `𝔪` span `A` over `k` modulo a
power of `𝔪` inside `(x)`. `exists_approxSeq` refines an approximation by
combinations of these monomials one degree at a time, which is the
successive approximation behind the hint (10.24). The coefficients
converge to power series.

Exercise 11.4 is `nagataDomain`. The variables of `k[x₁, x₂, …]` are
indexed from `0`, so `X n` is the book's `x_{n+1}` and `m i` is the
book's `m_{i+1}`. `nagataBlock k m i` is the ideal of the `i`-th block of
variables and `nagataSet k m` is the complement of their union. An ideal
disjoint from `S` lies in one block (`exists_le_nagataBlock`). A nonzero
`f` in the ideal lies in only finitely many blocks. For `g` in the ideal
and `v` the first variable of a block beyond the variables of `g`, the
block containing `g + f · X v` contains `g`, and also `f` unless `g = 0`.
Finite prime avoidance finishes. So the maximal ideals of `S⁻¹A` are the
`S⁻¹pᵢ`, and each nonzero element lies in finitely many of them.
`splitVars` writes `A` as a polynomial ring over the polynomial ring in
the other variables. So `A_{pᵢ}` is a localization of `K[X_j]` for the
block variables, with `K` a fraction field, and is Noetherian. Exercise
7.9 then gives that `S⁻¹A` is Noetherian. The height of `pᵢ` is at least
the number of its variables through the chain of variable ideals, and at
most that number by Krull's height theorem in `A_{pᵢ}`. The book's
positivity of `m₁` is not used.

Exercise 11.5 is `GradedData.grothendieckSeries`. The printed exercise asks
to reformulate 11.1 in terms of `K(A₀)` and cites Chapter 7, Exercise 25.
The Grothendieck group is constructed in Exercise 26, `Chapter07.Grothendieck`.
`GradedData.hilbertSerreGroup` is 11.1 for an additive weight with values in
any abelian group `G`. A series in `G⟦t⟧` is its coefficient sequence, and
`convolve` lets `ℤ[t]` act through the shift. The conclusion is that
`∏ (1 − t^{kᵢ}) · ∑ λ(Mₙ) tⁿ` has finitely many nonzero coefficients, so it
lies in `G[t]`. `hilbertSerre` and the Samuel function of 11.4 are the
integer case, where the action is multiplication of power series.
`AdditiveWeight.ofAdditive` restricts an additive function on finitely
generated modules to finitely generated submodules. Its subquotient law
compares two short exact sequences with the same quotient `(V + fU)/V`.
With `γ` as the weight, `P(M, t) = ∑ γ(Mₙ) tⁿ` satisfies the statement in
`K(A₀)[t]`. Every integer-valued additive `λ` factors as `λ₀ ∘ γ` by
7.26(i). Applying `λ₀` coefficientwise therefore recovers 11.1 for `λ`.
The theorem proves that specialization as its second clause.
