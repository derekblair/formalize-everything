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
