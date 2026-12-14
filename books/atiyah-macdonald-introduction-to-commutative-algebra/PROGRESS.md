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
