# David Marker · Model Theory: An Introduction

Springer GTM 217 (2002) · [FE #72 and ten follow-ups](https://github.com/derekblair/formalize-everything/issues/72) · Research snapshot, 14 December 2026 UTC

## Scope and census

[Springer](https://link.springer.com/book/10.1007/b98860) identifies the edition. [Marker's contents](https://homepages.math.uic.edu/~marker/mtcont.html) give the eight-chapter progression. For finer resolution I used **only numbering metadata** from [alihmian/Marker-Model-Theory, transcription/reference-index.md](https://github.com/alihmian/Marker-Model-Theory/blob/dc2a8411c3e014060d4d95886b02317b4367f119/transcription/reference-index.md) (HEAD 29 September 2026, SHA-256 of raw index `16013b196ab65b2b8e8863f3af881b9459fccd831b5c87f51a3c7b272674c2b8`). This is an independent concordance, subject to transcription error. No book download. Numbers and short topic keys below locate statements, without reproducing their text. Check the licensed edition and errata before freezing signatures.

I split the pipe rows starting with a chapter digit or appendix letter followed by a dot, checked uniqueness of both ID and label, then grouped by first component and environment. Count one node per definition, theorem, proposition, lemma or corollary (D/T/P/L/C), including results in end material even when a proof is deferred or cited. X counts exercises separately. Other covers 21 examples, one remarks entry and one conjecture.

| Part | D | T | P | L | C | Nodes | X | Other | All |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 10 | 1 | 5 | 4 | 1 | 21 | 19 | 12 | 52 |
| 2 | 9 | 14 | 10 | 15 | 4 | 52 | 35 | 0 | 87 |
| 3 | 14 | 17 | 6 | 17 | 23 | 77 | 36 | 1 | 114 |
| 4 | 17 | 28 | 16 | 17 | 18 | 96 | 46 | 5 | 147 |
| 5 | 8 | 11 | 1 | 21 | 6 | 47 | 13 | 0 | 60 |
| 6 | 20 | 18 | 4 | 28 | 16 | 86 | 36 | 0 | 122 |
| 7 | 19 | 18 | 0 | 25 | 15 | 77 | 23 | 0 | 100 |
| 8 | 12 | 15 | 0 | 15 | 5 | 47 | 16 | 5 | 68 |
| 1–8 | 109 | 122 | 42 | 142 | 88 | 503 | 224 | 23 | 750 |
| A | 3 | 3 | 7 | 8 | 2 | 23 | 0 | 0 | 23 |
| B | 3 | 4 | 0 | 8 | 3 | 18 | 0 | 0 | 18 |
| Total | 115 | 129 | 49 | 158 | 93 | 544 | 224 | 23 | 791 |

**Plan for 503 chapter nodes, 544 with appendices.** Even excluding definitions leaves 394 chapter results. Chapters 1–5 alone total 293, a possible scale comparison for the screen's 290–310, with no evidence that the screen used that cutoff. Chapters 1–6 total 379. Exercises add at least 224 tasks if included, often multipart. Neither supporting lemmas nor splitting conjunctions are priced here.

## Verdict on the screen

**Hold Marker.** The distinctive opportunity is a connected treatment of types, categoricity and stable groups. There is no longer a defensible first-proof pitch for omitting types or uncountable categoricity. In particular, [Lean Eval recorded a passing solution on August 6](https://github.com/leanprover/lean-eval-submissions/issues/955#issuecomment-5201092762), before the November screen. A passing benchmark and a maintainable import are different deliverables.

| Claim from #72 | Finding on December 14 |
|---|---|
| Whole book open | Plausible within the search below. No complete proof corpus keyed to the text surfaced. A transcription and exercise solutions do not establish one. |
| 34 Mathlib files based directly on Marker | Count confirmed. Attribution unsupported. There are close semantic matches and representation changes. |
| TauCeti closed §3.3 | Confirmed for real projection and parameter-definability. Uniform ordered-ring QE across real closed fields needs separate evidence. |
| Chapters 4–7 completely open in every prover | False. Even the first-order family omission result alone refutes this. Additional work includes EM term models, saturation, isolated types and the categoricity benchmark. |
| #7, up six, ahead of Cutland | 13 → 7 is six and 7 precedes 11 in the issue's ranking. These are historical judgments. No common costed scope or live comparative result establishes a best logic book. |

The November v4 [review recorded in #72](https://github.com/derekblair/formalize-everything/issues/72) reports 41/503 and 43/544 as covered. These are historical figures from a different audit. This refresh independently recomputes the denominator and checks screen claims and selected dependencies. It neither imports the old classifications nor treats unexamined items as open.

## Reproducible evidence

Default GitHub HEAD snapshots below, UTC dates in 2026. Paths below each key are relative to its base and omit `.lean`. Source inspection checks signatures and proof routes, with no build, axiom audit, dependency compatibility test or licensing clearance. A **match** refers to the stated mathematical endpoint only. A **bridge** names a remaining translation or missing hypothesis. A **lead** gives no reuse credit.

| Key | Repository and pinned tree | Date | Base |
|---|---|---|---|
| M | [leanprover-community/mathlib4 · d13cbaa0e93b11069dfc3646e04aa9e004ab2e54](https://github.com/leanprover-community/mathlib4/tree/d13cbaa0e93b11069dfc3646e04aa9e004ab2e54) | 12-14 | Mathlib |
| T | [TauCetiProject/TauCeti · c365a176b613cdadbb97d3749a58b899f59b0512](https://github.com/TauCetiProject/TauCeti/tree/c365a176b613cdadbb97d3749a58b899f59b0512) | 12-14 | TauCeti |
| N | [NoneMore/MorleyCategoricityTheorem · 14c8f9026a8599ac0e27127192d471a8a9a989db](https://github.com/NoneMore/MorleyCategoricityTheorem/tree/14c8f9026a8599ac0e27127192d471a8a9a989db) | 12-10 | MorleyCategoricityTheorem/ModelTheory |
| F | [cameronfreer/infinitary-logic · 518a366cba97b1ae8c4dc64a297a396939bc3e0b](https://github.com/cameronfreer/infinitary-logic/tree/518a366cba97b1ae8c4dc64a297a396939bc3e0b) | 10-20 | InfinitaryLogic |
| S | [Mathias-Stout/Many-sorted-model-theory · 72fe6a5f08d4e6a58b207132f82cc3de93e57131](https://github.com/Mathias-Stout/Many-sorted-model-theory/tree/72fe6a5f08d4e6a58b207132f82cc3de93e57131) | 11-18 | MultisortedLogic |
| A | [facebookresearch/atlas-lean · 5d2bbea27beea4c52237341f01ad734ae807f723](https://github.com/facebookresearch/atlas-lean/tree/5d2bbea27beea4c52237341f01ad734ae807f723) | 12-14 | WantedExt |
| I | [isabelle-prover/mirror-afp-devel · b839bf451c63c6d7645c9f2d514b2ad88934a2fd](https://github.com/isabelle-prover/mirror-afp-devel/tree/b839bf451c63c6d7645c9f2d514b2ad88934a2fd) | 12-10 | thys |
| E | [leanprover/lean-eval · 063acb7e9c63ae1c1a6b40fcecd58c5406796994](https://github.com/leanprover/lean-eval/tree/063acb7e9c63ae1c1a6b40fcecd58c5406796994) | 12-05 | generated/morley_categoricity_theorem |

M and T both specify Lean 4.37.0-rc2, N and S 4.36.0, F 4.36.0-rc1 in root `lean-toolchain`. A is a comparison only. Observe the ML-use caution raised in #72 for atlas before any proposed dependency. No atlas code is needed here.

**Search boundary.** Web queries combined the book title, Marker, formalization, Lean, Coq, Isabelle and Agda, then Morley categoricity, Ryll–Nardzewski, omitting types and Ehrenfeucht–Mostowski separately with prover names. GitHub repository search `Marker "model theory"` returned the index project and [exercise solutions](https://github.com/jucaballero815/markers-model-theory-an-introduction-solutions). Code queries included `MorleyCategoricity`, `MorleyRank`, `RyllNardzewski categorical`, `indiscernible Ehrenfeucht`, `HasQuantifierElimination IsRealClosed` in Lean, `omitting_types` in Coq, `MorleyRank` in Agda and `indiscernibles` in Isabelle. I also checked I's path index. The tempting `Morley_Theorem` entry concerns triangles. These are discovery probes, sensitive to naming, visibility and indexing. No negative inference from a rate-limited query. The decisive Morley hit came via web and issue search, missed by code-only discovery.

For closer comparison I searched M and T's ModelTheory sources (34 and 263 Lean files respectively, from pinned archives, also matched by path counts, T's **overall** recursive API tree was truncated), N, F and S for rank, categoricity and indiscernibility terms and read the declarations cited below. S `Basic` 471 indexes languages by sorts and `Satisfiability` 123 proves finite satisfiability suffices for formula sets. An alternative foundation would need a one-sort comparison. No claim of absence across all provers follows from this search.

### What Mathlib supplies

M paths in this table start at `ModelTheory/`. Neither a case-insensitive search for Marker in these sources and `docs/references.bib` at repository root nor the repository code query `Marker2002` substantiated the claimed attribution. T's semialgebraic QE module explicitly cites Marker §3.3.

| Book anchors | Evidence and boundary |
|---|---|
| 1.1.1–6, 1.3.1 | `Basic` 62 `FirstOrder.Language` uses arity-indexed families of function and relation symbols. Use nullary functions for constants and supply nonempty domains. `Semantics` 250 `BoundedFormula.Realize` separates free assignments and finite bound slots. `Definability` 55,67 `Definable`, `definable_iff_exists_formula_sum` give the parameters-as-variables bridge. Named-variable substitution still needs transport. |
| 2.5.19–20, 2.1.4 | `Ultraproducts` 149,157 `realize_formula_cast`, `sentence_realize` give Łoś via eventual truth for the ultrafilter product. `Satisfiability` 102 `isSatisfiable_iff_isFinitelySatisfiable` matches semantic compactness. Syntactic proof completeness in 2.1.2 is a separate target. |
| 2.2.1,3,5,6 | `Satisfiability` 387,506,510 `IsComplete` includes satisfiability, `Categorical` asks for pairwise isomorphism at fixed size and can hold vacuously. `Categorical.isComplete` takes satisfiability, infinite models, infinite cardinal and language bound. `Algebra/Field/IsAlgClosed` 145,165 `ACF_categorical` works above ℵ₀ for `Theory.ACF p`, `ACF_isComplete` requires p prime or zero. Distinguish the existence check and the general transfer theorem. |
| 2.3.1–7 | `ElementarySubstructures` 43,50,130 bundle agreement on finite tuples with a substructure and give the existential witness test `isElementary_of_exists`. `Skolem` 84,128 `skolem₁_reduct_isElementary`, `exists_elementarySubstructure_card_eq` give elementary reducts and a submodel containing s of prescribed infinite size between max(∣s∣,∣L∣) and ∣M∣. N `SkolemExpansion` 182,192,241,249 adds expansion and reduct model directions, size max(ℵ₀,∣L∣) and `Substructure.isElementary_reduct`. Check iterated witness closure before relying on full Skolemization. |
| 4.1.1–4,8 | `Types` 86–92,188,204,242 `CompleteType` uses maximal theories with constants, `typeOf` evaluates tuples and `exists_modelType_is_realized_in` produces some realizing model. `Topology/Types` 57,74 supplies clopens and compactness. A partial type over A and an elementary extension of a **specified** model require further work with diagrams. |

### The Morley evidence trail

E [Challenge](https://github.com/leanprover/lean-eval/blob/063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/morley_categoricity_theorem/Challenge.lean) 5–11 states `morley_categoricity_theorem` with a placeholder. Comparing the [May 28](https://github.com/leanprover/lean-eval/blob/3d1b344903182d68871e836a0ea1607ce8ac280b/generated/morley_categoricity_theorem/Challenge.lean) and [August 17](https://github.com/leanprover/lean-eval/blob/a643dc66cf05e3495ec5f421585352e03708db26/generated/morley_categoricity_theorem/Challenge.lean) revisions with E shows only import changes. A `ModelTheory/MorleyCategoricityWanted` uses `theorem_wanted`. The evidence for solutions is instead the explicit per-problem result under each submission.

| Result date and record | Submitted repository | Submitted revision reported there |
|---|---|---|
| [08-06 pass](https://github.com/leanprover/lean-eval-submissions/issues/955#issuecomment-5201092762) | Vilin97/lean-eval-ado | `2733cd5cc1030c952cf73690339631f54dbd0538` |
| [08-16 pass](https://github.com/leanprover/lean-eval-submissions/issues/1065#issuecomment-5306987129) | humanfia/lean-eval | `043d98b3ca23a7139c2453bdc5c2e0d6ee62ed97` |
| [08-29 pass](https://github.com/leanprover/lean-eval-submissions/issues/1481#issuecomment-5460883234) | AxiomMath/lean-eval-submissions-final | `b092f7455ac0cf0c405e42fbb669ef8144de9fd9` |
| [09-05 pass](https://github.com/leanprover/lean-eval-submissions/issues/1686#issuecomment-5554058719) | lukerj00/tau-lean-eval-submission | `c1d991d8ed9d340e06ac50aa87cbe1985b646c4f` |

GitHub commit lookups at HEAD and the recorded revisions returned 404 for all four in this session. These are submission identifiers, **not verified source pins**. [#955](https://github.com/leanprover/lean-eval-submissions/issues/955) also claims EM counting, rank, degree and prime models. The comparator result for categoricity does not certify those individual interfaces. N's public root import list `MorleyCategoricityTheorem.lean` and source search reveal substantial intermediate work, without a corresponding final categorical declaration located at N.

## Numbered inventory

Read each line as ID, kind and search key derived from the index label. E = example, R = remarks, Q = conjecture. Every row starts unassessed for reuse unless compared explicitly in this dossier. No coverage percentage is inferred from the labels.

### 1

- 1.1.1 D language
- 1.1.2 D structure
- 1.1.3 D embedding
- 1.1.4 D terms
- 1.1.5 D formulas
- 1.1.6 D satisfaction
- 1.1.7 R formula abbreviations
- 1.1.8 P quantifier free substructures
- 1.1.9 D elementary equivalence
- 1.1.10 T isomorphism elementary equivalence
- 1.2.1 E infinite sets
- 1.2.2 E linear orders
- 1.2.3 E equivalence relations
- 1.2.4 E graphs
- 1.2.5 E groups
- 1.2.6 E ordered abelian groups
- 1.2.7 E left modules
- 1.2.8 E rings and fields
- 1.2.9 E ordered fields
- 1.2.10 E differential fields
- 1.2.11 E peano arithmetic
- 1.2.12 D logical consequence
- 1.2.13 P logical consequence examples
- 1.3.1 D definable set
- 1.3.2 P arithmetic undecidable
- 1.3.3 L closure definable
- 1.3.4 P definable sets closure
- 1.3.5 P automorphisms preserve definability
- 1.3.6 C reals undefinable in complex
- 1.3.7 L graph vertex types
- 1.3.8 L graph order correspondence
- 1.3.9 D interpretable
- 1.3.10 L imaginaries basic facts
- 1.4.1 X boolean combinations and prenex form
- 1.4.2 X finite structure sentence
- 1.4.3 X number of structures
- 1.4.4 X axiomatization
- 1.4.5 X elementary classes
- 1.4.6 X unsatisfiable theory
- 1.4.7 X finite spectra
- 1.4.8 X integer groups elementary inequivalence
- 1.4.9 X definable functions
- 1.4.10 X definable closure
- 1.4.11 X algebraic closure
- 1.4.12 X interpretable finite field extensions
- 1.4.13 X two adic integers
- 1.4.14 X interpretations in graphs
- 1.4.15 X expansions and reducts
- 1.4.16 X pure interpretations
- 1.4.17 X relational languages
- 1.4.18 X imaginaries lemma
- 1.4.19 X interpretability in imaginaries

### 2

- 2.1.1 P proofs recursively enumerable
- 2.1.2 T completeness
- 2.1.3 C consistent satisfiable
- 2.1.4 T compactness
- 2.1.5 D witness property
- 2.1.6 L maximal finite consequence
- 2.1.7 L henkin model
- 2.1.8 L henkin extension
- 2.1.9 L finite satisfiability choice
- 2.1.10 C maximal finitely satisfiable
- 2.1.11 T compactness cardinality
- 2.1.12 P compactness torsion
- 2.1.13 P nonstandard natural
- 2.1.14 L compactness finite consequence
- 2.2.1 D complete theory
- 2.2.2 P models all infinite cardinalities
- 2.2.3 D categorical
- 2.2.4 P divisible groups categorical
- 2.2.5 P acf categorical
- 2.2.6 T vaught test
- 2.2.7 D decidable theory
- 2.2.8 L recursive complete decidable
- 2.2.9 C acf decidable
- 2.2.10 C lefschetz principle
- 2.2.11 T ax injective surjective
- 2.3.1 D elementary embedding
- 2.3.2 D diagrams
- 2.3.3 L diagram embeddings
- 2.3.4 T upward lowenheim skolem
- 2.3.5 P tarski vaught
- 2.3.6 L skolemization
- 2.3.7 T downward lowenheim skolem
- 2.3.8 D universal axiomatization
- 2.3.9 T universal preservation
- 2.3.10 D elementary chain
- 2.3.11 P elementary chain union
- 2.4.1 T dlo categorical
- 2.4.2 T random graph categorical
- 2.4.3 L random extension probability
- 2.4.4 T graph zero one law
- 2.4.5 P infinite game isomorphism
- 2.4.6 T ehrenfeucht fraisse
- 2.4.7 L finite game determinacy
- 2.4.8 L finite depth formulas
- 2.4.9 L finite game depth
- 2.4.10 P discrete orders complete
- 2.4.11 L finite back and forth
- 2.4.12 D infinitary logic
- 2.4.13 L scott formula
- 2.4.14 L scott rank
- 2.4.15 T scott isomorphism
- 2.5.1 X non archimedian fields
- 2.5.2 X arbitrarily large finite models
- 2.5.3 X rationals embed in linear orders
- 2.5.4 X ordered torsion free abelian groups
- 2.5.5 X infinite equivalence classes
- 2.5.6 X skolem paradox
- 2.5.7 X overspill
- 2.5.8 X closure under elementary extension
- 2.5.9 X elementary intermediate structures
- 2.5.10 X universal consequences and substructures
- 2.5.11 X elementary amalgamation
- 2.5.12 X universal formula preservation
- 2.5.13 X cycle free bijection categoricity
- 2.5.14 X exponent two groups
- 2.5.15 X inductive theories
- 2.5.16 X finitely axiomatizable uncountably categorical
- 2.5.17 X existentially closed models
- 2.5.18 X ultrafilters
- 2.5.19 X ultraproducts
- 2.5.20 X ultraproduct compactness
- 2.5.21 X ultraproducts finite fields
- 2.5.22 X ultrapowers
- 2.5.23 X effective henkin constructions
- 2.5.24 X henkin forcing
- 2.5.25 X definable skolem functions
- 2.5.26 X skolem functions universal theory
- 2.5.27 X many linear orders
- 2.5.28 X ehrenfeucht finite countable models
- 2.5.29 X elementary equivalence ordinals
- 2.5.30 X back and forth rank lemma
- 2.5.31 X infinitary compactness failure
- 2.5.32 X isomorphism infinitary equivalence
- 2.5.33 X infinitary quantifier depth
- 2.5.34 X back and forth systems
- 2.5.35 X invariant borel sets
- 2.5.36 T keisler shelah

### 3

- 3.1.1 D quantifier elimination
- 3.1.2 L dlo finite isomorphism
- 3.1.3 T dlo qe
- 3.1.4 T qe common substructure
- 3.1.5 L qe one existential
- 3.1.6 C qe witness test
- 3.1.7 L dag simply closed
- 3.1.8 L divisible hull
- 3.1.9 T dag qe
- 3.1.10 D strongly minimal theory
- 3.1.11 C dag strongly minimal
- 3.1.12 C qe prime simple
- 3.1.13 D model complete
- 3.1.14 P qe model complete
- 3.1.15 P model complete prime complete
- 3.1.16 L ordered divisible hull
- 3.1.17 C odag qe
- 3.1.18 D o minimal
- 3.1.19 L presburger prime models
- 3.1.20 L presburger simply closed
- 3.1.21 C presburger qe
- 3.1.22 P effective qe
- 3.2.1 L acf universal theory
- 3.2.2 T acf quantifier elimination
- 3.2.3 C acf model complete
- 3.2.4 L zariski closed basic facts
- 3.2.5 T hilbert basis
- 3.2.6 C zariski noetherian
- 3.2.7 L quantifier free constructible
- 3.2.8 C chevalley
- 3.2.9 C acf strongly minimal
- 3.2.10 L primary decomposition
- 3.2.11 T hilbert nullstellensatz
- 3.2.12 C radical ideal vanishing
- 3.2.13 D quasirational
- 3.2.14 P definable piecewise quasirational
- 3.2.15 P acf algebraic closure
- 3.2.16 L code finite tuples
- 3.2.17 D algebraic over imaginary
- 3.2.18 L imaginary algebraic transitivity
- 3.2.19 L acf algebraic representative
- 3.2.20 T acf elimination imaginaries
- 3.3.1 D orderable field
- 3.3.2 D formally real
- 3.3.3 T formally real orderable
- 3.3.4 D real closed field
- 3.3.5 T real closed characterizations
- 3.3.6 C rcf elementary class
- 3.3.7 D rcf theory
- 3.3.8 P rcf order definability
- 3.3.9 T rcf intermediate value
- 3.3.10 D real closure
- 3.3.11 L extend order square root
- 3.3.12 C ordered real closure
- 3.3.13 T unique ordered real closure
- 3.3.14 C rcf algebraically prime
- 3.3.15 T rcf quantifier elimination
- 3.3.16 C rcf complete decidable
- 3.3.17 D semialgebraic
- 3.3.18 C tarski seidenberg
- 3.3.19 C semialgebraic closure
- 3.3.20 C semialgebraic compact image
- 3.3.21 D positive semidefinite
- 3.3.22 T hilbert seventeenth
- 3.3.23 C rcf o minimal
- 3.3.24 L semialgebraic continuity point
- 3.3.25 C semialgebraic piecewise continuity
- 3.3.26 C rcf definable skolem
- 3.3.27 C semialgebraic curve selection
- 3.3.28 C rcf definable transversal
- 3.3.29 D semialgebraic cells
- 3.3.30 L semialgebraic uniform bound
- 3.3.31 T semialgebraic cell decomposition
- 3.4.1 X equivalence relations qe
- 3.4.2 X universal dag
- 3.4.3 X successor qe
- 3.4.4 X natural order qe
- 3.4.5 X dag algebraic closure
- 3.4.6 X z groups qe
- 3.4.7 X z groups structure
- 3.4.8 X presburger p adic construction
- 3.4.9 X integer order not definable
- 3.4.10 X presburger divisibility not qf
- 3.4.11 X presburger closures
- 3.4.12 X model completeness characterizations
- 3.4.13 X model companions
- 3.4.14 X model completions
- 3.4.15 X strongly minimal pregeometry
- 3.4.16 X definable quotient lemma
- 3.4.17 X irreducible varieties
- 3.4.18 X maximal ideals points
- 3.4.19 X acf elimination imaginaries
- 3.4.20 X polynomial bijection descent
- 3.4.21 X positive quantifier elimination
- 3.4.22 X projective varieties completeness
- 3.4.23 X orders on rational functions
- 3.4.24 X real order not qf
- 3.4.25 X real ring model completeness
- 3.4.26 X real closed closures
- 3.4.27 X semialgebraic functions algebraic
- 3.4.28 X real nullstellensatz
- 3.4.29 X cell homeomorphism
- 3.4.30 X semialgebraic dimension
- 3.4.31 X cell decomposition proof
- 3.4.32 X semialgebraic connected components
- 3.4.33 X o minimal ordered groups
- 3.4.34 X o minimal fields
- 3.4.35 X puiseux series
- 3.4.36 X open induction
- 3.4.37 T real exponential field
- 3.4.38 Q schanuel
- 3.4.39 T conditional real exp decidability
- 3.4.40 T ax kochen ersov
- 3.4.41 C artin large primes

### 4

- 4.1.1 D types
- 4.1.2 D realizes omits type
- 4.1.3 P type realization extension
- 4.1.4 C complete types realized
- 4.1.5 P same type automorphism extension
- 4.1.6 L extend partial elementary one
- 4.1.7 C extend partial elementary full
- 4.1.8 L stone compact disconnected
- 4.1.9 L type space maps
- 4.1.10 D isolated point type
- 4.1.11 P isolated type equivalences
- 4.1.12 E types dlo
- 4.1.13 P dlo types cuts
- 4.1.14 E types acf
- 4.1.15 D zariski spectrum
- 4.1.16 P types spectrum bijection
- 4.1.17 C spectrum compact
- 4.1.18 C acf count types
- 4.2.1 D isolated type
- 4.2.2 P isolated types realized
- 4.2.3 T omitting types
- 4.2.4 T omit countably many types
- 4.2.5 T pa elementary end extension
- 4.2.6 D prime model
- 4.2.7 D atomic model
- 4.2.8 T prime iff countable atomic
- 4.2.9 L isolated type projection
- 4.2.10 T prime model criterion
- 4.2.11 T few types isolated dense
- 4.2.12 D homogeneous model
- 4.2.13 P homogeneous automorphism extension
- 4.2.14 L atomic model homogeneous
- 4.2.15 T countable homogeneous isomorphism
- 4.2.16 C prime model unique
- 4.2.17 D kappa stable
- 4.2.18 T omega stable all cardinals
- 4.2.19 P omega stable isolated dense
- 4.2.20 T omega stable prime extension
- 4.2.21 L isolated types transitive
- 4.2.22 T omega stable prime extension unique
- 4.3.1 D saturated model
- 4.3.2 P saturation one types
- 4.3.3 P saturated homogeneous
- 4.3.4 P countable saturation characterization
- 4.3.5 C countable saturated unique
- 4.3.6 P countable homogeneous extension
- 4.3.7 T countable saturated existence
- 4.3.8 C few models saturated prime
- 4.3.9 E dlo saturated
- 4.3.10 E acf countable saturated
- 4.3.11 E rcf no countable saturated
- 4.3.12 T saturated extension bound
- 4.3.13 C gch saturated models
- 4.3.14 C regular saturated models
- 4.3.15 T stable saturated models
- 4.3.16 D universal model
- 4.3.17 L saturated universal
- 4.3.18 T saturated homogeneous universal
- 4.3.19 C saturated homogeneous universal
- 4.3.20 T saturated unique
- 4.3.21 L homogeneous embedding
- 4.3.22 C homogeneous all types saturated
- 4.3.23 T homogeneous unique by types
- 4.3.24 C number homogeneous models
- 4.3.25 P definability automorphisms
- 4.3.26 C definable fixed automorphisms
- 4.3.27 P algebraic finite orbit
- 4.3.28 P qe saturated test
- 4.3.29 D differentially closed field
- 4.3.30 P differential field algebra
- 4.3.31 C differentially closed extension
- 4.3.32 T dcf quantifier elimination
- 4.3.33 D two cardinal model
- 4.3.34 T vaught two cardinal
- 4.3.35 D vaughtian pair
- 4.3.36 L two cardinal vaughtian
- 4.3.37 L countable vaughtian pair
- 4.3.38 L homogeneous pair extension
- 4.3.39 C categorical no vaughtian pairs
- 4.3.40 L omega stable preserve countable types
- 4.3.41 T omega stable two cardinal upward
- 4.4.1 T countable categoricity types
- 4.4.2 C categorical algebraic closure bound
- 4.4.3 C infinite field not categorical
- 4.4.4 C categorical groups
- 4.4.5 L saturation naming parameters
- 4.4.6 T vaught not two models
- 4.4.7 D infinitary fragment
- 4.4.8 D scattered theory
- 4.4.9 L countable model height
- 4.4.10 L height transfer
- 4.4.11 L height isomorphism
- 4.4.12 T scattered countable model bound
- 4.4.13 L fragment diagrams borel
- 4.4.14 D analytic set
- 4.4.15 T analytic perfect set cardinality
- 4.4.16 T morley countable models
- 4.5.1 X dlo types automorphisms
- 4.5.2 X successor types
- 4.5.3 X types over definable closure
- 4.5.4 X algebraic types isolated
- 4.5.5 X isolated types algebraically closed field
- 4.5.6 X real closed types cuts
- 4.5.7 X arithmetic continuum types
- 4.5.8 X real spectrum
- 4.5.9 X real closed not homogeneous
- 4.5.10 X isolated type restriction
- 4.5.11 X isolated types parameters
- 4.5.12 X type space clopen
- 4.5.13 X unique extension quantifier elimination
- 4.5.14 X omitting types martins axiom
- 4.5.15 X aleph one like arithmetic
- 4.5.16 X independent unary predicates
- 4.5.17 X algebraically closed homogeneous saturated
- 4.5.18 X real closed saturation order
- 4.5.19 X z groups stability prime models
- 4.5.20 X finite equivalence classes omega stable
- 4.5.21 X dlo unstable
- 4.5.22 X refining equivalence relations
- 4.5.23 X interpretability stability saturation
- 4.5.24 X minimal models
- 4.5.25 X nonminimal prime models
- 4.5.26 X dense predicate no prime extension
- 4.5.27 X uniqueness prime extensions countable set
- 4.5.28 X o minimal prime models over sets
- 4.5.29 X homogeneous elementary union
- 4.5.30 X categorical homogeneous saturated
- 4.5.31 X saturated definable set size
- 4.5.32 X saturation naming parameters
- 4.5.33 X finite realizations algebraic
- 4.5.34 X saturated complementary unions
- 4.5.35 X expandability saturated models
- 4.5.36 X countably many successor copies
- 4.5.37 X ultraproduct countable saturation
- 4.5.38 X recursively saturated models
- 4.5.39 X robinson consistency
- 4.5.40 X bounded recursive saturation arithmetic
- 4.5.41 X tennenbaum theorem
- 4.5.42 X no vaughtian pair real closed fields
- 4.5.43 X differential types closures
- 4.5.44 X vaught conjecture incomplete theories
- 4.5.45 X finite relational qe categoricity
- 4.5.46 X categorical linear orders
- 4.5.47 T friedman initial segment
- 4.5.48 T countable stability spectrum
- 4.5.49 T two cardinal transfer results
- 4.5.50 T vaught conjecture classes

### 5

- 5.1.1 T ramsey
- 5.1.2 T finite ramsey
- 5.1.3 P continuum negative partition
- 5.1.4 T erdos rado
- 5.1.5 C erdos rado beth
- 5.2.1 D indiscernible set
- 5.2.2 D order indiscernibles
- 5.2.3 T existence order indiscernibles
- 5.2.4 L indiscernible automorphism extension
- 5.2.5 L indiscernibles change order type
- 5.2.6 L indiscernible elementary embedding
- 5.2.7 C many automorphisms
- 5.2.8 C indiscernibles omit type
- 5.2.9 T em few types
- 5.2.10 C uncountably categorical omega stable
- 5.2.11 C uncountably categorical no vaughtian pairs
- 5.2.12 L large dense order small dense subset
- 5.2.13 T stable order indiscernibles are sets
- 5.2.14 T erdos rado omitting types
- 5.2.15 T erdos rado two cardinal models
- 5.3.1 D stable theory
- 5.3.2 T unstable many models
- 5.3.3 D closed unbounded
- 5.3.4 L club intersections
- 5.3.5 L diagonal club intersection
- 5.3.6 D stationary set
- 5.3.7 D regressive function
- 5.3.8 L fodor
- 5.3.9 C stationary small union
- 5.3.10 L ulam stationary partition
- 5.3.11 L skolem hull indiscernible cuts
- 5.3.12 L coincident skolem hulls club
- 5.3.13 L skolem parameters club
- 5.3.14 L stationary uniform term
- 5.3.15 L stationary limit points
- 5.3.16 L earlier parameters below delta
- 5.3.17 L many models local upper bound
- 5.3.18 L many models contradictory cut
- 5.4.1 T paris harrington
- 5.4.2 D regressive min homogeneous
- 5.4.3 L ph large homogeneous
- 5.4.4 L finite regressive ramsey
- 5.4.5 L finite diagonal indiscernibles
- 5.4.6 D delta zero
- 5.4.7 L initial segment delta zero
- 5.4.8 L diagonal pa cut
- 5.4.9 T ph independence
- 5.5.1 X ramsey six
- 5.5.2 X indiscernible equivalence types
- 5.5.3 X free group indiscernibles
- 5.5.4 X saturated indiscernibles
- 5.5.5 X descending elementary chain
- 5.5.6 X order property
- 5.5.7 X finite beth two cardinal
- 5.5.8 X transfinite beth omitting
- 5.5.9 X elementary substructures club
- 5.5.10 X aleph one like dlo
- 5.5.11 X many linear orders direct
- 5.5.12 X delta zero absoluteness
- 5.5.13 X paris harrington growth

### 6

- 6.1.1 T morley categoricity
- 6.1.2 D strongly minimal
- 6.1.3 L acl closure properties
- 6.1.4 L strongly minimal exchange
- 6.1.5 D strongly minimal independence
- 6.1.6 L strongly minimal independent types
- 6.1.7 C strongly minimal indiscernibles
- 6.1.8 D strongly minimal basis
- 6.1.9 L strongly minimal basis cardinality
- 6.1.10 D strongly minimal dimension
- 6.1.11 T strongly minimal dimension isomorphism
- 6.1.12 C strongly minimal categoricity
- 6.1.13 L omega stable minimal formula
- 6.1.14 L no vaughtian pairs uniform finiteness
- 6.1.15 C no vaughtian pairs strong minimality
- 6.1.16 C no vaughtian pairs minimal over prime
- 6.1.17 L no vaughtian pairs prime over definable
- 6.1.18 T baldwin lachlan characterization
- 6.1.19 P uncountably categorical countable spectrum
- 6.1.20 L strongly minimal dimension spectrum
- 6.1.21 C parameter free minimal countable spectrum
- 6.1.22 T baldwin lachlan countable spectrum
- 6.1.23 T lachlan superstable countable spectrum
- 6.2.1 D morley rank in model
- 6.2.2 L morley rank parameter type
- 6.2.3 L morley rank elementary invariance
- 6.2.4 C morley rank common extension
- 6.2.5 D morley rank
- 6.2.6 D morley rank definable set
- 6.2.7 L morley rank basic properties
- 6.2.8 D totally transcendental
- 6.2.9 P morley degree finite
- 6.2.10 C strongly minimal rank degree
- 6.2.11 P totally transcendental no order property
- 6.2.12 D morley rank degree types
- 6.2.13 L rank degree distinguish types
- 6.2.14 T omega stable totally transcendental
- 6.2.15 D morley rank tuples
- 6.2.16 L morley rank types basic
- 6.2.17 L algebraic tuples preserve rank
- 6.2.18 C finite to one preserves rank
- 6.2.19 T strongly minimal rank dimension
- 6.2.20 L strongly minimal rank definable
- 6.2.21 D krull dimension
- 6.2.22 T krull dimension transcendence degree
- 6.2.23 C morley rank krull dimension
- 6.2.24 D generic point variety
- 6.2.25 L generic point full rank
- 6.2.26 L full rank constructible open
- 6.3.1 D forking extension
- 6.3.2 T nonforking existence
- 6.3.3 D definable type
- 6.3.4 L full rank intersection realized
- 6.3.5 T morley rank definability
- 6.3.6 C types finitely definable
- 6.3.7 C stable embedded definable set
- 6.3.8 P degree one nonforking definition
- 6.3.9 T nonforking algebraic definition
- 6.3.10 C nonforking definable over model
- 6.3.11 D stationary type
- 6.3.12 C types over models stationary
- 6.3.13 C algebraically closed types stationary
- 6.3.14 L model definability implies nonforking
- 6.3.15 D forking independence
- 6.3.16 L independence monotonicity
- 6.3.17 L independence transitivity
- 6.3.18 L independence finite basis
- 6.3.19 L independence symmetry
- 6.3.20 C independence concatenation
- 6.3.21 C independence algebraic closure
- 6.4.1 D constructible model
- 6.4.2 L constructible prime isolated
- 6.4.3 D sufficient set
- 6.4.4 L sufficient set properties
- 6.4.5 T uniqueness constructible models
- 6.4.6 L nonforking isolated restriction
- 6.4.7 L subset constructible
- 6.4.8 T uniqueness prime models
- 6.4.9 D differential closure
- 6.4.10 T differential closure unique
- 6.5.1 D morley sequence
- 6.5.2 T morley sequence indiscernibles
- 6.5.3 L indiscernibles finite exceptions
- 6.5.4 T omega stable saturated all cardinalities
- 6.5.5 T uncountable model indiscernibles
- 6.6.1 X categorical not strongly minimal
- 6.6.2 X no parameter free strong minimal
- 6.6.3 X successor dimension
- 6.6.4 X independent tuples empty base
- 6.6.5 X prime model dimensions
- 6.6.6 X morley rank basic properties
- 6.6.7 X morley degree without monster
- 6.6.8 X lower morley ranks
- 6.6.9 X countable rank bound
- 6.6.10 X tuple rank nonnegative
- 6.6.11 X tuple rank monotonicity
- 6.6.12 X strongly minimal independence agrees
- 6.6.13 X rank elementary maps
- 6.6.14 X zariski closure rank
- 6.6.15 X generic types zariski
- 6.6.16 X field freeness independence
- 6.6.17 X morley ranks theories
- 6.6.18 X differentially closed rank
- 6.6.19 X cantor bendixson analysis
- 6.6.20 X nonforking extension degree
- 6.6.21 X definable traces stable
- 6.6.22 X differential field constants
- 6.6.23 X rank fibers groups
- 6.6.24 X rank imaginaries
- 6.6.25 X u rank
- 6.6.26 X strong types
- 6.6.27 X finite equivalence relation theorem
- 6.6.28 X nonforking extensions conjugate
- 6.6.29 X definability implies nonforking
- 6.6.30 X open mapping theorem
- 6.6.31 X constructible prime existence
- 6.6.32 X differential closure constants
- 6.6.33 X extend finite morley sequence
- 6.6.34 X average type
- 6.6.35 X morley sequence determines type
- 6.6.36 X morley sequences tuples
- 6.6.37 T lascar u rank inequality

### 7

- 7.1.1 D linear algebraic group
- 7.1.2 T omega stable dcc
- 7.1.3 C definable injection surjective
- 7.1.4 C definable subgroups finite intersection
- 7.1.5 C centralizers definable
- 7.1.6 C connected component definable
- 7.1.7 D connected component group
- 7.1.8 L automorphism connected component
- 7.1.9 D type stabilizer
- 7.1.10 T type stabilizer definable
- 7.1.11 L stabilizer rank bound
- 7.1.12 L stabilizer connected component
- 7.2.1 D generic type group
- 7.2.2 L generic translation inverse
- 7.2.3 L generic finite index stabilizer
- 7.2.4 C generic stabilizer connected component
- 7.2.5 L connected unique generic
- 7.2.6 L product two generics
- 7.2.7 C connected generic square
- 7.2.8 L generic finite translates cover
- 7.2.9 T cyclic galois equations
- 7.2.10 T macintyre omega stable fields
- 7.2.11 T reineke minimal groups
- 7.2.12 C infinite definable abelian subgroup
- 7.2.13 C rank one abelian by finite
- 7.2.14 C minimal group divisible or exponent prime
- 7.3.1 D indecomposable set
- 7.3.2 T zilber indecomposability
- 7.3.3 L invariant indecomposability test
- 7.3.4 C connected conjugacy indecomposable
- 7.3.5 C derived group connected definable
- 7.3.6 T definably simple finite rank
- 7.3.7 C simplicity elementary equivalence
- 7.3.8 D faithful action
- 7.3.9 T abelian action interprets field
- 7.3.10 D solvable group
- 7.3.11 L solvable group facts
- 7.3.12 T solvable finite center interprets field
- 7.3.13 D nilpotent group
- 7.3.14 L nilpotent central series
- 7.3.15 T solvable nonnilpotent interprets field
- 7.4.1 D abstract variety
- 7.4.2 L variety examples
- 7.4.3 L varieties interpretable
- 7.4.4 D variety morphism
- 7.4.5 D variety product
- 7.4.6 L variety topology
- 7.4.7 L definable map generically quasimorphism
- 7.4.8 D algebraic group
- 7.4.9 L definable subgroup algebraic closed
- 7.4.10 L connected algebraic irreducible
- 7.4.11 L multiplication implies algebraic group
- 7.4.12 L definable homomorphism morphism
- 7.4.13 L algebraic connected component suffices
- 7.4.14 T constructible group algebraic
- 7.4.15 C interpretable group algebraic
- 7.4.16 C algebraic group quotient
- 7.4.17 D differential galois group
- 7.4.18 D wronskian
- 7.4.19 L linear differential equations
- 7.4.20 D picard vessiot extension
- 7.4.21 L picard vessiot existence uniqueness
- 7.4.22 T picard vessiot galois algebraic
- 7.4.23 D strongly normal extension
- 7.4.24 L strongly normal in closure
- 7.4.25 L strongly normal isolated over constants
- 7.4.26 T strongly normal galois algebraic
- 7.5.1 D type definable set
- 7.5.2 L type definable cancellation semigroup
- 7.5.3 T type definable group definable
- 7.5.4 T generically presented group
- 7.5.5 C weil group chunk
- 7.5.6 D group configuration
- 7.5.7 T group configuration
- 7.6.1 X stable group descending chains
- 7.6.2 X stabilizer subgroup
- 7.6.3 X stabilizer nonforking extension
- 7.6.4 X connected quotient
- 7.6.5 X finite kernel surjectivity
- 7.6.6 X stable integral domain field
- 7.6.7 X finite rank definable subrings
- 7.6.8 X finite rank additive homomorphisms
- 7.6.9 X generic types transitive action
- 7.6.10 X stabilizer equal rank
- 7.6.11 X connected action finite set
- 7.6.12 X indecomposable translates
- 7.6.13 X irreducible indecomposable
- 7.6.14 X infinite set generates group
- 7.6.15 X finite indecomposable decomposition
- 7.6.16 X finite rank field categoricity
- 7.6.17 X finite rank automorphism group
- 7.6.18 X elementary equivalence simple groups
- 7.6.19 X affine group solvability
- 7.6.20 X infinitesimal type definable group
- 7.6.21 X variety product details
- 7.6.22 X doubled origin diagonal
- 7.6.23 X algebraic group homomorphism details
- 7.6.24 T connected rank two solvable
- 7.6.25 D bad group
- 7.6.26 T simple rank three groups

### 8

- 8.1.1 D pregeometry
- 8.1.2 D pregeometry basis
- 8.1.3 L pregeometry basis cardinality
- 8.1.4 L localization pregeometry
- 8.1.5 D geometry
- 8.1.6 L associated geometry
- 8.1.7 D modular pregeometry
- 8.1.8 E pure set geometry
- 8.1.9 E successor pregeometry
- 8.1.10 E projective geometry
- 8.1.11 E affine geometry
- 8.1.12 E acf nonlocally modular
- 8.1.13 L modularity characterization
- 8.2.1 D family plane curves
- 8.2.2 D canonical base
- 8.2.3 L definable set canonical base
- 8.2.4 L canonical base definable closure
- 8.2.5 D canonical base closure
- 8.2.6 L omega stable canonical base
- 8.2.7 T canonical base over nonforking base
- 8.2.8 C canonical base nonforking
- 8.2.9 L strongly minimal imaginaries localization
- 8.2.10 D linear strongly minimal
- 8.2.11 T linear equivalent locally modular
- 8.2.12 D one based theory
- 8.2.13 L one based canonical base characterization
- 8.2.14 T one based equivalent locally modular
- 8.2.15 T categorical one based local modularity
- 8.3.1 T locally modular definable group
- 8.3.2 T locally modular rank one action
- 8.3.3 L one based connected subgroup base
- 8.3.4 C one based countably many subgroups
- 8.3.5 L one based connected group abelian
- 8.3.6 L one based type stabilizer coset
- 8.3.7 C one based tuple stabilizer coset
- 8.3.8 C one based cosets determine types
- 8.3.9 T one based definable sets cosets
- 8.3.10 L noetherian irreducible components
- 8.3.11 D zariski geometry
- 8.3.12 L zariski geometry qe rank
- 8.3.13 T zariski nonlocally modular field
- 8.3.14 D ample zariski geometry
- 8.3.15 C ample zariski interprets field
- 8.3.16 T very ample zariski algebraic curve
- 8.3.17 T differentially closed zariski geometries
- 8.3.18 D abelian variety
- 8.3.19 L abelian variety torsion properties
- 8.3.20 T manin kernel one based
- 8.3.21 T nonconstant abelian variety finite torsion intersection
- 8.4.1 X pregeometry basis cardinality
- 8.4.2 X pregeometry localization
- 8.4.3 X pregeometry relative dimension
- 8.4.4 X associated geometry
- 8.4.5 X successor associated geometry
- 8.4.6 X modularity and independence
- 8.4.7 X strongly minimal set stable embeddedness
- 8.4.8 X modular localizations
- 8.4.9 X algebraically closed fields nonlocally modular
- 8.4.10 X canonical base definable closure
- 8.4.11 X plane curves finite difference
- 8.4.12 X canonical base finite morley sequence
- 8.4.13 X powers of one based structures
- 8.4.14 X one based interpretable minimal sets
- 8.4.15 X noetherian ordinal topology
- 8.4.16 X zariski geometries ample
- 8.4.17 T compact complex manifolds
- 8.4.18 T manin function field mordell
- 8.4.19 T mordell lang function fields

### A

- A.1 T appendix zorn
- A.2 L appendix well order characterization
- A.3 T appendix well ordering
- A.4 D appendix ordinal
- A.5 L appendix ordinal order
- A.6 P appendix order type
- A.7 L appendix ordinal successors
- A.8 T appendix transfinite induction
- A.9 L appendix ordinal arithmetic
- A.10 P appendix cardinal comparison
- A.11 P appendix aleph enumeration
- A.12 P appendix successor regular
- A.13 P appendix inaccessible fixed point
- A.14 L appendix cardinal sum product
- A.15 C appendix cardinal unions
- A.16 L appendix cardinal exponentiation
- A.17 C appendix strongly inaccessible powers
- A.18 P appendix konig cardinals
- A.19 P appendix gch powers
- A.20 D appendix finite branching tree
- A.21 L appendix konig tree
- A.22 D appendix generic filter
- A.23 L appendix countable generic filter

### B

- B.1 D appendix real field
- B.2 L appendix sums of squares sign
- B.3 L appendix real quadratic extension
- B.4 L appendix real odd degree extension
- B.5 D appendix real closed field
- B.6 L appendix real closure existence
- B.7 C appendix real field ordering
- B.8 T appendix algebraic closure by i
- B.9 C appendix real closed characterization
- B.10 L appendix ivt implies real closed
- B.11 L appendix real closed implies ivt
- B.12 T appendix real closed equivalences
- B.13 L appendix order compatible closure
- B.14 T appendix real closure uniqueness
- B.15 D appendix sturm sequence
- B.16 L appendix sturm sequence construction
- B.17 T appendix sturm algorithm
- B.18 C appendix root count invariance
