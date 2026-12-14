# Noga Alon and Joel H. Spencer · The Probabilistic Method

Fourth edition, Wiley, 2016 · ISBN 9781119061953 · [FE #74 and all review comments](https://github.com/derekblair/formalize-everything/issues/74) · 14 December 2026 UTC

**Hold for the next book.** The finite probability core has several overlapping implementations. The risk is proving that their event models and quantitative conclusions agree, then carrying them through sparse limits. The November v4 PASS certifies a research input and explicitly withdraws the slot. This fresh audit uses the December brief for delivery and #74 for scientific scope. It authorizes no proof work.

**CORRECTION — scope.** The [Wiley contents](https://www.wiley.com/en-us/the-probabilistic-method-4th-edition-p-9781119061953) give Methods 1–9, Topics 10–17, appendices A–C and 19 interleaved lenses (17 plus two). Discrepancy is 13, testing is 17. The three-part, sixteen-chapter description in both screen and later novelty note fails this check. All page anchors below use this listing. No full-text copy used.

## Reproducible source audit

GitHub default HEAD snapshots via commits API, then trees and file contents at SHA. Dates are UTC committer dates. B is the historical Atlas comparison. Truncated global A/T/F trees cannot support absence claims. All theorem comparisons are source inspections, without recompilation, transitive axiom checks or a license clearance for vendoring.

|Key|Repository and revision|Date|
|---|---|---|
|C|[cslib-community/cslib-frontier · `eca5538683d84a543b9a495bf75e380c2ad057dd`](https://github.com/cslib-community/cslib-frontier/tree/eca5538683d84a543b9a495bf75e380c2ad057dd)|2026-12-14|
|M|[leanprover-community/mathlib4 · `dee8aebd1fb112149d288e7514efd6949189b4e1`](https://github.com/leanprover-community/mathlib4/tree/dee8aebd1fb112149d288e7514efd6949189b4e1)|2026-12-14|
|J|[troyjlee/tcs-formalizations · `a0ce13ed0fa264f051c1278e039596ce65557fa4`](https://github.com/troyjlee/tcs-formalizations/tree/a0ce13ed0fa264f051c1278e039596ce65557fa4)|2026-10-18|
|T|[TauCetiProject/TauCeti · `8e79718bb615237855c8662226bfb51ab981f149`](https://github.com/TauCetiProject/TauCeti/tree/8e79718bb615237855c8662226bfb51ab981f149)|2026-12-14|
|K|[gdahia/Komlos · `6a70b2b0ebef38d8363e5b2bf14c51159aae7d07`](https://github.com/gdahia/Komlos/tree/6a70b2b0ebef38d8363e5b2bf14c51159aae7d07)|2026-11-18|
|A|[facebookresearch/atlas-lean · `5d2bbea27beea4c52237341f01ad734ae807f723`](https://github.com/facebookresearch/atlas-lean/tree/5d2bbea27beea4c52237341f01ad734ae807f723)|2026-12-14|
|E|[Egly443/lean-probabilistic-method · `841e3042ef057564ae3cbd2322e0f369bbf64d34`](https://github.com/Egly443/lean-probabilistic-method/tree/841e3042ef057564ae3cbd2322e0f369bbf64d34)|2026-10-29|
|F|[prove2me/formalpedia · `eee3e402d49b55c0598ee76165c35d003f093b42`](https://github.com/prove2me/formalpedia/tree/eee3e402d49b55c0598ee76165c35d003f093b42)|2026-12-14|
|D|[YaelDillies/cam-combi · `844be46b115ffc0b8a72bec5e0423cf5397ee67a`](https://github.com/YaelDillies/cam-combi/tree/844be46b115ffc0b8a72bec5e0423cf5397ee67a)|2026-12-01|
|W|[PalomarRegistry/PalomarWeb · `c36a2fce489a5b630d52a270136fa85d7554e7ab`](https://github.com/PalomarRegistry/PalomarWeb/tree/c36a2fce489a5b630d52a270136fa85d7554e7ab)|2026-12-13|
|B|[facebookresearch/atlas-lean · `18d1aa399b6ebaa8cd9c4a48795b43f6734c3785`](https://github.com/facebookresearch/atlas-lean/tree/18d1aa399b6ebaa8cd9c4a48795b43f6734c3785)|2026-11-05|

### Finite probability and random graphs

* **M** `Mathlib/Probability/Distributions/SetBernoulli.lean` 47,79,132,136 defines setBernoulli, proves almost sure containment, finite subset mass and the binomial cardinality law. Sibling `../Combinatorics/BinomialRandomGraph/Defs.lean` 50–71 defines binomialRandom. Its binomialRandom_eq_map sends setBer on off-diagonal unordered pairs through fromEdgeSet. Neither statement estimates a subgraph threshold.
* **E CORRECTION** — six Lean files. Repository pushed 29 October 13:40:44 UTC, LICENSE Apache-2.0. Fresh complete Lean source retrieval at the tree SHA in place of a second clone under fleet rules. Whole-file word scan for sorry, admit, axiom across root ProbabilisticMethod.lean and the five files below gives zero. Paths relative to `ProbabilisticMethod/`.
* `BernoulliWeights.lean` 89,210,267,280,290 normalizes the powerset weights, factors disjoint-coordinate events, finds a value at most its mean, sums indicator expectations and avoids a family with probability sum below one. `MeasureBridge.lean` 42,81,102,110 (setBernoulli_real_eq_bernoulliProb, binomialRandom_real_eq_bernoulliProb and the clique pair) gives an actual bridge from M for finite homogeneous trials. It does not convert arbitrary variable probabilities.
* `RandomGraph.lean` 174,216,255. Write b = C(n,k)p^C(k,2) + C(n,l)(1−p)^C(l,2). exists_large_cliqueFree_of_deletion gives a subset of size ≥ n−b avoiding both configurations for positive k,l. exists_cliqueFree_of_lt_one gives full avoidance if b < 1. exists_cliqueFree_of_sq_le_two_pow handles k=l≥3 and n²≤2^k.
* `LocalLemma.lean` 146,286,312,329,349,367. LopsidedWeights uses avoidance of non-neighbours. prod_one_sub_le_weightProb_forall_not supplies the product bound for normalized finite weights under the lopsided and local product hypotheses. The coordinate specialization exists_forall_not_of_symmetric_lll uses at most d other overlapping supports, individual probability ≤q and e q(d+1)≤1.
* `DependentRandomChoice.lean` 178 exists_dependentRandomChoice_of_card_edgeFinset. On n>0 vertices, r≥1, if a+C(n,r)(m/n)^t ≤ n(2|E|/n²)^t then some ≥a vertices have ≥m common neighbours for every r-subset. This supplies the selection step of the p.317 lens.

### Local lemma and discrepancy

A and B use `MathlibExt/Probability/Combinatorics/LovaszLocalLemma.lean` and `MathlibExt/Combinatorics/{MatrixDiscrepancy,VectorDiscrepancy}.lean`. The three B byte counts reproduce 41012, 9103, 4851. A gives 41962, 14726, 5450. B:805 and A:818 lovasz_local_lemma_symmetric_finite use a finite pmf, independence against every intersection of non-neighbours, maximum degree ≤d and ep(d+1)≤1 for positive avoidance. A sibling `LovaszLocalLemmaGeneral.lean`:107 lovasz_local_lemma_general_finite gives the asymmetric product bound on that model.

**CORRECTION — Spencer.** Matrix B:178/A:190 komlosConstant_lt_top_iff_uniform characterizes boundedness. Vector B:59,88/A:63,95 vectorDiscrepancy_le_discrepancy and vectorDiscrepancy_attained compare the relaxation with signings and attain the vector optimum for positive column count. None of these establishes six standard deviations. C `CslibFrontier/Foundations/Combinatorics/Discrepancy/Spencer.lean` 641,927,964 has partial coloring and matrixDiscrepancy_le_mul_sqrt for entries bounded by one in absolute value, also setSystemDiscrepancy_le_mul_sqrt. The latter gives 29√(n log(2m/n+e)), too large even at m=n.

### Palomar

The [data service](https://data.palomar-registry.org/recent.json) versions/PALOMAR-ID.json indexes each give one registered version. Historical revision 852 itself is UNVERIFIED. All three current source heads equal the registered commits. Recomputed SHA-256 on both Challenge.lean and Solution.lean for each matches the corresponding JSON verification fields. The challenge stubs contain sorry by design. Line pairs below are challenge → solution. All dates 2026.

* [PALOMAR-2026-10-20-000004](https://data.palomar-registry.org/entries/PALOMAR-2026-10-20-000004-v1.json) · [jtraverso/lovasz-local-lemma](https://github.com/jtraverso/lovasz-local-lemma/tree/9d020fa8fb20e9426c2d6780a3cfab4a68794d89) `9d020fa8fb20e9426c2d6780a3cfab4a68794d89` Oct 19. 50,59 → 40,49 lll and lll_symmetric use finitely many measurable events on a probability space with dependency graph. P(Aᵢ)≤xᵢ∏ₙᵦᵣ(1−xⱼ), 0≤xᵢ<1 implies avoidance probability ≥∏(1−xᵢ). Symmetric criterion as above. 69,76,85 → 59,66,75 ramsey_lower requires 2e(C(k,2)C(n,k−2)+1)≤2^C(k,2). propertyB requires k-uniformity, ≤d other intersecting edges per edge, e(d+1)≤2^(k−1). propertyB_regular handles k≥9 and vertex degree ≤k.
* [PALOMAR-2026-10-29-000008](https://data.palomar-registry.org/entries/PALOMAR-2026-10-29-000008-v1.json) · [jtraverso/moser-tardos](https://github.com/jtraverso/moser-tardos/tree/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4) `5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4` Oct 28. 127,136,146,156 → 179,189,200,211 expected_count_le, expected_totalCount_le, pProb_running_le, exists_avoiding. Finite product table, dependencies by overlapping variables and asymmetric criterion. For each horizon t the expected count per event is ≤xⱼ/(1−xⱼ), totals sum these bounds, survival for t>0 costs at most that sum divided by t. Separate avoiding assignment. Infinite-run expectations would require a limit argument.
* [PALOMAR-2026-10-28-000018](https://data.palomar-registry.org/entries/PALOMAR-2026-10-28-000018-v1.json) · [jtraverso/pippenger-spencer](https://github.com/jtraverso/pippenger-spencer/tree/4cca4e3c641619b1622ea60f58c57dc0c28ffdbb) `4cca4e3c641619b1622ea60f58c57dc0c28ffdbb` Oct 28. 55,67 → 49,61 pippenger_spencer gives ≤(1+ε)D colors for fixed r≥2, large D, degrees in [(1−μ)D,D], codegrees ≤μD for suitable μ>0. chromatic_index_polynomial uses codegree ≤D^(1−δ), edge count ≤exp(D^γ), degree ≤D for D+D^(1−γ) colors. A nibble connection alone cannot certify the packing statement.
