# Noga Alon and Joel H. Spencer · The Probabilistic Method

Fourth edition, Wiley, 2016 · ISBN 9781119061953 · [FE #74 and all review comments](https://github.com/derekblair/formalize-everything/issues/74) · 14 December 2026 UTC

**Hold for the next book.** The finite probability core has several overlapping implementations. The risk is proving that their event models and quantitative conclusions agree, then carrying them through sparse limits. The November v4 PASS certifies a research input and explicitly withdraws the slot. This fresh audit uses the December brief for delivery and #74 for scientific scope. It authorizes no proof work.

**CORRECTION — scope.** The [Wiley contents](https://www.wiley.com/en-us/the-probabilistic-method-4th-edition-p-9781119061953) give Methods 1–9, Topics 10–17, appendices A–C and 19 interleaved lenses (17 plus two). Discrepancy is 13, testing is 17. The three-part, sixteen-chapter description in both screen and later novelty note fails this check. All page anchors below use this listing. No full-text copy used.

## Reproducible source audit

GitHub default HEAD snapshots via commits API, then trees and file contents at SHA. Dates are UTC committer dates. B is the historical Atlas comparison. W identifies the Palomar frontend only. The entry records below independently pin the data. Truncated global A/T/F trees cannot support absence claims. All theorem comparisons are source inspections, without recompilation, transitive axiom checks or a license clearance for vendoring.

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
* **E CORRECTION** — six Lean files. Repository pushed 29 October 13:40:44 UTC, LICENSE Apache-2.0. Fresh complete Lean source retrieval at the tree SHA in place of a second clone under fleet rules. All six Git blob IDs matched. Whole-file word scan for sorry, admit, axiom across root ProbabilisticMethod.lean and the five files below gives zero. Paths relative to `ProbabilisticMethod/`.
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

### Formalpedia count and content

**CORRECTION — 15 and 294 are not reproducible as coverage.** At F, recursively enumerate only one level at a time from envs, then stream every index-*.jsonl under 0df444a, c5ea003 and 777aaa6. All 1,102 Git blob SHA-1s matched. The 1,676,782 lines reconcile to MANIFEST.json (1,322,927+309,967, 17,273+6,070, 19,683+862). Case-insensitive literal Spencer anywhere on the JSON line yields **933** (431 Proved, 349 Definition, 149 Open, 4 Disproved). Examples of noise include Kodaira–Spencer and Salem–Spencer. MatrixSpencer and FreeSpencer prefixes alone account for 48 and 41 lines. The screen supplied neither a snapshot nor query syntax.

Within these hits, source field matching `\balon\b.{0,50}spencer` case-insensitively returns **four**. I checked all four ACCEPTED solution bodies against the index exported_sha256 after stripping the six-line provenance header (see F README.md, export layout). Paths under `envs/<env>/Solutions/`, declaration solution. This measures explicit citations with this spelling, excluding unattributed overlap.

|Env|Path|Statement|
|---|---|---|
|0df444a|hex_05/hex_05/Sol_Combinatorics_finite_symmetric_local_lemma.lean:10|Uniform finite nonempty sample space, avoidance independence outside dep, ≤d dependencies, **4p(d+1)<1** gives an avoiding point. Even self must be handled in dep.|
|0df444a|hex_61/hex_2b/Sol_NonmonotoneSubmod_QueryLB_chernoff_theorem_1_2.lean:30|Independent centered variables in [−1,1], sum exceeds positive λ with probability ≤exp(−λ²/(2t)) for t terms. Secondary citation via Feige et al.|
|c5ea003|hex_a5/hex_29/Sol_BookSixth_sum_biUnion_le.lean:12|Nonnegative weight of a finite union ≤ sum of weights.|
|c5ea003|hex_88/hex_3b/Sol_BookSixth_sum_func_prod_eq_prod_sum.lean:14|Sum over Boolean assignments of a coordinate product equals product of two-term sums.|

The F local-lemma proof uses the statement stub at `envs/0df444a/Theorems/hex_7c/hex_e7/Thm_Combinatorics_finite_symmetric_local_lemma_criterion.lean:35` (sorry). Its separately accepted counterpart `envs/0df444a/Solutions/hex_7c/hex_e7/Sol_Combinatorics_finite_symmetric_local_lemma_criterion.lean:7` in turn imports the avoidance-positive statement. Rebuild the proof dependency chain before any reuse. The F credits here are the Boolean factorization and centered tail only.

### Isabelle, other leads and limits of the novelty search

[AFP Lovasz_Local](https://isa-afp.org/entries/Lovasz_Local.html), [current archive](https://isa-afp.org/release/afp-Lovasz_Local-current.tar.gz) SHA-256 `07651b3532dc2d872eafc851ddf888a1dd2ab09e8e538d5faeb6c6ff9fd29e4d`. These four files match [mirror-afp-devel](https://github.com/isabelle-prover/mirror-afp-devel/tree/b839bf451c63c6d7645c9f2d514b2ad88934a2fd/thys/Lovasz_Local) HEAD `b839bf451c63c6d7645c9f2d514b2ad88934a2fd` Dec 10 under thys/Lovasz_Local.

* Basic_Method.thy 109,168,293,324 gives positive-probability extraction, complete independence and union avoidance/existence. Cond_Prob_Extensions.thy:215 Bayes_theorem and Indep_Events.thy mutual_indep_setD supply conditional and intersection machinery.
* Lovasz_Local_Lemma.thy:368 lovasz_local_general requires nonempty finite index set, measurable events, dependency digraph, local product inequalities and returns both the product bound and strict positivity. Lines 435,674 lovasz_local_symmetric_dep_graph and lovasz_local_symmetric include out-degree and large independent-complement formulations with ep(d+1)≤1. **CORRECTION** — the application at the same mirror SHA is in thys/Hypergraph_Colourings/LLL_Applications.thy:394,417,448. In the uniform regular locale the intersection bound k(k−1) yields erdos_propertyB_LLL9 for k≥9. No Lean reuse credit.
* Both GitHub API repository lookups [YaelDillies/ChernoffBirth](https://github.com/YaelDillies/ChernoffBirth) and [leanprover-community/LeanCamCombi](https://github.com/leanprover-community/LeanCamCombi) gave HTTP 404. This establishes no public head here. D `CamCombi/ExtrProbCombi/BollobasContainment.lean` 31,37 zero_statement and one_statement propose the small-o regimes about n^(−1/maxEdgeSubdensity) but both end in sorry. GiantComponent.lean there has only an import and heading.
* GitHub repository search “probabilistic method” language Lean also returned [shmcg/probabilistic-combinatorics](https://github.com/shmcg/probabilistic-combinatorics/tree/0ec37faedb8f46f3bc1d3b6598fbee64eef58cd4) Nov 20 `0ec37faedb8f46f3bc1d3b6598fbee64eef58cd4`. ProbabilisticCombinatorics/Examples/Ramsey/Asymptotics.lean:149 logarithmic_success_probability_tendsto_one proves simultaneous clique and independent-set exclusion at ceiling 2 log₂ n with probability tending to one for fair edges. Web search combining the title and authors with Lean, Isabelle, Coq, Agda and GitHub did not identify a verified complete edition. This is a bounded search. The November claim of globally untouched content is unsafe.

### Additional statement comparisons

Paths below start at TauCeti/Combinatorics/ for T and CslibFrontier/ for C.

* T Ramsey/LocalLemma.lean:49 lt_ramseyNumber_of_exp_mul_le gives the same numerical condition as Palomar ramsey_lower directly in Ramsey-number notation. Discrepancy/BeckFiala.lean:205 setSystemDisc_le_two_mul_sub_one gives 2t−1 for t≥1 and frequency ≤t. K Komlos/Main.lean:54 discrepancy_le_of_forall_sum_sq_le_one gives 36 for columns of squared norm ≤1. Komlos/BeckFiala.lean:63 discrepancy_incidenceMatrix_le gives 36√t on finite vertices. The latter beats 2t−1 only for sufficiently large t.
* T DenseGraphLimits/GraphonSpace/Compact.lean:59,65 GraphonSpaceI.instCompactSpace and GraphonSpace.instCompactSpace cover the interval and standard Borel probability with null singletons. DenseGraphLimits/StepGraphon/Regularity.lean:161 weak_regularity_frieze_kannan gives ≤4^⌈1/ε²⌉ blocks with cut norm error ≤ε. Regularity/Graph/StrongRegularity.lean:160,222 exists_strong_regular respects an initial equipartition up to almost refinement and StrongRegular.inducedGraphCount3_estimate handles three vertices. The latter cannot by itself handle arbitrary forbidden induced graphs.
* C Foundations/Combinatorics/Bregman.lean:283 permanent_le_prod_factorial_rpow bounds a square 0–1 permanent by ∏(rᵢ!)^(1/rᵢ) with row sums rᵢ. C Probability/MoserTardos.lean:632,646 lintegral_sum_resamplings_le and ae_exists_run_eq_none go beyond the finite-table comparison above. Check measurable events, variable support, overlap neighbourhood and selector hypotheses separately.
* **CORRECTION — concentration.** C Probability/TalagrandConvexDistance.lean:494,570 gives a finite PMF exponential moment and separation bound (pin below). A MathlibExt/Probability/TalagrandConcentration.lean:190 talagrand_concentration_median concerns convex 1-Lipschitz functions of bounded independent reals. A MathlibExt/Probability/KimVuConcentration.lean:782 kim_vu_concentration handles positive weighted squarefree monomials of degree ≤k on independent bits of varying biases. For λ>1 its threshold is 8^k√(k!)√(max(E₀,S)S)λ^k with S the supremum of positive-order average effects, tail ≤Cₖ exp(−λ+(k−1) log n). Do not extend to signed coefficients.
* J Sunflower/Janson.lean (767 lines, 40,650 UTF-8 bytes) at lines 188,559,739 pBiased_mul_le_pBiased_and, janson and janson_ext give positive association and upper bounds exp(−μ+D), exp(−μ²/(4D)) for avoiding all containment events under a **single** p. D counts earlier overlapping pairs once, μ sums event probabilities. The second requires D>0 and μ≤2D. C Foundations/Combinatorics/Janson.lean:203 card_filter_forall_not_subset_le counts uniform subsets under a per-step overlap budget ≤1/2. Neither supplies arbitrary coordinate biases by substitution.
* C Logics/FirstOrder/ZeroOneLaw/BinomialRandomGraph.lean:128,159 binomialRandom_zero_one_law and tendsto_binomialRandom_real_one_iff_radoGraph treat fixed 0<p<1. C Foundations/Probability/Combinatorics/BinomialRandomGraph/ConnectivityThreshold.lean:637 tendsto_binomialRandom_real_connected_nhds gives exp(−exp(−c)) when np−log n→c. This is a different scale from the giant component window.
* C Computability/DecisionTree/Switching.lean:484 card_switching_le bounds bad ℓ-extensions of a partial assignment by the count at ℓ−s times (4k)^s for width k DNF with distinct variables per term and depth threshold s. Computability/Circuit/Boolean/Smolensky.lean:323,345 parity_notMem_AC0Mod excludes parity for odd prime modulus. MachineLearning/PACLearning/EpsilonNet.lean:248,348,365 measure_pi_not_isEpsNet_le_of_vcSampleSize_le gives failure ≤δ on countable domains with measurable singletons, VC dimension ≤d, 0<ε,δ≤1 and m≥vcSampleSize d ε δ. No direct dual-shatter discrepancy bound follows from this statement.

### December change to the discrepancy decision

[Optimization problem 10c](https://github.com/teorth/optimizationproblems/blob/13dfdb3d5e41a6bed93a5b9e4d79acd103a08c03/constants/10c.md), Dec 14 HEAD `13dfdb3d5e41a6bed93a5b9e4d79acd103a08c03`, leads to two very different artifacts.

* [Du](https://github.com/math-optimization-problems/c10c-spencer-discrepancy-constant/tree/af8d1c489abcba19db9866d7e9a878679e2b49cd/upper-bound-lean), Dec 11 HEAD `af8d1c489abcba19db9866d7e9a878679e2b49cd`, upper-bound-lean/Solution.lean c10c_spencer_upper_bound explicitly quantifies over all square real matrices with entries of absolute value ≤1 and produces a signing bounded by (1157/400)√n per row. **CORRECTION** — the square six-sigma conclusion is already implied at statement level. Root LICENSE is CC BY-NC-SA 4.0. Exclude from the reuse count.
* [Eriksson](https://github.com/lluiseriksson/spencer-c10c-coupled-pde/tree/2ca392be7447cbe9582c32e127a458e37cb6aa1c), Dec 10 HEAD `2ca392be7447cbe9582c32e127a458e37cb6aa1c`, README Theorem 1 reports 1423/500. lean/C10cCoupledSpencer.lean:1301,1336,1809 contains scalar_capped_trace_signed, minimizer_boundary_contradiction and thm2_bridge_n_le_400. I did not locate the fully quantified signing theorem in that file. No credit from the README alone.

## Statement inventory and recount

Wiley supplies section identities and starts. The statements below are my proposed proof obligations **inferred from those topics**, with exact external comparison statements as specified above and below. A contents page cannot establish that a particular proof step, constant or even choice of example occurs in the text. In particular the numbered slots for illustrations, games and lenses are estimates. Use the author excerpt for §13.2 and check the remaining text against a licensed copy before freezing anything.

**311 proposed nodes, 57/311 (18.3%) with a direct Lean statement witness in this audit**, of which 16/311 (5.1%) in M. This is a conservative count of scoped matches. It measures neither progress in FE nor importable licensed coverage. No FE implementations were attempted. A label credits exactly the restricted version stated here, even if the general book version still needs work. Each unlabelled item is uncredited, including plausible corollaries, Du's restricted source and items outside the detailed search. No global absence inferred.

Recount by splitting the last column at each middle dot. The stable research ID is row key plus one-based position. L denotes the following lens. Each bold letter credits that source only, P denotes Palomar solutions. The inventory uses the restrictions and hypotheses in the keyed source descriptions. Totals M16 C14 E10 P7 T4 J3 F2 A1, uncredited 254. Pages were checked against the publisher contents. 99 substantive numbered sections in 1–17, two in A, plus 19 lenses = 120 rows. Chapters including their lenses contribute 304, appendix material seven. Collapsing each numbered section to two items and each lens to one gives 221. Allowing four per section and two per lens gives 442. This wide sensitivity is why the screen's 270–290 should not be used as an acceptance count.

For comparison, the **reported** v4 census in #74 (artifact SHA-256 `5371c3dd1844ccdb8d6f65a4e9b391571af802778ebec673b43005a4a979fc6f`) reconciles as 203+163=366, then +4=370 core or +27=393 full. The comment reports 56+35+5=96 exercises. I could verify the arithmetic, not the underlying desk ledger. No exercise, biographical B section, hints in C, reference or index is counted here. Keep the independent planning estimate separate from that earlier itemization. Neither the failed 159/365 headline nor a percentage using different denominators is defensible.

|Key|Start|Proposed statements in dependency order within each row|
|---|---:|---|
|1.1|3|**E** normalize biased powerset weights · **E** extract outcome at most the mean · **E** avoid events with sum below one|
|1.2|5|**E** simultaneous clique and anticlique exclusion if b<1 · **E** diagonal bound n²≤2^k · count witnesses in a random tournament|
|1.3|9|bound expected monochromatic edges · deduce two-colorability below first-moment cutoff|
|1.4|11|average a dilate over residues · extract a large sum-free subset|
|1.5|12|encode disjoint pairs by permutations · prove separation events disjoint · bound reciprocal binomial sum by one|
|1.6|13|sample an independent set · bound missed lists · extract a proper list assignment|
|1L|18|**M** bound intersecting k-families by C(n−1,k−1) for n≥2k>0|
|2.1|19|**E** sum expectations of filtered counts on biased cube · **F** factor Boolean assignment sums · convert average to maximum|
|2.2|20|random cut separates each edge with probability half · find cut of size ≥m/2 · handle balanced partition|
|2.3|22|count local minima under random order · use expected count to select independent vertices|
|2.4|23|cancel mixed sign terms · bound expected squared norm · extract signing with norm ≤√n for n unit vectors|
|2.5|25|estimate absolute random row sum · optimize remaining signs · obtain order n^(3/2) imbalance|
|2.6|26|replace random bits by conditional choices · show objective never drops|
|2L|29|**C** bound permanent by row factorial product|
|3.1|31|**E** retain ≥n−b vertices after deletion · optimize p and starting order · derive asymmetric Ramsey consequence|
|3.2|33|average sampled vertices minus edges · delete one endpoint per edge · optimize independence bound|
|3.3|34|count small-area triples · remove one point per bad triple · convert to separation bound|
|3.4|35|estimate conflicting blocks · extract packing from excess of blocks over collisions|
|3.5|36|analyze first monochromatic edge · bound recoloring failures · sharpen property B criterion|
|3.6|38|assign continuous priorities · exclude ties almost surely · integrate over critical times|
|3L|43|remove short cycles while preserving large chromatic number|
|4.1|45|**M** expand finite variance into covariances · **M** Chebyshev for square-integrable variable · deduce positivity from small relative variance|
|4.2|46|sum prime divisibility indicators · bound truncated variance · deduce normal order for distinct prime factors|
|4.3|49|bound probability of positivity by squared mean over second moment from below · restrict covariance sum to dependencies|
|4.4|51|**M** realize G(V,p) as edge-set pushforward · **E** compute fixed clique probability · bound overlapping copy pairs|
|4.5|55|estimate expected clique count · control overlap ratio · localize clique number|
|4.6|57|count equal subset sums · estimate collisions by overlap · extract distinct sums|
|4.7|58|track surviving degrees after small random matching · bound codegrees · iterate to near-cover|
|4L|65|count directed Hamilton paths in random tournaments by moments|
|5.1|69|**P** general product avoidance bound · **P** symmetric ep(d+1)≤1 · **E** lopsided finite weighted version|
|5.2|72|**P** property B under bounded edge intersections · **P** vertex degree ≤k for k≥9 · transfer coloring to translates on reals|
|5.3|73|**T** local-lemma Ramsey criterion · extract asymptotic improvement|
|5.4|75|bound geometric obstruction probabilities · count neighbourhood overlaps · select simultaneous avoidance|
|5.5|76|decompose edges into paths · control long cycles · obtain linear forest cover bound|
|5.6|80|count bad equal-color pairs in a permutation · establish lopsided dependence · extract Latin transversal|
|5.7|81|**P** bound finite-horizon expected count per event · **P** sum counts · **P** bound survival at t · **C** almost sure termination under selector assumptions|
|5L|88|force a short directed cycle by random partition|
|6.1|90|**M** lift four pointwise factors to finite lattice sums · derive set-family specialization|
|6.2|93|**M** nonnegative increasing functions correlate under log-supermodular weights · **J** positive association of increasing biased-cube events|
|6.3|94|reverse sign for opposite monotonicities · compare conditional increasing probabilities · deduce product lower bound|
|6.4|97|encode order constraints · compare extension counts by correlation · translate to pair order probabilities|
|6L|100|**M** Turán edge upper bound|
|7.1|103|define exposure filtration · **M** prove conditional expectation process is martingale · bound increments|
|7.2|105|**M** one-sided conditional subgaussian sum estimate · specialize bounded differences · derive two tails|
|7.3|107|control effect of vertex exposure · concentrate chromatic number · refine typical range|
|7.4|109|derive coordinate Lipschitz bound · transfer to permutations · bound transposition increments|
|7.5|113|bound exposure for graph parameters · control certificate sizes · compare two concentration scales · optimize deviation level|
|7.6|116|define convex distance via disagreement hull · **C** prove finite product moment at θ=0 · **C** derive two-set separation|
|7.7|119|lower-bound convex distance from certificate · derive median tails · compare mean and median|
|7.8|121|define expected partial derivative maxima · **A** positive weighted Kim–Vu tail · specialize to copy counts|
|7L|124|**M** uniform convergence of Bernstein approximants on unit interval|
|8.1|127|define ordered overlap sum · **J** homogeneous exponential avoidance · **J** homogeneous extended bound|
|8.2|129|control conditional deficits with unequal biases · prove multiplicative lower estimate · thin events for extended regime|
|8.3|132|prove factorial moment sieve · truncate alternating sums · deduce Poisson point probabilities|
|8.4|135|tilt lower tail · optimize exponent · isolate zero-overlap case|
|8.5|137|compute rooted extension mean · bound dependent extensions · make estimate simultaneous over roots|
|8.6|139|enumerate additive representations · bound shared summands · establish coverage threshold|
|8.7|142|compare dependency corrections · bound avoidance under weaker overlap assumptions|
|8L|144|obtain local coloring bound by controlling bad neighbourhoods|
|9.1|148|prove residue orientation for primes 3 mod 4 · estimate character sums · bound tournament bias|
|9.2|151|split off constant eigenvector · bound mixing error · infer expansion|
|9.3|157|convert spectral control to cut counts · derive small pattern counts · recover spectral control from four-cycles|
|9.4|165|**M** bounded regular equipartition · count embeddings across regular pairs · derive general removal consequence|
|9.5|170|**T** weak step approximation · **T** compact graphon quotient on atomless standard spaces · identify limits by densities|
|9L|174|bound random walk mixing by spectral gap|
|10.1|180|identify densest subgraph obstruction · vanishing below threshold · existence above by overlaps|
|10.2|183|locate first-moment root · establish lower window · prove narrow concentration|
|10.3|184|infer lower bound via independence · cover vertices by independent sets · match leading constant|
|10.4|186|**C** fixed-p first-order zero–one law · **C** Rado characterization · sparse irrational power law · rational obstruction|
|10L|195|estimate subgraph counts by controlled exposures|
|11.1|197|define ranked component sizes · separate phase regimes|
|11.2|199|couple edge order to binomial graph · encode queue exploration · identify unseen neighbours law|
|11.3|201|construct branching tree · derive extinction fixed point · characterize survival|
|11.4|202|compute Poisson total progeny · estimate tail · expand survival near one|
|11.5|204|relate explored vertices to component size · bound depletion|
|11.6|205|dominate exploration by branching · quantify collision error · derive reverse comparison|
|11.7|207|normalize drift and fluctuations · identify n^(−1/3) mean-degree window|
|11.8|208|bound subcritical tail · control maximum over roots · obtain matching lower scale|
|11.9|209|prove linear giant · prove uniqueness · bound second component|
|11.10|212|upper tightness at n^(2/3) · lower tightness away from zero · joint ranked-size limit|
|11.11|214|compare susceptibility to mean progeny · estimate critical exponents · isolate finite-size scaling assumptions|
|11L|220|obtain a linear path above criticality|
|12.1|223|define gates and depth · normalize negations · relate formula leaves to size|
|12.2|225|**C** count bad DNF extensions · convert counts to restriction probabilities · iterate depth reduction|
|12.3|229|approximate gates by low-degree polynomials · control agreement with parity · **C** exclude parity from AC0Mod odd prime|
|12.4|232|construct monotone approximators · estimate positive and negative sample errors · deduce clique lower bound|
|12.5|235|estimate shrinkage under restrictions · derive formula size lower bound|
|12L|237|**M** bound antichain size by middle layer|
|13.1|239|define signing optimum · translate sets to incidence matrices · obtain random coloring bound|
|13.2|241|**C** partial signing on >30 percent under entropy budget · **C** rectangular 29√(n log(2m/n+e)) bound · square six-sigma conclusion · round arbitrary fractional starting vector with absolute K|
|13.3|245|compare fractional and hereditary discrepancy · round dyadic coordinates · pass to real weights|
|13.4|248|determinant obstruction · volume estimate · construct large-discrepancy families|
|13.5|250|**T** frequency t≥1 implies ≤2t−1 · round floating variables|
|13L|253|bound two-sided switching gain for lights|
|14.1|256|estimate spherical cap probability · select directions · control largest angle|
|14.2|257|count empty triples · bound expected number via conditioning|
|14.3|259|encode sign realizations · count low-dimensional patterns · force high dimension|
|14.4|261|**M** bound shatterer size by VC binomial sum · analyze double sampling · **C** countable-domain VC sample failure ≤δ|
|14.5|266|pack ranges by separation · build low-crossing matching · derive dual-shatter discrepancy estimate|
|14L|270|select a dense geometric packing|
|15.1|273|**M** Hamming triangle inequality · count decoding balls · derive packing bound|
|15.2|276|weight candidate states · prove conservation across answers · derive liar capacity obstruction|
|15.3|278|define tenure potential · bound adversarial change · select strategy|
|15.4|279|track signed vector norm · compare online and offline choices|
|15.5|281|encode responses as words · require distance under lies · extract nonadaptive scheme|
|15.6|282|restrict allowed lies · estimate asymmetric balls · derive strategy bound|
|15.7|284|prove entropy chain rule · prove conditioning reduces entropy · bound projection entropy|
|15L|291|derive extremal edge bound using entropy|
|16.1|293|**C** split scaled uncut potential at a vertex · preserve conditional average · **C** extract deterministic half-weight cut · bound running time|
|16.2|297|sample polynomial coefficients · **C** prove finite-field d-point uniformity · bound seed length · enumerate small support|
|16L|303|deduce incidence and sum-product bounds from crossing inequality|
|17.1|307|define edit distance · model induced samples · amplify rejection|
|17.2|308|bound sample complexity for colorability · lift approximate partition · prove soundness|
|17.3|312|**M** count triangles far from triangle-free · sample witness · get one-sided test|
|17.4|314|reduce to forbidden induced patterns · prove uniform induced removal · characterize oblivious one-sided testing|
|17L|317|**E** select common-neighbour-rich subset · embed forbidden bipartite graph|
|A.1|321|**M** independent subgaussian sum bound · **F** centered unit bounded tail · optimize binomial Chernoff exponent|
|A.2|330|lower-bound binomial tail by local mass · match exponent under moderate deviations|
|AL|336|prove logarithmic independence improvement for triangle-free graphs|
|BL|346|derive preferential growth recurrence|

## Readiness and hardest residual by chapter

The middle column is total / M / all witnessed (including M). High means a plausible short path to a first result. Low signals missing representation or asymptotic machinery, even when isolated theorems exist. M paths start at Mathlib/. SG = Combinatorics/SimpleGraph, SF = Combinatorics/SetFamily, PM = Probability/Moments. All named files use the .lean extension.

|Chapter|Counts|Mathlib entry point and external leverage|Hardest residual in this scope|
|---|---|---|---|
|1|17 / 1 / 6|High. M setBernoulli and SF/KruskalKatona:352 erdos_ko_rado for uniform intersecting families on Fin n. E handles b.|List coloring with simultaneous constraints.|
|2|17 / 0 / 3|High. M setBernoulli_apply with E expectation_card_filter and F Boolean products.|Optimize both signs in the lights example.|
|3|18 / 0 / 1|Medium. M binomialRandom_eq_map and E deletion return an induced witness set. Reindex before comparing Ramsey numbers.|Continuous priority analysis of greedy recoloring.|
|4|21 / 3 / 4|Medium. PM/Variance:320,437 variance_sum sums covariances, meas_ge_le_variance_div_sq gives Chebyshev. E fixes clique marginals.|Iterated nibble with conditional near-regularity.|
|5|22 / 0 / 10|High for the lemma. M setBernoulli_eq_map, P for measurable events, E for finite avoidance, C for termination.|Linear arboricity decomposition, including cycle control.|
|6|11 / 3 / 4|High. SF/FourFunctions:308,375 four_functions_theorem and fkg for nonnegative functions on distributive lattices. SG/Extremal/Turan:435 CliqueFree.card_edgeFinset_le.|Transport correlations to linear extensions.|
|7|26 / 3 / 6|Medium. Probability/Martingale/Basic:153 martingale_condExp for sigma-finite filtration. PM/SubGaussian:925 measure_sum_ge_le_of_hasCondSubgaussianMGF uses adapted increments. Analysis/SpecialFunctions/Bernstein:186 bernsteinApproximation_uniform.|Unify product distance and certificate tails without losing constants.|
|8|21 / 0 / 2|Medium. M finite subset mass, J homogeneous results. Track ordered versus unordered overlaps.|Nonuniform extension counts with shared roots.|
|9|16 / 1 / 3|Medium. SG/Regularity/Lemma:78 szemeredi_regularity returns bounded uniform equipartition for ε>0 and l≤n. T treats graphon limits.|Equivalence of density and spectral tests, then uniqueness in cut metric.|
|10|14 / 0 / 2|Low beyond fixed p. M graph measure is already used by C for sentences.|Sparse closure and back-and-forth.|
|11|31 / 0 / 0|Low. M graph measure and martingale_condExp start the exploration. C connectivity uses a different centering.|Joint critical-window scaling.|
|12|15 / 1 / 3|Medium. SF/LYM:238 IsAntichain.sperner gives middle layer. C supplies two circuit bounds.|Monotone clique approximation under both input distributions.|
|13|16 / 0 / 3|Medium. M subgaussian tail for random signs. C partial signing, T floating-variable endpoint.|Fractional starting vector and quantitative iteration.|
|14|15 / 1 / 2|Medium. SF/Shatter:117,200 card_le_card_shatterer and card_shatterer_le_sum_vcDim. SF/DualVC:162 vcDim_dualFamily_le gives ≤2^(d+1)−1.|Low-crossing matching from dual growth.|
|15|21 / 1 / 1|Low. InformationTheory/Hamming:62 hammingDist_triangle starts the ball argument.|Adaptive liar-game strategy with integer rounding.|
|16|9 / 0 / 3|High. LinearAlgebra/Lagrange:321 eval_interpolate_at_node on distinct nodes. C supplies the hash and cut examples below.|Bound deterministic evaluation cost under a fixed computation model.|
|17|14 / 1 / 2|Medium for triangles. SG/Triangle/Removal:143,167 FarFromTriangleFree.le_card_cliqueFinset and triangle_removal relate εn² edits to a cubic triangle count.|Uniform induced removal for an unbounded forbidden family.|
|A|6 / 1 / 2|High for upper tails. PM/SubGaussian:780 measure_sum_ge_le_of_iIndepFun yields exp(−ε²/(2Σcᵢ)) under independent MGF bounds.|Matching lower tails with prefactors.|
|B lens|1 / 0 / 0|Low. M conditional expectation process is only a starting point.|Identify and control the time-dependent growth law.|
|Total|311 / 16 / 57|Source matches only.|254 uncredited.|

For §16.1 the specific C witness is Algorithms/Lean/MaxCut/Derandomized.lean:200,321 scaledUncut_assignVertex_add (two branches sum to twice the old potential for a fresh vertex) and nonLoopWeight_le_two_mul_cutWeight_derandomizedCutSide (half the non-loop weight). For §16.2 it is Probability/KWiseIndependent/Polynomial.lean:56 isKWiseIndependentHash_polynomialHash on a finite field with uniform coefficients. Neither proves the general efficiency claim. The cut application in §2.2 remains uncredited there to avoid counting the same guarantee twice.

## Five proposed pins, hardest first

These are the strongest relevant formulations in the cited sources selected for this scope. Only §13.2 has been compared directly to author-hosted chapter text. The snippets quote those sources, with mathematical typography normalized. The stronger external endpoints are comparison targets until the book's actual quantifiers are checked. No claim of a world-best result or a frozen manifest.

### 1 · AS11-WINDOW · row 11.10 item 3, pp.212–213

[Nachmias and Peres, The critical random graph, with martingales, Theorem 3, p.2](https://arxiv.org/pdf/math/0512201#page=2), reporting Łuczak, Pittel and Wierman (1994), says the vector “converges in distribution to a random vector with positive components.”

Fix real λ and positive integer m. Set pₙ=1/n+λn^(−4/3) eventually, with harmless clipping to [0,1] on the initial segment. For G(Fin n,pₙ), sort connected components by decreasing size and pad by zero. The joint law of the first m sizes divided by n^(2/3) converges weakly to a law supported almost surely on strictly positive coordinates. Do not replace positivity almost surely by a topological support claim. First target two-sided tightness for the largest component. Full convergence requires uniqueness of subsequential laws. Separate the exploration walk, depletion drift, excursion ordering and small-component truncation. Check λ=0, ties and graphs with fewer than m components. C's connectivity theorem cannot substitute since npₙ−log n diverges to minus infinity.

### 2 · AS10-SPARSE · row 10.4 item 3, pp.186–192

[Izvestiya: Mathematics 81 (2017), Theorem 1, citing the Shelah–Spencer law](https://www.mathnet.ru/links/9e408377870e516d355789af3ae55f26/im8557_eng.pdf#page=1) states “Let α be an irrational positive number. Then the random graph G(n,n⁻ᵅ) obeys the zero-one law.”

For every fixed positive irrational α and each first-order sentence φ of the single symmetric irreflexive adjacency relation, there exists b in {0,1} such that the probability of φ tends to b along pₙ=n^(−α), n≥1. No uniformity over sentences or exponents. Use C's Satisfies interface. For bounded quantifier rank first enumerate bounded rooted extensions and separate positive from negative values of new vertices minus α times new edges. Prove scarcity for rigid extensions, abundance for safe ones, bounded closures and the finite-round game comparison. Check α>2 via vanishing expected edge count. At α=1 a triangle witness has nontrivial limiting probability, so the irrationality guard cannot simply be erased. Fixed-p extension axioms fail for sufficiently large common-neighbour demands here.

### 3 · AS17-TEST · row 17.4 item 3, pp.314–315

[Alon and Shapira, A Characterization of the (natural) Graph Properties Testable with One-Sided Error, Definitions 2.1–2.2 and Theorem 2](https://www.math.tau.ac.il/~nogaa/PDFS/heredit2.pdf) states “A graph property P has an oblivious one-sided error tester if and only if P is semi-hereditary.”

For isomorphism-invariant properties of finite simple graphs use edge edits on a fixed vertex set, scaled by n². For each ε>0 sample a uniform induced Q(ε)-subset, returning the whole graph if smaller. Decide from ε and the sample alone. Accept members surely and reject ε-far inputs with probability at least 2/3. Equivalently, there exists an induced-hereditary H containing P such that for each ε, all sufficiently large ε-far graphs have an induced subgraph outside H. The size threshold can depend on ε. For necessity analyze the hereditary closure and the positive probability of every fixed sample. For sufficiency isolate the induced-removal theorem and handle small inputs separately. Validate on triangle-freeness before general families. T's three-vertex count and M's non-induced removal cannot certify uniformity over H.

### 4 · AS07-DIST · row 7.6 items 1–3, pp.116–118

[Cook, Talagrand's convex distance inequality, Theorem 1, equation (1)](https://sites.math.duke.edu/~nickcook/talagrand.pdf#page=2) gives “∫Ω e^{d_C(x,A)²/4} dP(x) ≤ 1/P(A)” for independent coordinates. For the first interface take finite probability factors and P(A)>0. Any extension beyond finite factors must specify measurability of the distance and sections.

Define d by the least Euclidean norm in the convex hull of coordinate disagreement vectors against A. Prove equality with the supremum over nonnegative weights of norm ≤1 of the minimum weighted distance. One direction uses Cauchy–Schwarz, the other the supporting hyperplane at the nearest hull point, treating zero separately. C:95 uses the latter weighted definition. Its :494 improves 4 to 4(1−θ) for θ<1 below every positive atom mass of each marginal. Choose θ=0 for the quoted form. For a direct section induction the squared norm of a mixture is bounded by **linear** weights λ and 1−λ on the two squared norms, plus the squared extra coordinate (1−λ)² when the λ section agrees. The singleton origin in the two-bit cube at (1,0), λ=1/2, rules out squaring both mixture coefficients. Treat empty fibers separately. Check the positive-mass guard before converting extended reals.

### 5 · AS13-ROUND · row 13.2 item 4, pp.241–244

[Spencer's author-hosted §13.2 excerpt, Theorems 13.2.1–2](https://cs.nyu.edu/~spencer/sixsigma.pdf) gives “|rᵢ · (x − z)| ≤ K√n” and “Here K is an absolute constant.”

Quantify K first. For every n, n real rows of length n bounded coordinatewise by one and every z in [−1,1]^n, find a signing x satisfying the bound simultaneously. The preceding 13.2.1 states 6√n for n subsets on n points. The excerpt explicitly relaxes the proof constant. Neither the zero-start matrix theorem alone nor a large unspecified K proves both statements.

C:641 requires λ≥2 and 4.1m exp(−3λ²/8)≤3n/40 to sign more than 30% of the coordinates with row error ≤λ√n. A possible independent reduction for the absolute-K version uses C:927 on every restriction to k active columns. For 1≤k≤n, k log(2n/k+e) ≤ (2+e)n by log u ≤ u. Thus every column submatrix has a signing of cost ≤H=29√((2+e)n). Round (z+1)/2 on a dyadic grid from fine to coarse by signing the odd numerators at each precision j. The update stays in the cube and costs ≤H/2^j. Sum the geometric series, take a constant subsequence of final Boolean vectors for approximations to arbitrary z, then scale back, giving 2H. Check k=0 separately. This route would establish existence only. If the Lovett–Meka walk is in scope it needs its own progress, constraint and termination proofs. Du addresses the sharper zero-start endpoint under different licensing.

## Integration gates and order of work

Revisions below come from lean-toolchain and lake-manifest.json at the source heads, the P entry formalization fields and F MANIFEST.json. M itself reports 4.37.0-rc2. These are comparison points, not a working dependency lock.

|Sources|Lean|Mathlib revision|
|---|---|---|
|E and three P|4.35.0-rc3|`c55e6e786f49471c72fbddbec5415808896aec1e`|
|J|4.35.0-rc2|`065356127b1dc0016f66b7283ce0ce2c4055aa55`|
|A, K|4.36.0|`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`|
|C|4.37.0-rc2|`0c200c9b54fe785fbaeea52be8f47c60245788bc`|
|T|4.37.0-rc2|`a7bad5ae42e320dcf36ebf887120108d5239c727`|
|F direct hits|4.33.1 and 4.30.0|`0df444a360eaa60ab8c11dca51a86af692955474` and `c5ea00351c28e24afc9f0f84379aa41082b1188f`|

M, E, T, C, J and K root LICENSE files contain Apache 2.0. A adds a model-development notice before the Apache text. F manifest specifies Apache-only selection. P source license fields report Apache-2.0. Verify attribution, transitive imports and exact file terms before adopting code. The 57 are source-level mathematical matches, never a prediction of 57 clean imports.

1. **First pilot — 1, 2, 3 and finite 4.** Choose M's graph measure as the public interface. Compare E finite weights and P on their shared revision before porting a single subset to the target Mathlib. Require the clique mass, complementary mass and deletion bound with the same graph carrier. Test p=0,1 and empty vertex sets on paper first.
2. **5, 6, A and elementary 7.** Reduce product-space independence to avoidance inequalities, keeping the direction of the lopsided inequality explicit. Separate P's finite table from C's infinite process. Prove one nontrivial application with no duplicate probability definitions.
3. **16, 8, remaining 4 and 7.** Use conditional choices and limited independence as finite checks. Before importing J, match depBelow to half the ordered overlap and handle D=0 directly. Validate distance conventions and positive polynomial weights.
4. **9, 17, 12.** Compare finite partitions to graphon step functions, then sample triangles. Treat general induced removal as a separate decision. Circuit statements can proceed independently once restriction distributions are fixed.
5. **13, 14, 15.** Start with fractional rounding, then dual shatter and geometric matching. Decide whether games require executable strategies or only existence. Keep the independent lights lenses distinct from any common row estimate.
6. **10, 11 and B lens.** Start fixed-p logic and branch-process estimates before committing to irrational exponents or critical scaling. Stop at finite-rank or tightness statements unless a separate estimate for the stronger endpoints is accepted.

**Decision — hold Alon and Spencer.** The first pilot is attractive on its own. The whole book combines substantial overlap in early methods with little demonstrated transfer in the costliest chapters. The high-risk statements need a licensed edition concordance and an agreed distinction between matching a theorem and reproducing its method. Reconsider after a single-version bridge, a reviewed target list and a separate budget for Chapters 10–11 and 17. Screen rank ten supplies no comparative evidence for selection.

DOSSIER COMPLETE.
