# J. H. van Lint · Introduction to Coding Theory

Third edition, Springer GTM 86 (1999) · [FE #73 including the review history](https://github.com/derekblair/formalize-everything/issues/73) · 14 December 2026 UTC

**Hold van Lint for the next book.** The most promising independent target is §7.5. Constructions and bounds now have substantial overlap, while the path from the metric to the perfect-code obstruction still needs a precise scope and an arithmetic proof plan. Rank nine is a screen label. This is research for a future manifest.

## What can be counted

[Springer edition record](https://link.springer.com/book/10.1007/978-3-642-58575-3), [front matter](https://link.springer.com/content/pdf/bfm:978-3-642-58575-3/1) pp. XI–XIV and [back matter](https://link.springer.com/content/pdf/bbm:978-3-642-58575-3/1) pp. 195–217, 218–222 and 223–227 (solutions, references and index). Public publisher PDFs retrieved 14 December, SHA-256 respectively
`05ad5830bfea9f1313f9966c4b06a3ec00808dff7035055c1d37ce3282f4eb3b` and
`ec9d56b2c215c0c86949439bb4bfbaeb087b56ba8a49afa2f07118d9ca397d23`.
The book has **13** chapters. The issue's final novelty comment compresses the scope too far. Goppa and good algebraic families are in 9 and 11.

The following is a section-based estimate of externally meaningful declarations. The public material does not expose a complete numbered body. Each vector records the largest item suffix seen per substantive section, starting at .1, including introductions and excluding comments and problems. Zero means unseen. Reproduce with `pdftotext -layout` on the back matter, matching `(?<![\d.])C\.S\.(\d+)` for each listed chapter and section. Omit 10.3.2 cited in the arithmetic problem 12.5.4 as suspect. Retain equations and examples as *proxies* for intervening work, including Example 6.6.10. These maxima cannot certify a theorem count. In particular an equation can cost zero nodes and one construction can need many.

| Ch. | Pages | Maxima by section | Sum | Base | Dense | Problem IDs | X |
|---|---|---|---:|---:|---:|---|---:|
|1|1–21|0 7 9 5|21|24|25|—|0|
|2|22–32|0 0 0|0|9|12|2.5.1–7|7|
|3|33–46|6 0 3 0 3 8|20|26|30|3.8.1–15|15|
|4|47–63|0 0 0 0 9 4|13|25|29|4.8.1–11|11|
|5|64–80|8 16 5|29|29|29|5.5.1–12|12|
|6|81–111|0 0 0 4 2 10 0 0 5 0 0|21|43|51|6.13.1–14|14|
|7|112–127|0 0 7 6 6|19|25|27|7.7.1–8|8|
|8|128–138|4 7 0 1|12|17|19|8.5.1–7|7|
|9|139–147|0 7 1 0 0 1|9|22|27|9.8.1–5|5|
|10|148–166|0 3 0 0 3 0 5 0|11|26|33|10.10.1–6|6|
|11|167–172|0 0|0|6|8|11.4.1–3|3|
|12|173–180|0 0 0|0|9|12|12.5.1–4|4|
|13|181–194|0 0 0 2 7|9|19|23|13.7.1–3|3|
|1–7|||123|181|203||67|
|1–11|||155|252|290||88|
|1–13|||164|280|325||95|

Base sums max(item suffix, 3) sectionwise, budgeting a definition, a supporting lemma and a result per thin section. Dense adds a second supporting result to that minimum. X counts distinct solution headings, normalizing 6.13.1.1 between 10 and 12 to 11 and counting 4.8.2 once. It measures represented problems, including computations. Adding one node per problem to base gives **248 / 340 / 375** respectively. For a narrower working estimate add just the one highlighted result per problem section below to base, giving **187 / 262 / 292**. These are scenarios, without internal proof helpers or a completeness claim. The screen's ~210 core could arise from different splitting or exercise choices. Its ~240 through 11 already falls below this base model. Neither is a verified census. No percentage of reusable nodes follows.

## Statement inventory

Section numbers below refer to the publisher contents. D names objects to define, L and T give proposed lemma and theorem targets in mathematical terms. These are reconstructions for planning. Explicit numbered references come from the hints and can designate intermediate formulas. X selects one reusable argument per problem section from those hints. Recheck hypotheses, exact statements, proof versus citation and remaining problems against a licensed body before freezing any ID.

1. **Background.** §1.1 D finite extension, primitive element and trace, L Frobenius orbits control minimal polynomials. §1.2 D q-ary Krawtchouk basis, T orthogonality and Christoffel–Darboux (index p.16, compare 1.2.7 in 7.7.6). §1.3 L row inner products in the Paley construction (1.3.8 used by 4.8.8). §1.4 D expectation and variance, T tail control for sums (1.4.5 used in Ch.11 solutions).
2. **Channel coding.** §2.1 D binary symmetric channel, rate and decoding error. §2.2 L count typical errors, T reliable transmission below capacity. §2.3 compare error rates at fixed information throughput. X 2.5.7 bound the distance-two neighbours of a word using disjoint pairs of error positions.
3. **Linear codes.** §3.1 D block, distance, balls, L disjoint balls imply packing (3.1.6). §3.2 D generator, dual and syndrome, T minimum weight equals minimum distance for nontrivial linear codes. §3.3 derive Hamming parameters from projective columns. §3.4 bound correctable errors from orthogonal checks. §3.5 transform the weight enumerator under duality (3.5.3). §3.6 D Lee weight, derive enumerator constraints (3.6.8). X 3.8.3 identify the second dual coset by the all-ones word for odd binary length and self-orthogonal code of codimension one in its dual.
4. **Constructions.** §4.1 L convert orthogonality into half-length distance. §§4.2–3 T binary and ternary Golay parameters, extension and puncture. §4.4 track dimension and distance under doubling. §4.5 D Boolean degree filtration, derive dimension, distance, duality and hyperplane supports (4.5.5–7, 4.5.9). §4.6 D Kerdock family, weight distribution (4.6.4 used by 8.5.4). X 4.8.6 puncture at a differing coordinate of a closest pair then restore even distance by parity extension.
5. **Extremal size.** §5.1 D maximum cardinality A_q(n,d), L binary parity shift (5.1.3), T maximal packing gives Gilbert lower bound. §5.2 Plotkin, Elias and Johnson (index pp.67, 70, 72), constant-weight column counts and shortening (5.2.10, 5.2.14–15). §5.3 D distance distribution, L transform positivity (5.3.3), T LP upper bound (5.3.4). X 5.5.9 double-count centres at distance w to get M binom(n,w) ≤ 2^n A(n,2k,w) for binary distance 2k.
6. **Cyclic codes.** §§6.1–2 D shift ideal modulo X^n−1, T generator divisibility, dimension and check polynomial. §§6.3–5 relate defining zeros, idempotents and spectral coordinates under separability (6.4.4, 6.5.2). §§6.6–7 T consecutive roots force designed distance, L recover locator from syndromes. §6.8 evaluation and cyclic Reed–Solomon descriptions, MDS equality. §6.9 quadratic-residue square-root bound (6.9.2). §§6.10–11 repeated roots at even binary length and generalized Reed–Muller parameters. X 6.13.9 combine odd distance and strengthened residue bound to restrict parameters.
7. **Perfect packing.** §7.1 T Lloyd integral roots. §7.2 D characteristic polynomial, L translate its action into distance counts. §§7.3–4 D uniform packing constants, T derive parameter restrictions and check examples including Preparata (7.3.5, 7.3.7, 7.4.6). §7.5 exclude other nontrivial perfect parameters for prime-power alphabet. X 7.7.5 combine two Lloyd roots (7.5.2, 7.5.6) and binary sphere divisibility for radius two.
8. **Quaternary codes.** §§8.1–2 D module, Lee distance and Gray image, L Gray isometry, T binary image linearity criterion (8.2.7). §§8.3–4 lift roots over Galois rings and characterize cyclic ideals. X 8.5.7 compare the minimum distance of the extended Preparata span with its Hamming ambient code.
9. **Goppa.** §§9.1–2 D support disjoint from roots and rational congruence, L parity checks, T redundancy and distance estimates (9.2.7). §§9.3–4 sharpen binary distance under squarefreeness (9.3.1), pass to asymptotic parameters. §§9.5–6 recover errors and relate generalized BCH checks (9.6.1). X 9.8.3 derive d ≥ d₁+d₂−1 from the additional vanishing equations.
10. **Curves.** §§10.1–4 D rational points, divisors and differentials, L degree and residue constraints. §10.5 T Riemann–Roch (10.5.1). §§10.6–7 bound evaluation dimension and distance, identify differential dual and compute examples. §10.8 compare asymptotic point/genus ratio with Gilbert–Varshamov. X 10.10.6 apply Riemann–Roch to 3Q in genus three.
11. **Good families.** §11.1 L count bad multipliers to prove existence. §11.2 D Justesen concatenation, T positive rate and relative distance simultaneously. X 11.4.3 derive an entropy estimate after deleting symbols from a multiplier family.
12. **Arithmetic.** §12.1 D multiples of A and cyclic representation. §12.2 L relate modular and signed digit weights. §12.3 T single-error correction under Mandelbaum–Barrows hypotheses. X 12.5.1 repetition of powers modulo A gives a multiple of A, with cancellation only under coprimality.
13. **Convolutional.** §§13.1–2 D polynomial encoder, free distance and decoding paths. §13.3 T existence via a Gilbert-type count. §13.4 transfer cyclic block distance under construction hypotheses (13.4.2). §13.5 L characterize action preserving outputs (13.5.7). X 13.7.3 lower-bound finite output weight from its first and last nonzero blocks.
