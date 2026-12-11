# Live pin re-check — Marcus on TauCeti (FE #154, MILESTONE-1)

Re-checked live on 2026-12-10 PST (2026-12-11 UTC), before any proof work (brief condition 2).
Inputs: `inputs/PIN-MARCUS-v3.md` (sha256 `fc72b112…`, frozen 2026-11-29/30) and its three
declaration ledgers `inputs/pin-ledgers/`. Machine-readable result: `pins/pin-recheck.tsv`
(regenerate with `python3 -I tools/pin_recheck.py --run`).

## 1. Build pin (isolated, unchanged from the approved TauCeti pin)

| Component | Pin | Date (UTC) | Source of the pin |
|---|---|---|---|
| Lean | `leanprover/lean4:v4.36.0-rc2` | — | TauCeti@23caf731 `lean-toolchain`; already installed under elan (nothing installed) |
| TauCeti | `23caf7311c77a86c3a20d58a0b596b6da705bd94` | 2026-11-10 09:47 | dossier/PIN pin; Derek's TauCeti-build approval 2026-11-28 |
| Mathlib | `1b1ccf4b088b32fa3f23f2de1127433254a81e1e` | 2026-11-02 01:57 | TauCeti@23caf731's own `lake-manifest.json` |
| batteries, aesop, Qq, plausible, importGraph, proofwidgets, LeanSearchClient, Cli | as TauCeti@23caf731's manifest | — | identical transitive pins |

* **Isolation.** The pin lives only in `books/marcus-number-fields/` (`lean-toolchain`,
  `lakefile.toml`, `lake-manifest.json`). The repo's other books keep their own pins
  (e.g. Lean v4.34.1); nothing is forced in either direction.
* **Mathlib is TauCeti's lock, not the dossier's `7e4e7fce`.** TauCeti@23caf731 is only known
  to build against `1b1ccf4b`; `7e4e7fce` (2026-11-10, #45504) is 164 commits ahead of it
  (GitHub compare: ahead 164, behind 0). Building TauCeti on `7e4e7fce` would force an untested
  Mathlib onto it, which condition 2 forbids. Every Mathlib pin is therefore re-checked at
  `1b1ccf4b` below.
* **Oleans, no source rebuild.** Mathlib: `scripts/lake.sh exe cache get` restored 8,715 oleans
  from the machine's existing Mathlib cache (0 downloads). TauCeti: Lake's built-in
  `lake cache get` against TauCeti's public, anonymous artifact cache
  (`cache.taucetiproject.org`; mapping file for exactly `23caf731`, 29,357 entries) restored the
  1,679 TauCeti modules in the closure of the 44 pinned modules in 44 s. Building all 44
  pinned TauCeti modules then exited 0 (13,649 jobs, all replayed or fetched). The wrapper
  `scripts/lake.sh` reproduces this. A cache miss would only cost compile time.
* **Live HEADs cannot be adopted without an install.** TauCeti HEAD `c7f2e345` (2026-12-11)
  requires `leanprover/lean4:v4.37.0-rc1` (bumped by `e0e414ce`, #44275, 2026-11-20). That
  toolchain is not installed here, and installs need the owner's decision. The last TauCeti
  commit on an installed toolchain is `aa3cfad1` (2026-11-20, Lean v4.36.0, Mathlib
  `fc4f59e5`). It gains only one Marcus-relevant file over the pin (see §4), so the build
  stays on the approved `23caf731`.

## 2. What moved since the dossier pins (live HEADs)

| Repository | Frozen pin (date) | Live HEAD (date) | Moved | Effect on this build |
|---|---|---|---|---|
| leanprover-community/mathlib4 | `7e4e7fce` (11-10) | `c61cf71f` (12-11) | yes | Build uses TauCeti's lock `1b1ccf4b` (11-02), not either of these; see §3. |
| TauCetiProject/TauCeti | `23caf731` (11-10) | `c7f2e345` (12-11) | yes | HEAD needs Lean v4.37.0-rc1 (not installed). 2 of the 44 pinned module paths no longer exist at HEAD (`ClassFields.Examples.SqrtNegFive`, `NumberField.Quadratic.PrimeDecomposition`). New Marcus-relevant files: §4. |
| WangFrankie/QuadraticNumberFields | `a458ae67` (10-30) | `a458ae67` | no | Pins Mathlib `56a00585` / Lean v4.35.0, so it cannot be a Lake dependency next to Mathlib `1b1ccf4b`. See §3.3. |
| facebookresearch/atlas-lean | `18d1aa39` (11-05) | `9a5ea312` (12-11) | yes | Pins Mathlib `56a00585` / Lean v4.35.0, so it is not a dependency either. See §3.3. |
| TauCetiProject/TauCetiRoadmap | `651d0822` (11-10) | `58d726f9` (12-11) | yes | Evidence only. |
| leanprover/hex-number-field | `745b5710` (10-15) | `287b66df` (12-01) | yes | Prior art only. |
| ImperialCollegeLondon/FLT | `a3210204` (10-22) | `9b206551` (11-29) | yes | Prior art only. |
| CBirkbeck/chebotarev-density | `c64095e6` (07-11) | `c64095e6` | no | Excluded (6 sorrys). |
| prove2me/formalpedia | `acf1cadf` (11-10) | `b26b9fa4` (12-10) | yes | Index evidence only. |
| isabelle-prover/mirror-afp-devel | `4b076586` (11-08) | `932bcf9f` (12-10) | yes | Comparison only. |
| jrh13/hol-light | `2828953e` (11-10) | `709290c7` (12-11) | yes | Comparison only. |
| math-comp/math-comp | `86649d98` (11-10) | `e42f9e4b` (12-09) | yes | Comparison only. |
| metamath/set.mm | `ddbc7eee` (11-10) | `4117c0ce` (12-10) | yes | Comparison only. |

All 13 frozen SHAs still resolve on GitHub.

## 3. What still resolves sorry-free at the build pin

`tools/generated/PinRecheck.lean` imports `Mathlib` plus the 44 pinned TauCeti modules. For
each of the **241 distinct pinned Lean names** in the two dependency repositories (Mathlib
161, TauCeti 84), it checks whether the name exists and runs `Lean.collectAxioms`, the
function behind `#print axioms`. It elaborates with exit 0.

| Result | Names |
|---|---:|
| Resolve, with axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`} (229 use all three, 2 only `propext`, 1 `propext`+`Quot.sound`, 1 none) | **233** |
| Resolve, with `sorryAx` or any other axiom | **0** |
| Do not resolve under the pinned name (§3.1) | **8** |
| Names in non-dependency repositories (§3.3) | 29 |

### 3.1 The eight unresolved dependency names

| Pinned name (repo@sha) | Why it does not resolve at the build pin | Disposition |
|---|---|---|
| `NumberField.RingOfIntegers.norm` (mathlib4@7e4e7fce) | The namespace was renamed after the lock by mathlib4 `1c2b1558` (#45809). The same declaration is `RingOfIntegers.norm` at `1b1ccf4b`, where it resolves with the standard axioms. | Use the old name. No coverage change (T4 row). |
| `QuadraticAlgebra.Int.algEquivIntegralClosure`, `QuadraticAlgebra.Int.isIntegralClosure_iff`, `QuadraticAlgebra.Int.isIntegrallyClosed_iff` (mathlib4@7e4e7fce) | Added by mathlib4 `a84939a2` (#43088, 2026-11-04), after the lock. `Mathlib/Algebra/QuadraticAlgebra/Int.lean` has 238 lines at the lock and 309 at `7e4e7fce`. | T1.C2 (quadratic rings of integers) is the only node that needs them. Re-prove the statement in `Marcus/` on the 1b1ccf4b API, or keep it open with this exact gap. |
| `fermatLastTheoremThree_case_1` (mathlib4@7e4e7fce) | The declaration exists in source at both `1b1ccf4b` and `7e4e7fce`, but it is **module-private** there: `FLT/Three.lean` is a `module` with no `public section`, and only `fermatLastTheoremThree` is `public`. Downstream code cannot import it at either pin. The PIN ledger verified it at source level only. | The public `fermatLastTheoremThree` (resolves, standard axioms) covers the X3 statement. Record this as a PIN-ledger correction. |
| `TauCeti.NumberField.dedekindZeta_eq_prod_LFunction_primitiveCharacter`, `TauCeti.NumberField.dedekindZeta_residue_eq_prod_LFunction_one`, `TauCeti.LFunctions.dedekindZetaC_eq_prod_LFunction_primitiveCharacter` (TauCeti@911e17d6) | These are PIN §4.1 *drift* references from a later TauCeti commit and are absent at `23caf731`. That is expected: the manifest never counted them as coverage. | None. T44 stays OPEN at this pin unless this build proves it (see the Ch. 7 hard node). |

### 3.2 Coverage consequence

Every node the PIN manifest marked COVERED through Mathlib or TauCeti names still has its
pins resolving sorry-free at the build pin. The one exception is **T1.C2**, whose Mathlib pins
postdate the lock (§3.1). For X3, the private `fermatLastTheoremThree_case_1` is replaced by
the public `fermatLastTheoremThree`.

### 3.3 Pins in repositories that cannot be dependencies

QuadraticNumberFields@a458ae67 (26 names) and atlas-lean@18d1aa39 (3 names) both pin Mathlib
`56a00585` on Lean v4.35.0. A Lake build cannot contain two Mathlibs, so neither repository can
sit beside TauCeti@23caf731. Each node whose PIN coverage rests *only* on these names must be
handled at the build pin in one of three ways:

1. covered by a Mathlib/TauCeti declaration at the pin;
2. re-proved in `Marcus/` (porting with Apache-2.0 attribution where the proof is adapted);
3. kept open with the exact gap named.

Every name, with its PIN row, is in `pins/pin-recheck.tsv` (status `NOT-A-DEPENDENCY`).

| Repository | Names | Topics (PIN rows) |
|---|---|---|
| QuadraticNumberFields | `RingOfIntegers.ringOfIntegers_classification`, `RingOfIntegers.discr_formula` | quadratic rings of integers and discriminants (Thm 1 Cor. 2 row) |
| QuadraticNumberFields | `Splitting.isSplit_iff_legendreSym_eq_one`, `isInert_iff_legendreSym_eq_neg_one`, `isRamified_of_odd_dvd`, `isRamified_two_of_mod_four_ne_one`, `isInert_two_of_mod_eight_eq_five`, `isSplit_two_of_mod_eight_eq_one` | quadratic splitting (Thm 25 row) |
| QuadraticNumberFields | `Units.*` (5), `Examples.Sqrt17.classNumber_eq_one`, `Examples.SqrtNeg5.classNumber_eq_two`, `BinaryQuadraticForm.*` (3) | Ch. 5 quadratic units, class numbers and forms (exercise rows) |
| QuadraticNumberFields | `ClassGroup.GenusTheory.*` (3), `CommGroup.twoRank`, `CommGroup.card_squareQuotient_eq_two_pow_twoRank`, `NarrowClassGroup.twoRank`, `Qsqrtd.narrowClassNumber_eq_cases_fundamentalUnit`, `Qsqrtd.Imaginary.narrowMulEquivClassGroup` | narrow class groups and genus theory (Ch. 6 / Ch. 8 rows) |
| atlas-lean | `IsDedekindDomain.isPrincipalIdealRing_quotient`, `NumberField.IsHilbertClassField`, `NumberField.Set.HasPolarDensity` | quotient PID (Thm 17), Hilbert class field predicate, polar density (Ch. 8) |

## 4. New upstream material touching OPEN nodes (recorded, not adopted)

These files exist at TauCeti HEAD (`c7f2e345`, Lean v4.37.0-rc1) but not at the pin. They are
relevant to the named OPEN nodes. Using them would need a toolchain install (owner decision),
so they are reported here and do not count as coverage.

| TauCeti file (HEAD) | At `aa3cfad1` (last v4.36.0 commit)? | Marcus nodes it bears on |
|---|---|---|
| `NumberTheory/NumberField/Cyclotomic/DedekindZeta.lean`, `LFunctions/DedekindZeta/Cyclotomic.lean` | yes (first seen at `911e17d6`) | T44 for K = ℚ(ω_m) only. Marcus states T44 for every abelian K. |
| `NumberTheory/DirichletCharacter/Even/Series.lean` | no | T45 (even-character L(1, χ)) |
| `NumberTheory/NumberField/Cyclotomic/CircularUnits/{Basic,CyclicGeneration}.lean` | no | X50 / T47 (cyclotomic units, h = h⁺h⁻) |
| `NumberTheory/ClassFieldTheory/ClassFields/PrincipalIdeal.lean` | no | C8.F1 Furtwängler capitulation clause (excluded by NB1) |
| `NumberTheory/Chebotarev/Bauer/{Basic,RationalPrimes}.lean` | no | T43.C2 (Bauer) |
| `NumberTheory/NumberField/CanonicalEmbedding/MaximalRealSubfield.lean`, `ComplexConjugation/MaximalRealOrCMSubfield.lean` | no | X14 (maximal real subfield) |

The lean-file count between pin and HEAD went from 29,382 to 53,218 (31,337 added, 7,501
removed or moved).

## 5. Count reconciliation

See `nodes/NODES.md`. The canonical list has **253 nodes (191 main-text + 62 flagged exercise
clusters)**. It is re-derived node by node from dossier v3 §1.1–§1.9 and agrees with the frozen
census in every chapter. The brief's `169/243` and `176/238` are the failed v1 dossier's
figures.
