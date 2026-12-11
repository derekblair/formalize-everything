# Independent Crossed Review — Marcus Dossier v3 (`DOSSIER-MARCUS-v3.md`, FE #154)

- **Ticket:** `derekblair/formalize-everything#154` — Daniel A. Marcus, *Number Fields* (2nd ed., 2018) research dossier
- **Target Under Review:**
  - `DOSSIER-MARCUS-v3.md` (`846` lines, SHA-256 `86af53eee409d46854a7524f3f23d15843d2571baed5f5d6cfbec79206c7c5b1`, ends `DOSSIER COMPLETE.`)
  - Accompanying amended report: `FIX-MARCUS-DOSSIER-REPORT-v2.md` (`451` lines, SHA-256 `0f27e9cfc412d0835128cbcae716df471540a92be50cb5e805203394ee45fcb6`, ends `FIX-MARCUS-DOSSIER-V2_DONE`)
  - Prior review in task dir: `REVIEW-MARCUS-DOSSIER-v2.md` (`264` lines, SHA-256 `0bc90a706dc25f0649433fbe586685dbbfd91a7b147e2f9898a405ee3e4b55c7`, ends `REVIEW-MARCUS-DOSSIER-v2_DONE`, `VERDICT: PASS WITH ISSUES`) — matches SHA-256 cited at `DOSSIER-MARCUS-v3.md:L6`.
- **Reviewer Identity & Independence:** Independent crossed reviewer running on `bakkie` (`/home/derekblair/projects/math/tasks/neon-review-marcus-v3-20261124/`). Did not author v1, v2, or v3 of the dossier or remediation reports.
- **Live-Verification Date & Method:** `2026-11-24`. Note: the `gh` CLI binary is not installed on `bakkie` (`which gh` → not found), so every live repository, commit, tree, file, declaration, and search verification was executed directly via public HTTPS against `https://api.github.com/repos/...`, `https://api.github.com/search/repositories`, `https://raw.githubusercontent.com/...`, `git ls-remote`, `https://www.isa-afp.org/...`, and `https://data.palomar-registry.org/api/v1/results` using `curl`, `git`, and Python `urllib.request`. Zero Lean/lake builds, zero installs/removals, zero repository/GitHub writes.
- **Lineage Clarification:** `BRIEF.md` refers to the original 5 blocking defects (`B1`–`B3` across citations/paths/SHA/Thm 44 Cor. 3/censuses) as "the v2 FAIL findings"; in the staged documents, those 3 blocking findings caused **v1** (`DOSSIER-MARCUS.md`) to `FAIL`, were remediated into **v2**, which received `PASS WITH ISSUES` in `REVIEW-MARCUS-DOSSIER-v2.md` with 4 non-blocking findings (`NB1'`–`NB4'`), and were tidied into **v3** (`DOSSIER-MARCUS-v3.md` + `FIX-MARCUS-DOSSIER-REPORT-v2.md`). This review independently re-verifies **every** original FAIL finding (`BRIEF.md` items 1–5) **and** every v2 tidy-up finding (`NB1'`–`NB4'`) first-hand from live sources, without trusting either the dossier or the fix report.

---

## §1. Per-Finding First-Hand Verification (`BRIEF.md` Findings 1–5 & v2 `NB1'`–`NB4'`)

### Finding 1 — 15+ cited theorems non-existent at pinned SHAs; statement fidelity (`BRIEF.md` #1 / v1 `B1` / v2 `NB1'`)

- **Verification Commands Run:**
  - Scraped all `270` backticked code/identifier tokens from `DOSSIER-MARCUS-v3.md` and fetched every cited file directly from `https://raw.githubusercontent.com/<owner>/<repo>/<pinned_sha>/<path>` across all 7 cited repositories (`mathlib4@7e4e7fce`, `TauCeti@23caf731`, `TauCeti@911e17d6`, `QNF@a458ae67`, `atlas-lean@18d1aa39`, `CBirkbeck@c64095e6`, `hol-light@2828953e`).
  - Parsed every Lean 4 file's `namespace` / `section` / `end` / `_root_.` stack (comment-stripped) to check exact declaration existence, exact fully-qualified Lean 4 name, exact line number, and code `sorry` count across **`221` unique declaration citations** in `DOSSIER-MARCUS-v3.md` and all **`232` rows** in `FIX-MARCUS-DOSSIER-REPORT-v2.md` §2.
  - Read the actual Lean 4 / HOL Light type signatures for the cited theorems across all chapters (Ch. 1–8 + Appendices A–C) and compared them against Marcus's theorem statements and v3's coverage claims.
- **First-Hand Verification Results:**
  - **Existence & Sorry-Freedom:** **`221 / 221`** cited declarations in `DOSSIER-MARCUS-v3.md` and **`232 / 232`** rows in `FIX-MARCUS-DOSSIER-REPORT-v2.md` §2 genuinely exist at their pinned commits at the **exact** cited line numbers (`0` fabricated theorems, `0` line-number mismatches in v3, `0` line-number mismatches in `FIX-MARCUS-DOSSIER-REPORT-v2.md` §2).
  - **Code `sorry` audit across all fetched `.lean` files:** **`0` code `sorry`s** in every file credited as covering Marcus (`mathlib4`, `TauCeti`, `QNF` core, `atlas-lean`). The only files with code `sorry`s are the two explicitly audited WIP/stub files: `WangFrankie/QuadraticNumberFields@a458ae67` `QuadraticNumberFields/Euclidean/Basic.lean` (`5` sorrys at `L44, L51, L58, L65, L72`, confirmed unimported by `QuadraticNumberFields.lean`) and `CBirkbeck/chebotarev-density@c64095e6` (`5` sorrys in `CebotarevDensity/Density.lean` `L101, L120, L127, L150, L158` + `1` sorry in `CebotarevDensity/Main.lean:L33` for `theorem chebotarev_density` at `L26` = `6` total).
  - **Forbidden v1 fabricated tokens:** Grep across all `846` lines of `DOSSIER-MARCUS-v3.md` for all v1 fabricated identifiers (`norm_le_tendsto`, `absNorm_differentIdeal_eq_abs_discr`, `prime_dvd_discr_iff_ramified`, `instZspanUnitLattice`, `Units.Basis.Select`, `instFintypeTorsion`, `instCyclicTorsion`, `arithFrobenius`, `Ideal.IsGaloisGroup.decompositionSubgroup`, `discr_mul_index_pow_two`, `adjoin_primitiveRoot_add_inv_eq_top`, `not_monogenic_ringOfIntegers`, `Nat.infinite_setOf_prime_and_modeq`, `ZMod.LFunction_ne_zero_of_one_le_re`) returned **`0` hits**.
  - **v2 `NB1'` (10 wrong `mathlib4@7e4e7fce` namespace qualifiers):** All 10 verified **FIXED** live against the enclosing Lean 4 namespace stacks:
    - `Mathlib/RingTheory/Trace/Basic.lean:L250` → `trace_eq_sum_embeddings` (root; fixed at `L494, L644`).
    - `Mathlib/RingTheory/DedekindDomain/Ideal/Basic.lean:L158` → `FractionalIdeal.mul_inv_cancel_of_le_one` (fixed at `L649`).
    - `Mathlib/NumberTheory/RamificationInertia/Ramification.lean:L398` → `Ideal.ramificationIdx'_algebra_tower` (fixed at `L650`).
    - `Mathlib/NumberTheory/RamificationInertia/HilbertTheory.lean:L201, L215, L366, L465, L478` → `IsDecompositionField`, `IsInertiaField`, `IsInertiaField.rank_decompositionField`, `IsDecompositionField.ramificationIdx_eq`, `IsDecompositionField.inertiaDeg_eq` (fixed at `L653`).
    - `Mathlib/NumberTheory/NumberField/ClassNumber.lean:L78` → `NumberField.exists_ideal_in_class_of_norm_le` (fixed at `L657, L711, L713`).
    - `Mathlib/NumberTheory/NumberField/Units/DirichletTheorem.lean:L359, L374, L416, L466, L476, L506` → `NumberField.Units.{rank, instZLattice_unitLattice, logEmbeddingEquiv, basisModTorsion, fundSystem, exist_unique_eq_mul_prod}` with `NumberField.Units.dirichletUnitTheorem.logEmbedding_ker` (`L127`) cleanly separated before `end dirichletUnitTheorem` (`L350`) (fixed at `L658, L726`).
  - **Key v1 factual errors re-verified fixed:**
    - `Ex. 2.35` (`#14`): live read of `TauCeti/NumberTheory/NumberField/Cyclotomic/MaximalRealSubfield.lean` (`144` lines, `L60–132`, `L96` `mem_maximalRealSubfield_iff_star_eq`) confirms it characterizes the subfield only; v3 accurately marks `Ex. 2.35` `OPEN` (`L15, L543, L612, L648`).
    - `Cubic23`: live read of `TauCeti/NumberTheory/NumberField/WorkedExamples/Cubic23/Invariants.lean` (`L46` `discr_polynomial` for `X ^ 3 - X ^ 2 + 1`, `L87` `discr_eq_neg_twenty_three`, `L120` `classNumber_eq_one`) confirms discriminant `-23` cubic; v3 records this accurately (`L15, L538, L613, L615`).
    - HOL Light `ANT/`: live read of `jrh13/hol-light@2828953e` confirms `ANT/cyclotomic_integers.ml:L1029` `CYCLOTOMIC_FIELD_RING_OF_INTEGERS`, `ANT/classgroup.ml:L533` `NUMBER_FIELD_CLASS_GROUP_FINITE`, `ANT/unit_theorem.ml:L741` `NUMBER_FIELD_FUNDAMENTAL_UNITS`, `ANT/regulator.ml:L946` `NUMBER_FIELD_REGULATOR`, `ANT/hilbert_formula.ml:L699` `NUMBER_FIELD_DIFFERENT_HILBERT_FORMULA`, `ANT/stickelberger.ml:L264` `NUMBER_FIELD_DISCRIMINANT_MOD_4`, `ANT/frobenius_density.ml:L1533` `NUMBER_FIELD_FROBENIUS_DENSITY`, `ANT/discriminant_compositum.ml:L1895` `NUMBER_FIELD_COMPOSITUM_DISCRIMINANT`, `ANT/minkowski_theory.ml:L568` `NUMBER_FIELD_IDEAL_MINKOWSKI_NORM` (box bound $\sqrt{|d_K|}$ only), and `ANT/dedekind_zeta.ml:L1139` `NUMBER_FIELD_IDEAL_COUNT_BOUNDS` ($cN \le i(N) \le CN$ only).
  - **Residual non-blocking statement-fidelity & qualification findings discovered first-hand:**
    - `TauCeti@23caf731` does **not** yet assemble ideal principalization (the Principal Ideal Theorem) in `H(K)` — overclaimed for `Ch. 5 Thm 35 Cor. 2` and `Ch. 8 † Fact 1` (recorded as **`NB1-v3`**).
    - Several §3.2 rows (`Thm 12`, `Thm 13`, `Thm 26`, `Thm 30`, `Thm 43 Cor. 2`) cite adjacent or narrower declarations without noting the small adapter delta, and 6 flagged exercises (`#18, #19, #20, #22, #23, #28`) are absent from §3.2 (recorded as **`NB2-v3`**).
    - Two partially-qualified `TauCeti` names omit `DirichletCharacter.` (`IsPrimitive.norm_gaussSum`, `IsPrimitive.sum_inv_mul_pi_mul_cot`) and `logEmbeddingEquiv`'s type is written `≃+` instead of `≃ₗ[ℤ]` (recorded as **`NB3-v3`**).
- **Status:** **FIXED** *(all blocking defects — fabricated/non-existent theorems, wrong line numbers, `sorry`s, and all 10 `NB1'` namespace errors — are 100% resolved; residual statement-scope and pin-manifest precision caveats recorded as non-blocking `NB1-v3`–`NB3-v3`).*

---

### Finding 2 — 25+ dead file paths (`BRIEF.md` #2 / v1 `B1` / v2 `NB3`, `NB4`, `NB6`, `NB7`, `NB4'`)

- **Verification Commands Run:**
  - Programmatically extracted all `486` backticked path-like tokens in `DOSSIER-MARCUS-v3.md`, expanded all brace expressions, included all `77` files in the 5 `mathlib4` ANT directories, all `15` `[marcus1977number]` files, all `22` `formalpedia` index files, and all pinned + live-drift files across every cited repo (`233` unique `(repo@sha, path)` pairs total).
  - Fetched all `233` files live via `https://raw.githubusercontent.com/<owner>/<repo>/<sha>/<path>`.
  - Verified GitHub tree counts via `https://api.github.com/repos/.../git/trees/...` and `/contents/...`.
- **First-Hand Verification Results:**
  - **File existence:** **`233 / 233` HTTP 200 (`0` HTTP 404s)**. Zero dead file paths remain anywhere in `DOSSIER-MARCUS-v3.md`.
  - **Directory / repo file counts verified live:**
    - `mathlib4@7e4e7fce` 5 ANT directories: `NumberField/` (`42`) + `RamificationInertia/` (`7`) + `Cyclotomic/` (`5`) + `ClassNumber/` (`5`) + `DedekindDomain/` (`18`) = **`77`** `.lean` files (exact match, all non-truncated git trees).
    - `mathlib4@7e4e7fce` `[marcus1977number]` citations: confirmed in all **`15 / 15`** listed files (`ClassNumber.lean` has 4 hits; the other 14 files have 1 hit each).
    - `WangFrankie/QuadraticNumberFields@a458ae67`: recursive git tree (`truncated=False`) has **`209` blobs** and **`182` `.lean` files** (exact match); `QuadraticNumberFields.lean` (`88` lines) does **not** import `Euclidean`.
    - `TauCeti@23caf731`: all `8 / 8` direct Marcus citations verified at exact lines (`Index/RootField.lean:L38`, `RingTheory/Polynomial/FactorDegrees.lean:L54`, `FieldTheory/GaloisGroups/FactorDegrees.lean:L50`, `Quadratic/Model.lean:L55`, `Frobenius/CycleType.lean:L56`, `Cubic23/Invariants.lean:L34`, `Cubic23/Units.lean:L43`, `Quadratic/PrimeDecomposition.lean:L64`).
    - `CBirkbeck/chebotarev-density@c64095e6`: exact **`7` `.lean` files** verified in git tree (`CebotarevDensity.lean`, `CebotarevDensity/{Density,Frobenius,Main}.lean`, `CebotarevDensity/ForMathlib/{CharacterOrthogonality,IndexImageCount,LogOneDivSubOne}.lean`).
    - `leanprover/hex-number-field@745b5710`: **`18`** `.lean` files; `ImperialCollegeLondon/FLT@a3210204`: **`271`** `.lean` files.
    - `jrh13/hol-light@2828953e` `ANT/`: **`93` entries** = **`92` `.ml` files + `README`**; `ANT/README:L274` = `D. A. Marcus, "Number Fields", Springer 1977.`; `ANT/discriminant_compositum.ml` cites Marcus at `L9, L60, L1021, L1686` and proves `NUMBER_FIELD_COMPOSITUM_DISCRIMINANT` at `L1895`.
    - `prove2me/formalpedia@acf1cadf`: `envs/` has exact subdirs `['0df444a', '777aaa6', 'c5ea003']` (`22` `index-*.jsonl` files); scanning all `22` files yields exact **`89` `"marcus"` lines** (`44` `Arapostathis` Steven I. Marcus, `44` `GeoLipLearn`/`GeoRobustLearn` Michael B. Marcus, `1` `TwinWidthI` Adam Marcus, **`0`** Daniel A. Marcus).
    - `isabelle-prover/mirror-afp-devel@4b076586` `thys/` (non-truncated git tree): **`1,048` entries** (`1,044` dirs + `4` non-dirs `LICENSE`, `LICENSE.LGPL`, `ROOT`, `ROOTS`); `thys/Class_Field_Theory` → **HTTP 404** on both GitHub mirror and `https://www.isa-afp.org/entries/Class_Field_Theory.html`.
    - `xaver243/Chebotarev-Density` and `api.github.com/users/xaver243` → both **HTTP 404**.
  - **Explicit file line-count claims & proof spans:** All **`26 / 26`** file line counts in v3 (`Ideal/Asymptotics.lean` `163`, `DedekindZeta.lean` `93`, `ConductorDiscriminant.lean` `128`, `MaximalRealSubfield.lean` `144`, `GenusTheorem.lean` `108`, `TwoRank.lean` `110`, etc.) and tightened `NB4'` proof spans (`DedekindZeta.lean:L78–91`, `GenusTheorem.lean:L39–104`) verified exact live.
- **Status:** **FIXED**

---

### Finding 3 — Fabricated commit SHA (`BRIEF.md` #3 / v1 `B1` / v2 `NB4'`)

- **Verification Commands Run:**
  - Extracted every hex token (`len 7–64`) from `DOSSIER-MARCUS-v3.md` and queried `https://api.github.com/repos/<owner>/<repo>/commits/<sha>` for every cited commit SHA (`23` unique repo/SHA pairs across all `12` repositories + PRs + drift heads), plus `git ls-remote` on `QuadraticNumberFields`, `CBirkbeck/chebotarev-density`, and `hex-number-field`.
- **First-Hand Verification Results:**
  - **`23 / 23` cited commit SHAs return HTTP 200** and resolve to real commits in their cited repositories:
    - `leanprover-community/mathlib4`: pinned `7e4e7fce6f5232c04234987ed5fd321aad1ec19e` (`2026-11-10T10:37:19Z`, PR `#45504`), live `12e50b6eab23e1b8041fdd98cdf71423774f116a` (`2026-11-20T19:08:37Z`, `+332` commits, `0` files touched in `NumberField/`, `LSeries/`, `DirichletCharacter/`, `FLT/`, `RamificationInertia/` via `/compare/`), PR `#43088` `a84939a26903163e1b98ee002bc94e9563e75c12` (`2026-11-04T16:31:44Z`, `+85/-3`, 2 files), PR `#45809` `1c2b15588600590f730652752b5c5c2508fca645` (`2026-11-08T15:51:21Z`, **`+87/-24`**, 6 files — confirming `NB4'` fix).
    - `WangFrankie/QuadraticNumberFields`: `a458ae67e9a10e91355afaebfdd55ecbceebc4bc` (`2026-10-30T16:14:50Z`, still `HEAD` on `2026-11-24`). *(Minor non-blocking metadata error `NB4-v3`: v3 `L515` quotes commit message `chore: record zenodo doi`, whereas the actual commit subject of `a458ae67` is `feat: generalize quadratic matrix centralizers and split GL2 normalization (#81)`; the Zenodo DOI `10.5281/zenodo.21091163` is present in `README.md`.)*
    - `TauCetiProject/TauCeti`: pinned `23caf7311c77a86c3a20d58a0b596b6da705bd94` (`2026-11-10T09:47:50Z`), review-live `8794ab329bb60340fa690a2902cf995f0571721b` (`2026-11-20T13:17:05Z`), remediation-live `911e17d69371df48f7bfddb0d0d2ebf3923b0c26` (`2026-11-20T18:42:35Z`).
    - `TauCetiProject/TauCetiRoadmap`: `651d08225204b26a3ef0ce99599ae7c006dc734e` (`2026-11-10T09:24:21Z`).
    - `leanprover/hex-number-field`: `745b5710e01d31b4b50c7c0fded68bb077bcb8d1` (`2026-10-15T07:05:20Z`, still `HEAD`).
    - `ImperialCollegeLondon/FLT`: `a3210204ad8876e851e32f73dd97d882bf1ccd0a` (`2026-10-22T16:15:55Z`) & live `019805815d7da565ed1e9f427b6fbd0cbc9d00d3` (`2026-11-18T13:39:14Z`).
    - `CBirkbeck/chebotarev-density`: `c64095e6cc6483b401849c7fd9182d983d3bf261` (`2026-07-11T16:22:13Z`, still `HEAD`).
    - `facebookresearch/atlas-lean`: `18d1aa399b6ebaa8cd9c4a48795b43f6734c3785` (`2026-11-05T21:17:41Z`) & live `418d07e84342755e70938a3edc24dfecce4e8b6c` (`2026-11-20T20:11:05Z`).
    - `prove2me/formalpedia`: `acf1cadf94817574ae8d3e7431e847c0685314b6` (`2026-11-10T06:05:00Z`).
    - `isabelle-prover/mirror-afp-devel`: `4b076586fd221d5514e28428a35910db2e814e41` (`2026-11-08T10:55:12Z`) & live `523cdc72b5ae4a91c9ab8e1025d4a30b40472720` (`2026-11-18T22:41:30Z`).
    - `jrh13/hol-light`: pinned `2828953e4c104c885ed5388ba2ca8ff95e8fbf4f` (`2026-11-10T07:24:54Z`), live `1a0c0e6b182cd9e271946ba8d78f7942619f4acb` (`2026-11-19T18:11:10Z`), and **real `ANT/` merge commit `e7fbefdb1f374c42afb42f598fbdc9e949d995c5`** (`2026-11-06T22:28:05Z`, `+112608/-2753`, 122 files, `"Added a library of algebraic number theory in the new subdirectory"`). Fabricated v1 SHA `e7fbefdb1f81c36ab1a69e49e8a6b0d57d0c41e1` has **`0` hits** in v3.
    - `math-comp/math-comp`: `86649d987de8f0d5d2d36b328d656e8b19cdbd66` (`2026-11-10T09:37:24Z`).
    - `metamath/set.mm`: `ddbc7eeed4ea0255d2ea96df429465f914fc5636` (`2026-11-10T00:17:51Z`).
  - Note: `d5c86b51` (`L56`) appears solely when refuting `REPORT.md`'s claim about the nonexistent repo `xaver243/Chebotarev-Density` (verified HTTP 404).
- **Status:** **FIXED** *(all 23 cited SHAs resolve live; wrong commit-message string on `QNF@a458ae67` logged as non-blocking `NB4-v3`).*

---

### Finding 4 — `Thm 44 Cor. 3` (Conductor–Discriminant) falsely marked open (`BRIEF.md` #4 / v1 `B2`)

- **Verification Commands Run:**
  - Directly fetched `TauCeti/NumberTheory/ClassFieldTheory/Global/AdmissibleModulus/ConductorDiscriminant.lean` via `raw.githubusercontent.com` at pinned `23caf731`, `8794ab32`, and `911e17d6`; verified byte size, SHA-256, line count, code `sorry` count, and full theorem signatures.
  - Also verified all remaining 6 mathematical open main-text nodes (`Ch. 1` regular-prime FLT Case I; `Ch. 7` general abelian `Thm 44`, `Thm 44 Cor. 2`, `Thms 45–47`) against `TauCeti@23caf731` (`DirichletCharacter/Even.lean`, `LFunction/Cotangent.lean:L64`, `LFunctions/DedekindZeta/`), `TauCeti@911e17d6` (`Cyclotomic/DedekindZeta.lean:L210, L244`, `LFunctions/DedekindZeta/Cyclotomic.lean:L105`), and `mathlib4@7e4e7fce`.
- **First-Hand Verification Results:**
  - `ConductorDiscriminant.lean` is byte-identical across `23caf731`, `8794ab32`, and `911e17d6`: **`7,038` bytes**, SHA-256 `ddd3be968cc7332ccf1011c0a21cc50208697c419388c260d2a58d94418a808f`, **`128` lines**, **`0` code `sorry`s**.
  - **`L78`:** `TauCeti.ClassFieldTheory.multiplicity_relDiscr_eq_finsum_exponent_abelianConductor`
  - **`L104`:** `TauCeti.ClassFieldTheory.relDiscr_eq_finprod_finitePart_abelianConductor` proves:
    ```lean
    relDiscr (𝓞 K) (𝓞 L) =
      ∏ᶠ χ : Gal(L/K) →* Mˣ, (abelianConductor K (fixedField χ.ker)).finitePart
    ```
    for any finite abelian extension `L/K` of number fields (strictly generalizing Marcus's `K = ℚ` statement in `Thm 44 Cor. 3` / `Ex. 7.26–7.29`).
  - `DOSSIER-MARCUS-v3.md` consistently classifies `Thm 44 Cor. 3` / `Ex. 7.26–7.29` as **COVERED sorry-free** at `L16, L43, L54, L552, L617, L627, L663, L763, L769, L810, L844`, and accurately records `7` open main-text nodes (`6` mathematical: Ch. 1 `Lemma [1.L1]` + Case-1 FLT, Ch. 7 `Thm 44`, `Thm 44 Cor. 2`, `Thms 45–47`; plus `1` non-mathematical Appendix D lookup table `[D.D1]`).
  - Live-head drift on `TauCeti@911e17d6` (`Cyclotomic/DedekindZeta.lean` `270` lines: `L210` `dedekindZeta_eq_prod_LFunction_primitiveCharacter`, `L244` `dedekindZeta_residue_eq_prod_LFunction_one`; `LFunctions/DedekindZeta/Cyclotomic.lean` `310` lines: `L105` `dedekindZetaC_eq_prod_LFunction_primitiveCharacter`) is verified live and recorded cleanly as a drift note without silent re-pinning.
  - Verified `TauCeti@23caf731` `DirichletCharacter/Even.lean` (`144` lines) contains only `evenSubgroup` and cardinality lemmas, `LFunction/Cotangent.lean:L64` requires `(hχ : χ.Odd)`, and `LFunctions/DedekindZeta/` at `23caf731` contains only `Basic.lean`, `PartialZeta.lean`, `Quadratic.lean`, `UnitQuotient.lean` — confirming that general abelian `Thm 44`/`Cor. 2` and even-$\chi$ `Thms 45–47` are genuinely open at the pinned SHA.
- **Status:** **FIXED**

---

### Finding 5 — Six conflicting node censuses (`BRIEF.md` #5 / v1 `B3` / v2 `NB2'`, `NB4'`)

- **Verification Commands Run:**
  - Wrote an independent Python parser over `DOSSIER-MARCUS-v3.md` §1.1–§1.9 (`L87–462`) counting every listed `Definition`, `Theorem`, `† Fact`, `Lemma`, `Corollary`, and `[Flagged Theorem-in-Disguise #N]`, and verified every subtotal, running total, percentage, wave sum, and LOC range across §0, §1.0, §2.1, §3.1, §5.1, §5.3, and §5.4.
  - Grepped all `846` lines for all `22` stale v1 census strings and phantom Ch. 1 nodes.
- **First-Hand Verification Results:**
  - **Independent recount from §1.1–§1.9 (`L87–462`):**
    - Ch. 1: `2` Defs + `0` Thms + `1` Lemma (`L95`) + `0` Cors = **`3` main**, `+ 6` flagged ex. (`#1–#6`) = **`9` comb.**
    - Ch. 2: `11` Defs + `14` Thms (`1–13, 4'`) + `4` Lemmas + `14` Cors = **`43` main**, `+ 10` flagged ex. (`#7–#16`) = **`53` comb.**
    - Ch. 3: `10` Defs + `14` Thms (`14–27`) + `3` Lemmas + `9` Cors = **`36` main**, `+ 9` flagged ex. (`#17–#25`) = **`45` comb.**
    - Ch. 4: `7` Defs + `7` Thms (`28–34`) + `0` Lemmas + `5` Cors = **`19` main**, `+ 8` flagged ex. (`#26–#33`) = **`27` comb.**
    - Ch. 5: `9` Defs + `4` Thms (`35–38`) + `4` Lemmas + `6` Cors = **`23` main**, `+ 6` flagged ex. (`#34–#39`) = **`29` comb.**
    - Ch. 6: `7` Defs + `3` Thms (`39–41`) + `3` Lemmas + `1` Cor = **`14` main**, `+ 5` flagged ex. (`#40–#44`) = **`19` comb.**
    - Ch. 7: `9` Defs + `6` Thms (`42–47`) + `4` Lemmas + `5` Cors = **`24` main**, `+ 6` flagged ex. (`#45–#50`) = **`30` comb.**
    - **Ch. 1–7 Subtotal:** `55` Defs + `48` Thms + `19` Lemmas + `40` Cors = **`162` main** / **`212` comb.** (`50` flagged ex. of `270`).
    - App. A–D: `6` Defs + `7` Thms (`50–56`) + `2` Lemmas + `2` Cors = **`17` main** / **`17` comb.**
    - **Ch. 1–7 + App. A–D:** **`179` main** (`178` math + `[D.D1]`) / **`229` comb.**
    - Ch. 8: `6` Defs + `2` Thms (`48–49`) + `3` `†` Facts + `0` Lemmas + `1` Cor = **`12` main**, `+ 12` flagged ex. (`#51–#62`) = **`24` comb.**
    - **GRAND TOTAL:** `67` Defs + `57` Thms + `3` `†` + `21` Lemmas + `43` Cors = **`191` main** (`190` math + `[D.D1]`) + **`62` flagged ex.** (`#1`–`#62` exact bijection, of `303` exercises `32+48+40+38+48+15+49+33 = 303`) = **`253` combined**.
  - **Exact internal consistency across §0, §1.0, §2.1, §3.1, §5.1, §5.3, §5.4:**
    - Wave sums (§5.1): Main `96 + 42 + 33 + 8 + 12 = 191`; Combined `115 + 56 + 43 + 15 + 24 = 253`; Wave 1 `mathlib4` `16+40+34 = 90/96 = 93.8%`, All Lean 4 excl. `[D.D1]` `95/96 = 99.0%`.
    - Coverage fractions exact to 0.1%: `127/162 = 78.4%`, `143/179 = 79.9%`, `143/178 = 80.3%`, `145/191 = 75.9%`, `184/191 = 96.3%`, `184/190 = 96.8%`, `160/253 = 63.2%`, `231/253 = 91.3%`, `231/252 = 91.7%`.
    - Open combined sum: `7` open main + `15` open flagged ex. (`2+5+1+0+1+1+1+0+4`) = `22` (`253 - 22 = 231`).
    - Stale v1 census strings (`169/220`, `176/238`, `181/243`, `181/244`, `178/228`, `143/160/194`, `170/176`, `265 numbered`, `—Wait`, `1.D3`, `1.D4`, `1.P1`, `1.P2`): **`0` hits**.
  - **v2 `NB2'` (8 flagged-exercise cross-reference slips) & `NB4'` (LOC summary drift):**
    - All 8 `NB2'` exercise-tag/range slips (`L222–223, L613, L621, L649, L651, L652, L656, L659, L666, L686`) verified **FIXED** in v3.
    - All `NB4'` LOC summaries (`L19, L44, L813, L836, L844`) verified unified to §5.1's exact wave sums: `500+600+500+1100+400 = 3,100` to `800+900+700+1450+600 = 4,450` (`2,700–3,850` for Ch. 1–7); `mathlib4`-only `1500+4500+3000+2500 = 11,500` to `2000+6000+4200+3500 = 15,700` for Ch. 1–7 (`>26,500` with Wave 5 `>15,000`), midpoint ratio `3.60×`.
  - *(Note: `6` flagged exercises `#18, #19, #20, #22, #23, #28` are still absent from §3.2's mapping table even though 5 of them are counted in §3.1's combined totals; logged under `NB2-v3` below.)*
- **Status:** **FIXED**

---

### Additional Check — Novelty Claims & New v3 Claims (`2026-11-24` Live Re-Check)

- **GitHub Repository Search (`api.github.com/search/repositories`, `2026-11-24`):**
  - `"Marcus" "Number Fields" language:Lean` → **`0` repositories**.
  - `"Marcus" "Number Fields"` → **`2` TeX repositories** (`tildedave/marcus-solutions`, `diligentlystereotypedinvestment/marcus-number-fields`).
  - `Chebotarev language:Lean` → **`1` repository** (`CBirkbeck/chebotarev-density`, 6 code `sorry`s).
- **Palomar Registry (`https://data.palomar-registry.org/api/v1/results`, live rev `1177`, `1,338` results across `1,017` projects on `2026-11-24`):** `?q=Marcus` → **`0` entries**; `?q=Chebotarev` → **`0` entries**.
- **New v3 claims (`L19` tidy-up note, `L500` PR `#45809`, `L44/L813/L836/L844` LOC unification, `L52/L55` proof spans, `L6` v2 review SHA-256):** All verified live (`0` new false claims introduced by the v3 tidy pass).

---

## §2. Assessment of Usability as Pin-Manifest Input

**Usable as pin-manifest input? YES, with minor precautions (`NB1-v3`–`NB3-v3`).**

Every pinned repository URL, commit SHA, file path, and Lean 4 declaration in `DOSSIER-MARCUS-v3.md` resolves cleanly at the `2026-11-10` pins (`233/233` files HTTP 200, `23/23` SHAs HTTP 200, `221/221` declarations exist, `0` code `sorry`s on credited theorems), and all 10 wrong Mathlib4 namespace prefixes from v2 (`NB1'`) are fixed. A formalization lane consuming `DOSSIER-MARCUS-v3.md` to author a frozen pin manifest should take note of three practical points discovered in this audit:

1. **Do not assume `TauCeti@23caf731` already proves ideal principalization in `H(K)` (`NB1-v3`):** `RayClassField.lean` proves `hilbertClassField` existence, Artin isomorphism, unramifiedness, and splitting iff principal, while `Global/PrincipalIdeal.lean` and `ClassFields/HilbertTower.lean` prove only the idelic transfer step. For Marcus `Ch. 5 Thm 35 Cor. 2`, use Marcus's elementary $h$-th-root construction (~30 LOC) rather than `hilbertClassField`; for `Ch. 8 † Fact 1`, either scope the pin to Hilbert class field existence + Artin isomorphism + splitting law (excluding Furtwängler ideal capitulation) or check whether a newer `TauCeti` commit has completed ideal principalization.
2. **Qualify the remaining short/partially-qualified identifiers when writing Lean `#check` pins (`NB3-v3`):** Specifically fix `IsPrimitive.norm_gaussSum` → `DirichletCharacter.IsPrimitive.norm_gaussSum` and `IsPrimitive.sum_inv_mul_pi_mul_cot` → `DirichletCharacter.IsPrimitive.sum_inv_mul_pi_mul_cot`, note `logEmbeddingEquiv` has type `≃ₗ[ℤ]` (not `≃+`), and expand unqualified shorthand names from §3.2 using the exact file-verified namespaces (e.g., `IsCyclotomicExtension.Rat.{isIntegralClosure_adjoin_singleton*, inertiaDeg_eq, ramificationIdx_eq}`, `NumberField.mixedEmbedding.fundamentalCone.volume_normLeOne`, `NumberField.Set.HasDirichletDensity`, `NumberField.Units.regulator`, `DirichletCharacter.{conductor, IsPrimitive, gaussSum_mul_gaussSum_inv_eq_card_of_isPrimitive, two_mul_LFunction_one_eq_sum_mul_cot, gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli}`, `IsDedekindDomain.HeightOneSpectrum.multiplicity_differentIdeal_*`, `Ideal.{ncard_primesOver_sup_eq_finrank_iff, ncard_primesOver_normalClosure_eq_finrank_iff, isUnramifiedIn_sup_iff, isUnramifiedIn_normalClosure_iff}`, `TauCeti.NumberField.factorizationType_eq_cycleType_isArithFrobAt`, `TauCeti.ClassFieldTheory.{hilbertClassField, hilbertClassArtinEquiv, narrowHilbertClassField, narrowHilbertClassArtinEquiv, rayClassField, rayClassArtinEquiv, isAdmissibleModulus_iff_le_rayClassField, orderOf_idealClass_eq_inertiaDeg, ncard_primesOver_hilbertClassField_eq_finrank_iff, nonempty_algEquiv_hilbertClassField_sqrt_neg_five}`, `CommGroup.twoRank` / `NarrowClassGroup.twoRank`).
3. **Budget thin adapter proofs for `Thm 12`, `Thm 13`, `Thm 30`, and `Thm 43 Cor. 2`, and add §3.2 pins for `#18, #19, #22, #23, #28` (`NB2-v3`):** All sit directly atop verified Mathlib/TauCeti theorems (within Wave 1–3's existing adapter LOC budget), and `Cyclotomic/Ideal.lean:L398–419` / `TauCeti/.../Cyclotomic/Splitting.lean` + `Chebotarev/Density/SplittingType.lean:L99` provide stronger direct pins for `Thm 26` and `#47` than the narrower declarations listed in §3.2.

---

## §3. Blocking & Non-Blocking Findings

### Blocking Findings

**None.** Every blocking defect from v1/v2 (`BRIEF.md` findings 1–5) and every v2 review finding (`NB1'`–`NB4'`) is fixed and verified first-hand against live pinned sources.

### Non-Blocking Findings

1. **`[NB1-v3]` Principal Ideal Theorem / ideal principalization overclaimed at pinned `TauCeti@23caf731` (`L445, L615, L657, L666`):**
   - **Claim in v3:** `L615` and `L657` credit `TauCeti/NumberTheory/ClassFieldTheory/ClassFields/RayClassField.lean` (`hilbertClassField`) for `Ch. 5 Thm 35 Cor. 2` (*"there is a finite extension $L \supset K$ with number ring $S$ in which every ideal of $R$ becomes principal"*), and `L445` includes *"and Principal Ideal Theorem"* inside `Ch. 8 † Fact 1`, which `L621` & `L666` mark 100% covered by `RayClassField.lean` and `Splitting.lean`.
   - **Live Evidence (`TauCeti@23caf731`):** `RayClassField.lean` (`411` lines) and `Splitting.lean` (`119` lines) prove existence/uniqueness of `hilbertClassField`, `hilbertClassArtinEquiv`, `finrank_hilbertClassField`, unramifiedness, and `ncard_primesOver_hilbertClassField_eq_finrank_iff` (splitting iff principal), with zero ideal-principalization theorem. `TauCeti/NumberTheory/ClassFieldTheory/Global/PrincipalIdeal.lean` (`L24–27`) and `ClassFields/HilbertTower.lean` (`L24–25`) explicitly state they establish only the idelic transfer step (`ideleClassExtension_mem_range_ideleClassNormMap_of_unramified`) and do **not** yet assert that $H(H(K))/K$ is Galois or that ideals principalize in $H(K)$ (and `TauCetiRoadmap` still holds `ClassFieldTheory` in `TauCetiRoadmap/ClassFieldTheory/README.md`, not `Completed/`).
   - **Impact:** Non-blocking — `Ch. 5 Thm 35 Cor. 2` has a ~30-line elementary proof (Marcus's own proof adjoining $h$-th roots of ideal-power generators), and the rest of `Ch. 8 † Fact 1` is genuinely proved sorry-free; however, a pin-manifest lane must not expect a pre-existing ideal-principalization theorem in `RayClassField.lean@23caf731`.

2. **`[NB2-v3]` Statement-scope imprecision on 5 covered §3.2 rows (`L645, L646, L652, L654, L662`) and 6 flagged exercises omitted from §3.2 (`#18, #19, #20, #22, #23, #28`):**
   - **`L652` (`Thm 26`, general cyclotomic splitting):** Cites only the prime-power lemmas `ncard_primesOver_of_prime_pow`, `inertiaDeg_eq_of_prime_pow`, `ramificationIdx_eq_of_prime_pow` (`Cyclotomic/Ideal.lean:L136, 158, 163`), omitting the general $n = p^{k+1} m$ theorems `inertiaDegIn_eq`, `ramificationIdxIn_eq`, `inertiaDeg_eq`, `ramificationIdx_eq` in the **same file** (`L398–419`, plus `*_of_not_dvd` `L294–335`) and `TauCeti/NumberTheory/NumberField/Cyclotomic/Splitting.lean` (`L81–163`).
   - **`L645` (`Thm 13` triangular integral basis), `L646` (`Thm 12` general $T \subset \frac{1}{d} RS$), `L654` (`Thm 30` $d$-th power residue splitting in $F_d \subset \mathbb{Q}[\omega_p]$), and `L662` (`Thm 43 Cor. 2` Bauer's characterization theorem):** The cited declarations directly prove the adjacent results (`Thm 9` / `[2.D8]`, coprime-discriminant `Thm 12 Cor. 1`, Quadratic Reciprocity `Thm 30 Cor.`, splits-completely density `Thm 43 Cor. 1`), leaving these four specific Marcus statements as short (~25–100 LOC) adapter proofs rather than direct 1-to-1 theorem pins. (Also, for `#47` Frobenius cycle-type density at `L662`, `TauCeti/NumberTheory/Chebotarev/Density/SplittingType.lean:L99` `hasDirichletDensity_setOf_map_inertiaDeg_eq` is a direct theorem pin.)
   - **Omitted exercises in §3.2 (`L639–666`):** Only `56 / 62` `#N` exercise tags appear in §3.2; `#18` (`Ex. 3.14–3.15`), `#19` (`Ex. 3.20–3.21`), `#20` (`Ex. 3.26`, `OPEN` in §3.1), `#22` (`Ex. 3.30`), `#23` (`Ex. 3.31–3.32`), and `#28` (`Ex. 4.15`) are missing from §3.2 even though `#18, #19, #22, #23, #28` are counted as covered in §3.1's combined totals (`Ch. 3: 44/45`, `Ch. 4: 27/27`).

3. **`[NB3-v3]` Minor Lean 4 pin-manifest qualification & type-transcription slips (`L554, L663, L726, L765, L766`):**
   - `TauCeti/NumberTheory/DirichletCharacter/GaussSum.lean:L94`: v3 writes `IsPrimitive.norm_gaussSum` (`L554, L663, L765`); full Lean 4 name is **`DirichletCharacter.IsPrimitive.norm_gaussSum`**.
   - `TauCeti/NumberTheory/DirichletCharacter/LValues.lean:L134`: v3 writes `IsPrimitive.sum_inv_mul_pi_mul_cot` (`L554, L766`); full Lean 4 name is **`DirichletCharacter.IsPrimitive.sum_inv_mul_pi_mul_cot`**.
   - `Mathlib/NumberTheory/NumberField/Units/DirichletTheorem.lean:L416`: v3 (`L726`) transcribes `NumberField.Units.logEmbeddingEquiv`'s type as `Additive ((𝓞 K)ˣ ⧸ torsion K) ≃+ unitLattice K`; live Lean 4 type is `Additive ((𝓞 K)ˣ ⧸ (torsion K)) ≃ₗ[ℤ] (unitLattice K)`.

4. **`[NB4-v3]` Minor metadata & stale v2 editorial references (`L14, L515, L635`):**
   - `L515`: attributes commit subject `chore: record zenodo doi` to `WangFrankie/QuadraticNumberFields` @ `a458ae67e9a10e91355afaebfdd55ecbceebc4bc`; live GitHub API confirms the commit subject of `a458ae67` (`2026-10-30T16:14:50Z`) is `'feat: generalize quadratic matrix centralizers and split GL2 normalization (#81)'` (the Zenodo DOI `10.5281/zenodo.21091163` is verified in `README.md`).
   - `L14` still reads *"This v2 dossier resolves..."* and `L14, L635` still link `FIX-MARCUS-DOSSIER-REPORT.md` instead of `FIX-MARCUS-DOSSIER-REPORT-v2.md`.

---

## §4. Verdict

**VERDICT: PASS WITH ISSUES**

REVIEW-MARCUS-V3_DONE
