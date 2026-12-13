# DONE — marcus-x59-neon

Lane: `marcus-x59-neon` (formalize-everything FE #154), book: Daniel A. Marcus,
*Number Fields* (2nd ed., Springer Universitext, 2018).
Base: `origin/main` at `008385f7` (after PR #163, 251/253).
Toolchain (pin freeze verified — `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`
unchanged vs `origin/main`):
- Lean `leanprover/lean4:v4.36.0-rc2`
- TauCeti `23caf7311c77a86c3a20d58a0b596b6da705bd94`
- Mathlib lock `1b1ccf4b088b32fa3f23f2de1127433254a181e1e`

## Summary Verdict

- **Task 1 (`X59`): CLOSED (`covered`, `delta: representation`).** Every mathematical
  node of Marcus (190 / 190 mathematical main-text nodes and 62 / 62 exercise clusters)
  is now formalized and audited.
- **Task 2 (`D.D1`): OPEN (unchanged).** No legitimately obtained printed copy of
  Appendix D (*Two Pages of Primes*, pp. 195–196) exists in the repo; no prime table
  entries were fabricated.
- **Task 3 (clean-slate build & paper freshness): PARTIAL — clean-slate build, audit,
  reports, and `preprint/generated/*.tex` are FRESH at 252 / 253; `preprint/paper.pdf`
  recompilation is BLOCKED on `dominic` by missing Tectonic / LaTeX2e** (no installs
  permitted). See **Paper PDF Status** below.

## Final Coverage vs 253

| Metric | Count |
|---|---:|
| **Total covered** | **252 / 253** |
| Main-text nodes covered | 190 / 191 (190 / 190 mathematical main-text nodes) |
| Exercise clusters covered | **62 / 62** |
| Partial | **0** |
| Open | **1** (`D.D1` only) |
| Pending / Unverified | **0 / 0** |
| Deltas (covered) | `90 equal / 73 stronger / 89 representation` |

Chapters 1–8 and Appendices A–C are 100% covered. Only Appendix D (`D.D1`) remains open.

## Task 1 Evidence — `X59` (Cubic Criteria for $p = x^2 + 27y^2$ and $p = x^2 + 31y^2$)

Two new modules added under `books/marcus-number-fields/Marcus/Ch8/`:

1. **`Marcus/Ch8/HilbertCubic31.lean`** (commit `595f335`):
   - **`Marcus.X59.hilbert_cubic31`**: For any splitting field $L$ of $f_{31}(X) = X^3 + X + 1$
     over $\mathbb{Q}$, non-Galois cubic $E = \mathbb{Q}(\theta)$, and quadratic subfield
     $K \subset L$:
     - $\neg \mathrm{IsGalois}\ \mathbb{Q}\ E$, $\mathrm{discr}(E) = -31$,
       $\mathrm{Gal}(L/\mathbb{Q}) \simeq D_6$ (`DihedralGroup 3`);
     - $\mathrm{discr}(K) = -31$, $\mathrm{classNumber}(K) = 3$ (Minkowski bound $< 4$,
       non-principal prime $P_2$ of norm $2$, no ideal of norm $3$, lower bound
       $3 \le h_K$ from unramified degree-3 abelian $L/K$ via `rayClassArtinMap_surjective`);
     - $[L : K] = 3$, $\mathrm{IsAbelianGalois}\ K\ L$, $\mathrm{abelianConductor}\ K\ L = 1$
       (unramified away from $31$ via Bezout identity
       $(-18X + 27)(X^3 + X + 1) + (6X^2 - 9X + 4)(3X^2 + 1) = 31$, and unramified above
       $31$ via prime $\mathfrak{p} = \ker(\mathcal{O}_E \to \mathbb{Z}/31\mathbb{Z},\ \theta \mapsto 3)$
       with $f'(3) = 28 \not\equiv 0 \pmod{31}$);
     - $\forall \iota : L \to_{\mathrm{alg}[K]} \mathrm{SeparableClosure}\ K,\ \iota.\mathrm{fieldRange} = \mathrm{hilbertClassField}\ K$.

2. **`Marcus/Ch8/CubicCriteria.lean`** (commit `a4bef8a`):
   - General splitting-field criterion (`ncard_primesOver_splittingField_eq_finrank_iff`):
     for monic $f \in \mathbb{Z}[X]$ separable over $\mathbb{Q}$ with splitting field $L$
     and prime $p$ where $f \bmod p$ is separable, $p$ splits completely in $L$ iff
     $f \bmod p$ splits over $\mathbb{Z}/p\mathbb{Z}$.
   - **`Marcus.X59.twenty_seven_splitting`** & **`Marcus.X59.twenty_seven`**:
     via `Marcus.X61.dihedral_cbrt2` identifying $L = \mathbb{Q}(\sqrt[3]{2}, \omega)$ as
     `ringClassField (intAddMulOrder K 6)` for $K = \mathbb{Q}(\omega)$ and TauCeti's
     `ncard_primesOver_ringClassField_eq_finrank_iff`, for **every** prime $p$:
     $$(\exists x, y \in \mathbb{Z},\ p = x^2 + 27y^2) \iff p \equiv 1 \pmod{3} \wedge \exists c \in \mathbb{F}_p,\ c^3 = 2,$$
     and both are equivalent to complete splitting of $p$ in $L$ (`#(primesOver (𝓞 L)) = 6`).
   - **`Marcus.X59.thirty_one_splitting`** & **`Marcus.X59.thirty_one`**:
     via `Marcus.X59.hilbert_cubic31`, TauCeti's `ncard_primesOver_hilbertClassField_eq_finrank_iff`,
     and the parity observation that every odd prime norm $p = a^2 + ab + 8b^2$ in
     $\mathcal{O}_{\mathbb{Q}(\sqrt{-31})}$ forces $2 \mid b$ (giving $p = (a + b/2)^2 + 31(b/2)^2$),
     for **every** prime $p \ne 31$:
     $$(\exists x, y \in \mathbb{Z},\ p = x^2 + 31y^2) \iff \mathrm{IsSquare}(-31 : \mathbb{F}_p) \wedge \exists c \in \mathbb{F}_p,\ c^3 + c + 1 = 0,$$
     and both are equivalent to complete splitting of $p$ in $L$ (`#(primesOver (𝓞 L)) = 6`).
   - **`Marcus.X59`**: combines `X59.twenty_seven`, `X59.thirty_one`, and the equivalent
     Legendre-symbol form `legendreSym p (-31) = 1 ∧ ∃ c : ZMod p, c ^ 3 + c + 1 = 0`
     for all odd primes $p \ne 31$.

- **Statement fidelity (`fidelity/ch8.json`):** `delta: "representation"`, explicitly
  documenting that dossier v3 records only the cluster title (*Cubic Criteria for
  $p = x^2 + 27y^2$ and $p = x^2 + 31y^2$*, Ex. 8.22–8.26, pp. 174–175) without verbatim
  exercise text, printed pp. 174–175 were outside the authorized preview, class fields
  are stated presentation-independently via `SeparableClosure K` (convention G1), and
  complete splitting is represented by `#(primesOver (𝓞 L)) = 6`.

## Task 2 Status — `D.D1`

- Remains `open` in `books/marcus-number-fields/fidelity/app.json` and `QUEUE.md`.
- Exact gap: Appendix D (*Two Pages of Primes*, pp. 195–196) is not transcribed in the
  dossier and no legitimate printed copy is available in the repository. No table entries
  were fabricated.

## Build, Audit, Sorry Count, and Axiom Verification

- **Clean-slate build (`tools/clean_build.py` → `audit/build.json`):**
  - Built commit: `6c2eff24ec29bbbc1aabaea57455c338b91a0971` (`on_origin: true`,
    `fresh_checkout: true`, `seeded_from_local_sources: true`, `--batch 4`).
  - **Exit code: `0`**
  - **Jobs:** `22097`
  - **Compiled Marcus modules:** `92` (91 modules under `Marcus/` + `Marcus.lean` root)
  - **Build errors:** `0`
  - **Forbidden-token hits:** `0`
- **Sorry / admit / native_decide count:** **0** across all 91 modules
  (`tools/audit.py`: `91 modules; 507 node declarations audited; 0 problems; 0 forbidden-token hits`).
- **Fidelity check (`tools/check_fidelity.py --complete`):** `253 records checked, 0 errors`.
- **Explicit `#print axioms` on all six `Marcus.X59*` declarations:**
  - `Marcus.X59`: `[propext, Classical.choice, Quot.sound]`
  - `Marcus.X59.twenty_seven`: `[propext, Classical.choice, Quot.sound]`
  - `Marcus.X59.twenty_seven_splitting`: `[propext, Classical.choice, Quot.sound]`
  - `Marcus.X59.thirty_one`: `[propext, Classical.choice, Quot.sound]`
  - `Marcus.X59.thirty_one_splitting`: `[propext, Classical.choice, Quot.sound]`
  - `Marcus.X59.hilbert_cubic31`: `[propext, Classical.choice, Quot.sound]`
  - All 507 audited node declarations in `audit/audit.json` lie strictly within
    `{propext, Classical.choice, Quot.sound}`.
- **Linter warnings:** `0` in both new modules (`HilbertCubic31.lean`, `CubicCriteria.lean`).
- **Disk guard:** `/` remained at `120G` free (`45%` used) before, during, and after all builds
  (well above the 105 GB alarm / 100 GB floor); `/mnt/HC_Volume_107098187` at `547G` free.

## Paper PDF Status & TeX Engine Verification

- **Generated LaTeX sources (`preprint/generated/*.tex`):** **FRESH at 252 / 253** via
  `python3 -I tools/paper.py` (with `"∜": r"{}^{4}\!\surd"` added to `MATH` in
  `tools/paper.py` for `X61`'s `ch8.json` entry).
  - `preprint/generated/fingerprint.txt`:
    **`d0df0651d6d141fac3ab69b8120a211ed8f61a3af33222add06826f3d28011a2`**
  - `preprint/generated/build.tex`: `exit_code = 0`, `commit = 6c2eff24ec29`,
    `jobs = 22097`, `modules = 92`, `forbidden = 0`.
  - `preprint/generated/macros.tex`: `NTotal = 253`, `NCovered = 252`, `NPartial = 0`,
    `NOpen = 1`, `NMainCovered = 190`, `NMathMainCovered = 190`, `NExCovered = 62`,
    `NModules = 91`, `NDecls = 507`.
- **`preprint/paper.pdf`: STALE (247 / 253, NOT falsely claimed fresh).**
  - Current SHA-256 of `books/marcus-number-fields/preprint/paper.pdf`:
    **`cc843c020ef35ac32debd2db653f31545c8d715cd5ce9d34a8f8422e60c91842`** (unchanged from
    commit `0eeaa789`).
  - `PROGRESS.md` honestly reports Deliverable 4 as `stale: preprint/paper.pdf does not reflect the current records/audit`.
- **Exact TeX engine check on `dominic` (read-only; no installs performed per standing rules):**
  - `tectonic`: not present on PATH, in `~/.cache/codex-runtimes/...`, `/root/.local`,
    `/root/.cargo`, `/usr`, `/opt`, `/home`, `/var`, `/snap`, `/mnt/HC_Volume_107098187`,
    or any local Docker image.
  - `pdflatex` / `xelatex` / `lualatex` / `latexmk`: not installed.
  - Installed TeX packages (`dpkg -l`): `texlive-base 2025.20260124-1` and
    `texlive-binaries 2025.20250727.75242+ds-5build1` provide plain TeX engines only
    (`tex`, `pdftex`, `xetex`, `luatex`). `kpsewhich` confirmed `latex.ltx`,
    `article.cls`, `geometry.sty`, `booktabs.sty`, `amsmath.sty`, and `hyperref.sty`
    are all **MISSING** (only `lmodern.sty` is present). Dry-running `pdftex` on
    `paper.tex` fails immediately on undefined LaTeX control sequences (`\documentclass`,
    `\texttt`, etc.).
  - **Resolution to produce fresh `paper.pdf`:** check out branch `marcus-x59-neon` on a
    host with Tectonic or LaTeX2e (such as the Mac where `0eeaa789` built `paper.pdf`
    using Tectonic 0.17.0) and run `python3 -I tools/paper.py --pdf` inside
    `books/marcus-number-fields/`, then `python3 -I tools/report.py` so `PROGRESS.md`
    marks Deliverable 4 built.

## Branch & PR

- **Branch:** `marcus-x59-neon`
  - `595f335` — `Marcus/Ch8/HilbertCubic31.lean` (`Marcus.X59.hilbert_cubic31`)
  - `a4bef8a` — `Marcus/Ch8/CubicCriteria.lean` (`Marcus.X59`, `twenty_seven*`, `thirty_one*`)
  - `6c2eff2` — `Marcus.lean`, `fidelity/ch8.json`, `audit/{audit,coverage}.json`,
    `FIDELITY.md`, `PROGRESS.md`, `QUEUE.md`, `tools/generated/Audit.lean`, `tools/paper.py`
    (clean-slate built commit)
  - `b668cf9` — `audit/build.json`, `PROGRESS.md`, `preprint/generated/*`, `CATALOGUE.md`
  - Head commit: this `DONE-marcus-x59-neon.md` commit (see PR #164 / `git rev-parse HEAD`)
- **Draft PR:** **#164** — `https://github.com/derekblair/formalize-everything/pull/164`
  (draft; not merged or self-reviewed).
