# DONE — marcus-tail-neon

Lane: `marcus-tail-neon` (formalize-everything FE #154), book: Daniel A. Marcus,
*Number Fields* (2nd ed., Springer Universitext, 2018).
Branch: `marcus-tail-neon` (branched cleanly off `origin/marcus-tail` at `b383b6e6`, PR #162).
Toolchain: pinned `leanprover/lean4:v4.36.0-rc2`; TauCeti
`23caf7311c77a86c3a20d58a0b596b6da705bd94`; Mathlib lock
`1b1ccf4b088b32fa3f23f2de1127433254a81e1e`. **No pins were changed** (`lakefile.toml`,
`lake-manifest.json`, and `lean-toolchain` are untouched).

## Verdict

* **`X61` — CLOSED (`status: "covered"`, `delta: "representation"`).**
  The cyclotomic, quadratic, non-Galois, and dihedral ray class field and conductor
  computations for Ex. 8.28–8.31 are formalized across four new Lean modules on top of
  `Marcus.Ch8.ClassFields`, with zero `sorry`/forbidden tokens and standard axioms only.
* **`D.D1` — OPEN (exact remaining non-mathematical gap).**
  Appendix D (*Two Pages of Primes*, pp. 195–196) is a printed reference table. No
  legitimately obtained printed copy is available in the repository or via the authorized
  publisher preview (`audit/source-check.json`); no table entries were fabricated.
* **Base discrepancy transparency note (`X59`).**
  Although the lane brief noted PR #162 (`b383b6e6`) as having closed `X50/X55/X59/X60`,
  inspecting `b383b6e6` showed that `X59` was still `open` in `fidelity/ch8.json` at base
  `b383b6e6` (base coverage `250 / 253`: 250 covered, 1 partial `X61`, 2 open `X59`, `D.D1`).
  This lane stayed strictly scoped to `X61` and left `X59` untouched so as not to collide
  with in-flight work on PR #162.
* **Final coverage vs 253:**
  * On `marcus-tail-neon`: **251 / 253** covered (main text **190 / 191**, flagged exercises
    **61 / 62**; **0 partial**; **2 open**: `X59` inherited from base `b383b6e6` and `D.D1`).
  * Combined with PR #162 once `X59` is closed: **252 / 253** covered, leaving only the
    non-mathematical printed table `D.D1`.
  * **Coordinator note:** Since `marcus-tail-neon` sits cleanly atop `origin/marcus-tail`
    (`b383b6e6`) with zero edits to `X59`, the coordinator may fast-forward PR #162 onto
    `marcus-tail-neon` (if `marcus-tail` has not advanced) or merge/rebase `marcus-tail-neon`
    cleanly onto PR #162.

## `X61` Evidence

All seven headline theorems declared for `X61` in `books/marcus-number-fields/fidelity/ch8.json`:

1. **`Marcus.X61`** (`Marcus/Ch8/ClassFields.lean`, pre-existing):
   Over `ℚ`, for `n ≥ 1`, `RayClassGroup ((n)·∞) ≃* (ZMod n)ˣ`, `ℚ(ζ_n)` is the ray class
   field of `(n)·∞`, and for `n > 2` with `n ≢ 2 (mod 4)`, `abelianConductor ℚ ℚ(ζ_n) = (n)·∞`.
2. **`Marcus.X61.prime_degree_conductor`** (`Marcus/Ch8/Conductors.lean`, commit `b578de4`):
   For any abelian extension `L/K` of prime degree `p`,
   `relDiscr (𝓞 K) (𝓞 L) = (abelianConductor K L).finitePart ^ (p - 1)`.
3. **`Marcus.X61.quadratic_conductor`** (`Marcus/Ch8/Conductors.lean`, commit `b578de4`):
   For any quadratic number field `K/ℚ`, `abelianConductor ℚ K` has finite part `(|discr K|)`
   and infinite part `∅` (real) or `{∞}` (imaginary), and `K` embeds into `ℚ(ζ_n)` iff
   `|discr K| ∣ n`.
4. **`Marcus.X61.real_cyclotomic`** (`Marcus/Ch8/Conductors.lean`, commit `b578de4`):
   For `n ≥ 3`, the maximal real subfield `ℚ(ζ_n)⁺` is the ray class field for the finite
   modulus `(n)` (no infinite place), with exact conductor `(n)` whenever `n ≢ 2 (mod 4)`.
5. **`Marcus.X61.dihedral_cubic23`** (`Marcus/Ch8/DihedralCubic23.lean`, commit `8992b0c`):
   For a splitting field `L` of `X³ - X² + 1` over `ℚ` with non-Galois cubic subfield
   `E = ℚ(θ)` and quadratic subfield `K = ℚ(√-23)`:
   * `¬ IsGalois ℚ E`, `discr E = -23`, `Nonempty (Gal(L/ℚ) ≃* DihedralGroup 3)`.
   * Non-Galois norm surjectivity: `(ideleClassNormMap ℚ E).range = ⊤`,
     `abelianConductor ℚ E = Modulus.one ℚ`, and norm limitation
     `abelianConductor ℚ L = ratModulus 23 _`.
   * Over `K`: `discr K = -23`, `classNumber K = 3`, `[L : K] = 3`, `IsAbelianGalois K L`,
     everywhere unramified `abelianConductor K L = Modulus.one K`, and
     `∀ ι : L →ₐ[K] SeparableClosure K, ι.fieldRange = hilbertClassField K`.
6. **`Marcus.X61.dihedral_cbrt2`** (`Marcus/Ch8/DihedralCbrt2.lean`, commit `0ceed27`):
   For a splitting field `L` of `X³ - 2` over `ℚ` with non-Galois cubic subfield `E = ℚ(∛2)`
   and quadratic subfield `K = ℚ(√-3)`:
   * `¬ IsGalois ℚ E`, `discr E = -108`, `Nonempty (Gal(L/ℚ) ≃* DihedralGroup 3)`.
   * Non-Galois norm surjectivity: `(ideleClassNormMap ℚ E).range = ⊤`,
     `abelianConductor ℚ E = Modulus.one ℚ`, and `abelianConductor ℚ L = ratModulus 3 _`.
   * Over `K`: `discr K = -3`, `classNumber K = 1`, `[L : K] = 3`, `IsAbelianGalois K L`,
     exact relative conductor `abelianConductor K L = (6)` (proved via two integral generators
     of `L/E` bounding `absNorm 𝔇_{L/E} ∣ gcd(27, 192) = 3` and trivial ray class groups at
     `(3)` and `(2)·𝔭₃`), `Nat.card (RayClassGroup (6)) = 3`, and
     `∀ ι, ι.fieldRange = rayClassField (6) ∧ ι.fieldRange = ringClassField (ℤ + 6 𝓞_K)`.
7. **`Marcus.X61.dihedral_fourthrt2`** (`Marcus/Ch8/DihedralFourthrt2.lean`, commit `041433f`):
   For a splitting field `L` of `X⁴ - 2` over `ℚ` with tower `ℚ ⊆ K = ℚ(i) ⊆ M = ℚ(ζ₈) ⊆ L`
   and non-Galois quartic subfield `E = ℚ(∜2)`:
   * `¬ IsGalois ℚ E`, `discr E = -2048`, `Nonempty (Gal(L/ℚ) ≃* DihedralGroup 4)`.
   * Norm limitation over `ℚ`: `(ideleClassNormMap ℚ L).range = raySubgroup ((8)·∞)` and
     `abelianConductor ℚ L = (8)·∞`.
   * Over `K = ℚ(i)` (`discr K = -4`, `classNumber K = 1`):
     * `M = ℚ(ζ₈)` has `[M : K] = 2`, `IsAbelianGalois K M`, exact conductor `(4)`,
       `Nat.card (RayClassGroup (4)) = 2`, and `∀ ι, ι.fieldRange = rayClassField (4)`.
     * `L = ℚ(∜2, i)` has `[L : K] = 4`, `IsAbelianGalois K L`, `IsCyclic Gal(L/K)`, exact
       conductor `(8) = (1 + i)⁶` (lower bound `k ≥ 6` from exponent `2` of
       `RayClassGroup ((1 + i)⁵)`; upper bound `k ≤ 6` from the integral generator
       `γ = ((1 + i)/θ² - 1)/θ` over `E` giving `absNorm 𝔇_{L/E} ∣ 4` and the cyclic-quartic
       conductor–discriminant formula `relDiscr = 𝔣(M/K) · 𝔣(L/K)²`),
       `Nat.card (RayClassGroup (8)) = 8`, and `L` sits strictly inside `rayClassField (8)`
       with index `2` (`ι.fieldRange < rayClassField (8)` and
       `finrank K (rayClassField (8)) = 2 * finrank K ι.fieldRange`).

### Statement Fidelity & Delta Note

`X61` is recorded with `delta: "representation"` in `books/marcus-number-fields/fidelity/ch8.json`:
* The dossier (v3) records Ex. 8.28–8.31 only by the cluster title (*Ray Class Field Examples
  and Conductor Computations for Non-Galois / Dihedral Extensions*, pp. 175–176) without
  verbatim problem statements, and printed pp. 175–176 were outside the authorized preview
  (see `books/marcus-number-fields/audit/source-check.json` and `DONE-marcus-hardtail.md`).
  No unofficial full-text copy was opened or used.
* All class-field theorems are stated presentation-independently via embeddings into
  `SeparableClosure K` (convention G1), and the `delta_note` explicitly recommends
  cross-checking against printed pp. 175–176 if an authorized copy is later inspected.

## `D.D1` Status

`D.D1` (*Printed Reference Tables — Two Pages of Primes*, Appendix D, pp. 195–196) remains
`status: "open"`, `delta: "none"` in `books/marcus-number-fields/fidelity/app.json` (unchanged).
Per `audit/source-check.json`, neither the dossier nor the authorized publisher preview
provides the printed table's entries or range, so no faithful Lean statement can be written
and no entries were fabricated.

## Verification

Verified Lean + fidelity + audit + report commit:
**`2fdc9cbe8a8be19274dc0caee26c9ad337983475`** (this `DONE-marcus-tail-neon.md` is committed
directly on top).

* **Full project build (`scripts/lake.sh build`):** **exit 0** (22,089 jobs, 89 Marcus source
  modules, zero linter warnings in the four new modules).
* **Audit (`python3 -I tools/audit.py`):** **exit 0** — `89 modules; 501 node declarations audited; 0 problems; 0 forbidden-token hits`.
* **Fidelity check (`python3 -I tools/check_fidelity.py --complete`):** **exit 0** — `253 records checked, 0 errors`.
* **Report regeneration (`python3 -I tools/report.py`):** **exit 0** — `covered 251 / 253; partial 0; open 2; pending 0; unverified 0`.
* **Sorry / forbidden-token count:** **0** (`tools/audit.py` reports 0 across all 89 modules;
  direct `grep` across `Conductors.lean`, `DihedralCubic23.lean`, `DihedralCbrt2.lean`, and
  `DihedralFourthrt2.lean` returns 0 matches).
* **Axiom check (`#print axioms` on every `Marcus.X61*` theorem):** **PASS** — every theorem
  depends strictly on `[propext, Classical.choice, Quot.sound]`:
  * `Marcus.X61`: `[propext, Classical.choice, Quot.sound]`
  * `Marcus.X61.prime_degree_conductor`: `[propext, Classical.choice, Quot.sound]`
  * `Marcus.X61.quadratic_conductor`: `[propext, Classical.choice, Quot.sound]`
  * `Marcus.X61.real_cyclotomic`: `[propext, Classical.choice, Quot.sound]`
  * `Marcus.X61.dihedral_cubic23`: `[propext, Classical.choice, Quot.sound]`
  * `Marcus.X61.dihedral_cbrt2`: `[propext, Classical.choice, Quot.sound]`
  * `Marcus.X61.dihedral_fourthrt2`: `[propext, Classical.choice, Quot.sound]`
* **Disk guard:** `df -h /` held steady at **120 GB free** (45% used, floor 100 GB, alarm
  105 GB) before, during, and after every build.

## Commits & PR

* Base commit (`origin/marcus-tail`, PR #162): `b383b6e6`
* `b578de4` — `Marcus X61 (part 1): general conductors, quadratic conductors, real cyclotomic ray class fields` (`Marcus/Ch8/Conductors.lean`, 624 lines)
* `8992b0c` — `Marcus X61 (part 2): unramified dihedral D6 and non-Galois cubic of discr -23` (`Marcus/Ch8/DihedralCubic23.lean`, 854 lines)
* `0ceed27` — `Marcus X61 (part 3): ramified dihedral D6 Q(cbrt(2), omega) ray/ring class field and exact conductor (6)` (`Marcus/Ch8/DihedralCbrt2.lean`, 1019 lines)
* `041433f` — `marcus: add Ch8 DihedralFourthrt2 (X61 D8 Q(∜2, i) ray class field & conductor)` (`Marcus/Ch8/DihedralFourthrt2.lean`, 1461 lines)
* `2fdc9cb` — `marcus: mark X61 covered and regenerate audit, fidelity, and progress reports`
* Verified source/audit commit SHA: `2fdc9cbe8a8be19274dc0caee26c9ad337983475`
* Final commit on top: `DONE-marcus-tail-neon.md` (see `git rev-parse origin/marcus-tail-neon` and PR #163)
* **Draft PR:** **#163** — https://github.com/derekblair/formalize-everything/pull/163 (head
  `marcus-tail-neon`, base `main`, references #162; not merged or self-reviewed).
