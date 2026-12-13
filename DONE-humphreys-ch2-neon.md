# DONE — `humphreys-ch2-neon`

Formalization of **Chapter II — Semisimple Lie Algebras (§§4–8, printed pp. 15–41)** of J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (Springer GTM 9, 1972; Third printing, revised, 1980; ISBN `0-387-90052-7`) for `derekblair/formalize-everything#69`, together with the documentation-only close-out of the 5 Chapter I fidelity holds per the 2026-12-12 coordinator ruling.

## Branch, PR, and Verified Build Commit

- **Base (`origin/main`):** `65f4fcdc8c072c10d07d3b2eca56838728d89881` (`65f4fcdc`)
- **Branch:** `humphreys-ch2-neon`
- **Verified code & docs commit:** `2b0584eee7f7edceb60c7db2a7dd9e6587132bf9` (`2b0584e`)
- **Draft PR:** `#166` (`https://github.com/derekblair/formalize-everything/pull/166`, open in draft state; not merged or self-reviewed)

## Source Provenance

- **Staged copy on `dominic`:** `/root/projects/formalize-everything/tasks/neon-review-humphreys-ch7-remainder-pins-20261120/humphreys-uci.pdf`
- **Edition verified:** J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer-Verlag GTM 9, 1972, Third printing, revised, 1980, ISBN `0-387-90052-7` (186 pages, 15,167,075 bytes).
- **SHA-256:** `7e8bb8e186027e3051c3fb78713ce9fa6fe358577970930c0ba00df044a625b5` (verified via `sha256sum` against brief and staged `SHA256SUMS`; no duplicate copy downloaded).
- **Audit scope:** Table of contents and all Chapter II pages (PDF pp. 27–53 = printed pp. 15–41) visually read and enumerated before and during formalization.

## Chapter I Coordinator Ruling Docs Update (2026-12-12)

- Updated `books/humphreys-lie-algebras/PROGRESS.md` and `books/humphreys-lie-algebras/QUEUE.md` per the 2026-12-12 coordinator ruling accepting all 5 Chapter I fidelity holds (`Ex. 1.8`, `Ex. 1.9`, `Ex. 1.10`, `Ex. 3.8`, `Ex. 3.9`) as closed with explicit guards:
  - Chapter I counts updated to **42 `done` / 0 `held` / 0 `open`** of **42** blocks (**48 `done` / 0 `held` / 0 `open`** of **48** lettered items).
  - Every Chapter I hold entry in `QUEUE.md` and corresponding row in `PROGRESS.md` is marked *"closed by coordinator ruling 2026-12-12"* with its exact guard named.
- **Zero Chapter I code changes:** `git diff origin/main -- books/humphreys-lie-algebras/Humphreys/Ch1` is empty (`0` lines).

## Pinned Toolchain & Dependencies (Unchanged)

Book-local pins in `books/humphreys-lie-algebras/` were left completely untouched (`git diff origin/main -- books/humphreys-lie-algebras/{lean-toolchain,lakefile.toml,lake-manifest.json}` is empty):

- `lean-toolchain`: `leanprover/lean4:v4.36.0-rc2`
- `TauCetiProject/TauCeti`: `83769e442d55cda9d85b3927a93b286831c595ff`
- `leanprover-community/mathlib4`: `1b1ccf4b088b32fa3f23f2de1127433254a81e1e`

## Chapter II Node Counts (`done` / `held` / `open` vs Total)

| Category | `done` | `held` | `open` | Total |
|---|---:|---:|---:|---:|
| §4 Main-text headed results (blocks / lettered parts) | 10 / 12 | 0 / 0 | 0 / 0 | 10 / 12 |
| §5 Main-text headed results (blocks / lettered parts) | 5 / 5 | 0 / 0 | 0 / 0 | 5 / 5 |
| §6 Main-text headed results (blocks / lettered parts) | 5 / 5 | 0 / 0 | 0 / 0 | 5 / 5 |
| §7 Main-text headed results (blocks / lettered parts) | 4 / 9 | 0 / 0 | 0 / 0 | 4 / 9 |
| §8 Main-text headed results (blocks / lettered parts) | 9 / 23 | 0 / 0 | 0 / 0 | 9 / 23 |
| **All Chapter II Main-Text Headed Results (blocks)** | **33** | **0** | **0** | **33** |
| **All Chapter II Main-Text Headed Results (lettered parts)** | **54** | **0** | **0** | **54** |
| §4 Exercises (`Ex. 4.1`–`4.8`) | 8 | 0 | 0 | 8 |
| §5 Exercises (`Ex. 5.1`–`5.8`) | 8 | 0 | 0 | 8 |
| §6 Exercises (`Ex. 6.1`–`6.9`) | 8 | 1 | 0 | 9 |
| §7 Exercises (`Ex. 7.1`–`7.7`) | 5 | 2 | 0 | 7 |
| §8 Exercises (`Ex. 8.1`–`8.11`) | 10 | 1 | 0 | 11 |
| **All Chapter II Exercises** | **39** | **4** | **0** | **43** |
| **Combined Chapter II (blocks)** | **72** | **4** | **0** | **76** |
| **Combined Chapter II (lettered items)** | **93** | **4** | **0** | **97** |

- **Main-text headed results (all 33 / 33 blocks = 54 / 54 lettered parts `done`, 0 holds):**
  - §4: `Theorem 4.1`, `Corollary 4.1A` (`_flag` + `_matrix`), `Corollary 4.1B`, `Corollary 4.1C`, `Proposition 4.2(a)–(c)`, `Lemma 4.2A`, `Lemma 4.2B`, `Lemma 4.3`, `Theorem 4.3 (Cartan)`, `Corollary 4.3`
  - §5: `Lemma 5.1`, `Theorem 5.1`, `Theorem 5.2`, `Corollary 5.2`, `Theorem 5.3` (plus §5.4 abstract Jordan decomposition `abstractJordan_existsUnique`, `abstractJordan_sl_eq_usual`)
  - §6: `Schur's Lemma (§6.1)` (plus §6.1 `V* ⊗ W ≃ Hom(V, W)` and §6.2 Casimir element `c_φ`), `Lemma 6.3`, `Theorem 6.3 (Weyl)`, `Theorem 6.4`, `Corollary 6.4`
  - §7: `Lemma 7.1`, `Lemma 7.2(a)–(c)`, `Theorem 7.2(a)–(c)`, `Corollary 7.2` (plus §7.2 Weyl symmetry `weyl_tau_on_irreducible`)
  - §8: `Lemma 8.1`, `Proposition 8.1`, `Corollary 8.1`, `Lemma 8.2`, `Proposition 8.2`, `Corollary 8.2`, `Proposition 8.3(a)–(g)`, `Proposition 8.4(a)–(f)`, `Theorem 8.5(a)–(d)`
- **4 Source-Fidelity Holds (counted `held` pending coordinator ruling, documented in `books/humphreys-lie-algebras/QUEUE.md`, each with kernel-proved counterexample + guarded repair):**
  1. `Ex. 6.5` (part `(b)`, p. 30): asserts without rank restriction that every §1.2 classical algebra is semisimple; fails at `D_1 = o(2, F)` (1-dim abelian, `Rad ≠ 0`, `HumphreysCh2.exercise_6_5_b_counterexample`). Repaired (`HumphreysCh2.exercise_6_5_b_repaired`) with explicit guard `2 ≤ ℓ` for `D_ℓ` (`1 ≤ ℓ` for `A_ℓ, B_ℓ, C_ℓ`); parts `(a)`, `(c)`, `(d)` and reductive examples proved literally.
  2. `Ex. 7.1` (p. 34): omits `V ≠ 0`, failing at the zero `sl(2, F)`-module `PUnit` (`HumphreysCh2.exercise_7_1_counterexample`). Repaired (`HumphreysCh2.exercise_7_1_repaired`) with explicit guard `[Nontrivial V]`, proved via Lie's Theorem on `B = span{h, x}`.
  3. `Ex. 7.7` (part `(b)`, p. 34): asserts `Z(λ) / Im φ` is irreducible for every nonnegative integer `i = λ + 1` (explicitly citing `λ = -1, i = 0`), failing at `i = 0, λ = -1` where `φ = id` and `Z(-1) / Im φ = 0` (`HumphreysCh2.exercise_7_7_b_counterexample`). Repaired (`HumphreysCh2.exercise_7_7_b_repaired`) with explicit guard `0 < i`; parts `(a)` and `(c)` proved literally.
  4. `Ex. 8.11` (p. 41): asserts `(α, β) > 0 ⟹ α - β ∈ Φ` without `α ≠ β`, failing at `α = β` (`(α, α) > 0` yet `0 ∉ Φ`; `HumphreysCh2.exercise_8_11_counterexample`). Repaired (`HumphreysCh2.exercise_8_11_repaired`) with explicit guard `α ≠ β`; converse disproved in `B_2` via `α = ε_0, β = -ε_1` (`HumphreysCh2.exercise_8_11_converse_false`).
- **2 Prose-level notes (non-holds, documented in `PROGRESS.md` & `QUEUE.md`):**
  1. §4.2, p. 17 cites "(Exercise 2)" instead of Exercise 5 for simultaneous diagonalization (both proved directly).
  2. §7.2, pp. 33–34 states `τ(v_i) = v_{m-i}` omitting the sign `(-1)^(m - i)` (`weyl_tau_on_irreducible` proves exact `τ(v_i) = (-1)^(m - i) • v_{m - i}`).

## Landed Files

- `books/humphreys-lie-algebras/Humphreys/Ch2/LieAndCartan4.lean` (2,376 lines)
- `books/humphreys-lie-algebras/Humphreys/Ch2/KillingForm5.lean` (1,701 lines)
- `books/humphreys-lie-algebras/Humphreys/Ch2/CompleteReducibility6.lean` (1,407 lines)
- `books/humphreys-lie-algebras/Humphreys/Ch2/Sl2Representations7.lean` (3,104 lines)
- `books/humphreys-lie-algebras/Humphreys/Ch2/RootSpaceDecomposition8.lean` (1,641 lines)
- `books/humphreys-lie-algebras/Humphreys/Ch2/Exercises8.lean` (3,299 lines)
  — **13,528 lines total** across the 6 Chapter II modules
- `books/humphreys-lie-algebras/Humphreys.lean` (wired all 6 `Humphreys.Ch2.*` modules)
- `books/humphreys-lie-algebras/PROGRESS.md` (Ch. I ruling update to `42/0/0` + full Ch. II node inventory `72 done / 4 held / 0 open`)
- `books/humphreys-lie-algebras/QUEUE.md` (Ch. I holds marked closed by coordinator ruling 2026-12-12 + 4 Ch. II fidelity holds + 2 prose notes + updated remaining-chapters status)

## Verification Results

- **Full `lake build` (`books/humphreys-lie-algebras/`):** **Exit code `0`** (`6,611` jobs, `0` errors, `0` non-module warnings across `Humphreys/Ch2/*` and `Humphreys.lean`).
- **Forbidden-token scan (`sorry`, `admit`, `native_decide`, `^axiom`, `unsafe`, `implemented_by`) across `Humphreys/Ch2/*.lean` and `Humphreys.lean`:** **`0` hits** (`sorry` count = `0`).
- **`#print axioms` audit (`lake env lean` importing `Humphreys`):** **156 / 156** audited Chapter II headline declarations depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (`0` unexpected axioms).
- **Pin & Ch. I immutability check:** `git diff origin/main -- books/humphreys-lie-algebras/{lean-toolchain,lakefile.toml,lake-manifest.json} books/humphreys-lie-algebras/Humphreys/Ch1` is empty (`0` lines).
- **Disk space after build:** `118G` available on `/` (floor `100G`).
