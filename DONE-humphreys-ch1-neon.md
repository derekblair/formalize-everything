# DONE — `humphreys-ch1-neon`

Formalization of **Chapter I — Basic Concepts (§§1–3, printed pp. 1–14)** of J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (Springer GTM 9, 1972; Third printing, revised, 1980; ISBN `0-387-90052-7`) for `derekblair/formalize-everything#69`.

## Branch, PR, and Verified Build Commit

- **Base (`origin/main`):** `3eee62ec`
- **Branch:** `humphreys-ch1-neon`
- **Verified code & docs commit:** `75b6b16c63a442d0af7c9e589f51ac4f5d7d69ca` (`75b6b16`)
- **Draft PR:** `#165` (`https://github.com/derekblair/formalize-everything/pull/165`, open in draft state; not merged or self-reviewed)

## Source Provenance

- **Staged copy on `dominic`:** `/root/projects/formalize-everything/tasks/neon-review-humphreys-ch7-remainder-pins-20261120/humphreys-uci.pdf`
- **Edition verified:** J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer-Verlag GTM 9, 1972, Third printing, revised, 1980, ISBN `0-387-90052-7` (186 pages, 15,167,075 bytes).
- **SHA-256:** `7e8bb8e186027e3051c3fb78713ce9fa6fe358577970930c0ba00df044a625b5` (verified against staged `SHA256SUMS`).
- **Audit scope:** All Chapter I pages (PDF pp. 13–26 = printed pp. 1–14) visually read and audited line by line before and during formalization.

## Pinned Toolchain & Dependencies (Unchanged)

Book-local pins in `books/humphreys-lie-algebras/` were left completely untouched (`git diff origin/main -- books/humphreys-lie-algebras/{lean-toolchain,lakefile.toml,lake-manifest.json}` is empty):

- `lean-toolchain`: `leanprover/lean4:v4.36.0-rc2`
- `TauCetiProject/TauCeti`: `83769e442d55cda9d85b3927a93b286831c595ff`
- `leanprover-community/mathlib4`: `1b1ccf4b088b32fa3f23f2de1127433254a81e1e`

## Chapter I Node Counts (`done` / `held` / `open` vs Total)

| Category | `done` | `held` | `open` | Total |
|---|---:|---:|---:|---:|
| Main-text headed results (blocks) | 8 | 0 | 0 | 8 |
| Main-text headed results (lettered parts) | 14 | 0 | 0 | 14 |
| §1 Exercises (`Ex. 1.1`–`1.12`) | 9 | 3 | 0 | 12 |
| §2 Exercises (`Ex. 2.1`–`2.12`) | 12 | 0 | 0 | 12 |
| §3 Exercises (`Ex. 3.1`–`3.10`) | 8 | 2 | 0 | 10 |
| **All Chapter I Exercises** | **29** | **5** | **0** | **34** |
| **Combined Chapter I (blocks)** | **37** | **5** | **0** | **42** |
| **Combined Chapter I (lettered items)** | **43** | **5** | **0** | **48** |

- **Main-text headed results (all 8 blocks / 14 lettered parts `done`, 0 holds):**
  - `Proposition 2.2(a)–(c)` (`proposition_2_2_a_iso`, `proposition_2_2_a_factor`, `proposition_2_2_b`, `proposition_2_2_c`)
  - `Proposition 3.1(a)–(c)` (`proposition_3_1_a`, `proposition_3_1_b`, `proposition_3_1_c`)
  - `Proposition 3.2(a)–(c)` (`proposition_3_2_a`, `proposition_3_2_b`, `proposition_3_2_c`)
  - `Theorem 3.2 (Engel)` (`theorem_3_2_engel`)
  - `Lemma 3.2` (`lemma_3_2`)
  - `Theorem 3.3` (`theorem_3_3`)
  - `Corollary 3.3` (`corollary_3_3_flag` and `corollary_3_3_matrix`)
  - `Lemma 3.3` (`lemma_3_3`)
- **All §1–§3 definitions, constructions, and prose assertions** (including `D1.1a`–`D1.4b`, classical families `A_ℓ, B_ℓ, C_ℓ, D_ℓ`, `dim ≤ 2` classification, `sl(2, F)` simplicity, `D2.1f` arbitrary-subset centralizer, `Int L ◁ Aut L`, `sl2Sigma`, conjugation identity `(*)`, `t(n, F)` level filtration, `Rad L`, semisimplicity `HasTrivialRadical`, `t(n, F)` non-nilpotency, `I_n` warning) are formalized and documented in `books/humphreys-lie-algebras/PROGRESS.md`.
- **5 Source-Fidelity Holds (documented in `books/humphreys-lie-algebras/QUEUE.md`, each with kernel-proved counterexample(s) and repaired theorem(s)):**
  1. `Ex. 1.8` (p. 5): `dim o(2ℓ, F) = 2ℓ² - ℓ` omits `char F ≠ 2` (`exercise_1_8_charTwo_counterexample` over `ZMod 2`: `dim = 2ℓ² + ℓ`; repaired `exercise_1_8` for `(2 : F) ≠ 0`). Related §1.2 `B_ℓ` prose `char 2` jump `2ℓ² + 3ℓ + 1` also proved (`finrank_humphreysTypeB_of_charTwo`) and noted in `QUEUE.md`.
  2. `Ex. 1.9` (p. 5): `[L, L] = L` for all classical algebras fails at `D_1 = o(2, F)` (`exercise_1_9_typeD1_counterexample`: 1-dim abelian; repaired `exercise_1_9_typeA/B/C/D` for `A_ℓ, B_ℓ, C_ℓ` with `ℓ ≥ 1` and `D_ℓ` with `ℓ ≥ 2` under `(2 : F) ≠ 0`).
  3. `Ex. 1.10` (p. 6): Low-rank orthogonal isomorphisms fail in `char F = 2` (`exercise_1_10_charTwo_counterexamples` over `ZMod 2`) and the `D_2` prompt is open-ended; repaired `exercise_1_10_A1_equiv_C1` (all chars) and `exercise_1_10_A1_equiv_B1`, `exercise_1_10_D1`, `exercise_1_10_D2_equiv_A1_prod_A1`, `exercise_1_10_A3_equiv_D3`, `exercise_1_10_C2_equiv_B2` for `(2 : F) ≠ 0`.
  4. `Ex. 3.8` (p. 14): Codimension-1 ideal of nilpotent `L` omits `L ≠ 0` (`exercise_3_8_counterexample` at `AbelianLie PUnit`; repaired `exercise_3_8_repaired` under `[Nontrivial L]`).
  5. `Ex. 3.9` (p. 14): Outer derivation of nilpotent `L` omits `L ≠ 0` (`exercise_3_9_counterexample` at `AbelianLie PUnit`; repaired `exercise_3_9_repaired` under `[Nontrivial L]`, following Humphreys's Jacobson hint).

## Landed Files

- `books/humphreys-lie-algebras/Humphreys/Ch1/Definitions1.lean` (1,805 lines)
- `books/humphreys-lie-algebras/Humphreys/Ch1/Exercises1.lean` (1,998 lines)
- `books/humphreys-lie-algebras/Humphreys/Ch1/IdealsAndHomomorphisms2.lean` (1,845 lines)
- `books/humphreys-lie-algebras/Humphreys/Ch1/SolvableNilpotent3.lean` (1,197 lines)
  — **6,845 lines total** across the 4 Chapter I modules
- `books/humphreys-lie-algebras/Humphreys.lean` (wired all 4 `Humphreys.Ch1.*` modules)
- `books/humphreys-lie-algebras/PROGRESS.md` (Ch. I summary + full node inventory preserving all 10 existing Pin Milestones)
- `books/humphreys-lie-algebras/QUEUE.md` (5 Ch. I fidelity holds + §1.2 `B_ℓ` `char 2` note + updated remaining-chapters status)

## Verification Results

- **Full `lake build` (`books/humphreys-lie-algebras/`):** **Exit code `0`** (`6,453` jobs, `0` errors, `0` non-module warnings across `Humphreys/Ch1/*` and `Humphreys.lean`).
- **Forbidden-token scan (`sorry`, `admit`, `native_decide`, `^axiom`, `unsafe`, `implemented_by`) across `Humphreys/Ch1/*.lean` and `Humphreys.lean`:** **`0` hits**.
- **`#print axioms` audit (`lake env lean` importing `Humphreys`):** **129 / 129** audited Chapter I headline declarations depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (`0` unexpected axioms).
- **Disk space after build:** `119G` available on `/` (floor `100G`).
