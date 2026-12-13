# DONE — `humphreys-ch3-neon` (Humphreys, Chapter III: Root Systems, §§9–13)

- **Ticket:** `derekblair/formalize-everything#69`
- **Branch:** `humphreys-ch3-neon` (off `origin/main` at `c01ddd95`)
- **Verified code + docs commit SHA:** `8e2879e1db844ca5ab3a1b1e3cd550abd1d7ec13` *(this report is committed directly on top as the final branch head commit)*
- **Draft PR:** [#167](https://github.com/derekblair/formalize-everything/pull/167) *(left in draft; not merged or self-reviewed)*
- **Pinned book-local toolchain & dependencies (unchanged; 0-line diff vs `c01ddd95`):**
  - `lean-toolchain`: `leanprover/lean4:v4.36.0-rc2`
  - `TauCeti`: `83769e442d55cda9d85b3927a93b286831c595ff`
  - `mathlib`: `1b1ccf4b088b32fa3f23f2de1127433254a81e1e`

---

## 1. Source Provenance & Hash Verification

- **Text:** J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer GTM 9, 1972 (Third printing, revised, 1980; ISBN `0-387-90052-7`).
- **Staged PDF path:** `/root/projects/formalize-everything/tasks/neon-review-humphreys-ch7-remainder-pins-20261120/humphreys-uci.pdf`
- **Verified SHA-256:** `7e8bb8e186027e3051c3fb78713ce9fa6fe358577970930c0ba00df044a625b5` (exact match via `sha256sum`, no additional copy downloaded).
- **Chapter III delimitation (from source Table of Contents):** Chapter III — *Root Systems*, Sections **§§9–13**, printed pp. 42–72 (PDF pp. 54–84):
  - §9 Axiomatics (pp. 42–47)
  - §10 Simple Roots and Weyl Group (pp. 47–55)
  - §11 Classification (pp. 55–63)
  - §12 Construction of Root Systems and Automorphisms (pp. 63–67)
  - §13 Abstract Theory of Weights (pp. 67–72)

---

## 2. Ch. II Coordinator Ruling Docs-Only Closure (2026-12-13)

Per the 2026-12-13 coordinator ruling accepting the 4 Ch. II fidelity holds (`Ex. 6.5(b)`, `Ex. 7.1`, `Ex. 7.7(b)`, `Ex. 8.11`) as closed via kernel-proved counterexample + guarded repair:

- Updated `books/humphreys-lie-algebras/PROGRESS.md` and `books/humphreys-lie-algebras/QUEUE.md` (commit `528d849`):
  - Ch. II counts updated to **76 `done` / 0 `held` / 0 `open`** of **76** blocks (**97 `done` / 0 `held` / 0 `open`** of **97** lettered items; 33/33 main-text blocks = 54/54 lettered parts, 43/43 exercises).
  - Each of `Ex. 6.5(b)` (`2 ≤ ℓ` for `D_ℓ`), `Ex. 7.1` (`[Nontrivial V]`), `Ex. 7.7(b)` (`0 < i`), and `Ex. 8.11` (`α ≠ β` + `B₂` converse counterexample) explicitly names its guard and is marked `"closed by coordinator ruling 2026-12-13"`.
  - Updated `QUEUE.md` `Fidelity holds` summary and `Remaining Chapters / Nodes of GTM 9` lines.
- **Zero Ch. I / Ch. II / Ch. IV / Ch. VII / pin edits:** `git diff c01ddd95 -- books/humphreys-lie-algebras/Humphreys/{Ch1,Ch2,Ch4,Ch7} books/humphreys-lie-algebras/{lean-toolchain,lakefile.toml,lake-manifest.json}` outputs **0 lines**.

---

## 3. Chapter III Node Counts & Modules

### Summary Counts

| Category | `done` | `held` | `open` | Total |
|---|---:|---:|---:|---:|
| Main-text headed blocks (§§9–13) | **30** | **0** | **0** | **30** |
| Main-text lettered parts (§§9–13) | **34** | **0** | **0** | **34** |
| Exercises (§§9–13) | **50** | **1** | **0** | **51** |
| **Combined blocks** | **80** | **1** | **0** | **81** |
| **Combined lettered items** | **84** | **1** | **0** | **85** |

### Breakdown by Section

| Section | Main-Text (`done`/`held`/`open`, lettered) | Exercises (`done`/`held`/`open`) | Modules (`books/humphreys-lie-algebras/Humphreys/Ch3/`) | Lines |
|---|---|---|---|---:|
| §9 Axiomatics (pp. 42–47) | 3 / 0 / 0 (3) | 11 / 0 / 0 | `Axiomatics9.lean`, `Exercises9.lean` | 5,057 |
| §10 Simple Roots & Weyl Group (pp. 47–55) | 16 / 0 / 0 (20) | 14 / 0 / 0 | `SimpleRootsWeyl10.lean`, `Exercises10.lean` | 4,098 |
| §11 Classification (pp. 55–63) | 3 / 0 / 0 (3) | 6 / 0 / 0 | `Classification11.lean` | 1,734 |
| §12 Constructions & Automorphisms (pp. 63–67) | 1 / 0 / 0 (1) | 7 / 0 / 0 | `Classical12.lean`, `Constructions12.lean`, `Automorphisms12.lean`, `Exercises12.lean` | 9,635 |
| §13 Abstract Theory of Weights (pp. 67–72) | 7 / 0 / 0 (7) | 12 / 1 / 0 | `Weights13.lean`, `Exercises13.lean` | 5,868 |
| **Total (11 modules, all wired in `Humphreys.lean`)** | **30 / 0 / 0 (34)** | **50 / 1 / 0** | `Humphreys/Ch3/*.lean` | **26,392** |

### Chapter III Fidelity Hold & Prose Erratum

- **Open Fidelity Hold (1, pending coordinator ruling in `QUEUE.md`) — `Ex. 13.5` (§13, printed p. 71):**
  - *Printed claim:* For a root system $\Phi$, $\phi : \operatorname{Aut}\Phi / \mathcal{W} \to \operatorname{Aut}(\Lambda / \Lambda_r)$ is injective (without assuming $\Phi$ is irreducible until the parenthetical question at the end).
  - *Kernel-proved counterexample:* `HumphreysCh3.rootSystemG2xG2` and `HumphreysCh3.exercise_13_5_counterexample` (`Humphreys/Ch3/Exercises13.lean`) prove on $\Phi = \mathsf{G}_2 \times \mathsf{G}_2 \subset \mathbb{R}^4$ that `Nat.card rootSystemG2xG2.fundamentalGroup = 1` while the factor swap lies in `Aut Φ \ W`, hence `¬ Function.Injective rootSystemG2xG2.autQuotToFundamentalGroupAut`.
  - *Kernel-proved literal parts & guarded repair:* `exercise_13_5_weyl_invariant` ($\mathcal{W}$-invariance of intermediate lattices $\Lambda_r \le \Lambda' \le \Lambda$ for arbitrary $\Phi$), `autQuotToFundamentalGroupAut` (construction of $\phi$ for arbitrary $\Phi$), `exercise_13_5_injective_repaired` (injectivity of $\phi$ under explicit guard `hirr : R.IsIrreducible`), and `exercise_13_5_neg_one_iff` ($-1 \in \mathcal{W} \iff 2\Lambda \le \Lambda_r$ and classification of irreducible types with $-1 \in \mathcal{W}$).
- **Prose-level erratum (non-hold, noted in `PROGRESS.md` & `QUEUE.md`) — §12.1, printed p. 65 (`E₈` lattice `I''`):**
  - Printed text writes $I'' = \{\sum c_i \varepsilon_i \in I' \mid c + \sum c_i \in 2\mathbb{Z}\}$ with an extraneous $c$, contradicting the surrounding prose (*"$\sum c_i$ is an even integer"*) and the printed simple root $\alpha_1$. `Constructions12.lean` formalizes the intended even-coordinate-sum lattice and Theorem 12.1 holds literally.

---

## 4. Verification Results

- **Full build (`lake build Humphreys` in `books/humphreys-lie-algebras/`):**
  - Command: `nice -n 10 taskset -c 10-15 lake build Humphreys`
  - Result: **`Build completed successfully (7441 jobs).` — Exit code `0`**
  - Disk check (`df -h /`): `117G` available (`46%` used; well above 100 GB floor).
- **`sorry` / `admit` / `native_decide` / `axiom` count across `Humphreys/Ch3/*.lean`:**
  - `grep -rnE "\b(sorry|admit|native_decide)\b|^axiom " books/humphreys-lie-algebras/Humphreys/Ch3/` → **0 matches** (`sorry = 0`, `admit = 0`, `native_decide = 0`, `axiom = 0`).
- **`#print axioms` audit (via `lake env lean --stdin` importing `Humphreys`):**
  All **91** headline declarations spanning all 30 main-text blocks and all 51 exercises of Chapter III depend **exclusively** on `[propext, Classical.choice, Quot.sound]`:
  - **§9 (14 declarations):** `lemma_9_1`, `HumphreysRootSystem.lemma_9_2`, `HumphreysRootSystem.lemma_9_4`, `exercise_9_1`–`exercise_9_11` → all `[propext, Classical.choice, Quot.sound]`.
  - **§10 (30 declarations):** `HumphreysRootSystem.lemma_10_1`, `theorem_10_1`, `theorem_10_1_prime`, `lemma_10_2A`, `corollary_10_2A`, `lemma_10_2B`, `corollary_10_2B`, `lemma_10_2C`, `corollary_10_2C`, `theorem_10_3`, `lemma_10_3A`, `lemma_10_3B`, `lemma_10_4A`, `lemma_10_4B`, `lemma_10_4C`, `lemma_10_4D`, `exercise_10_1`–`exercise_10_14` → all `[propext, Classical.choice, Quot.sound]`.
  - **§11 (9 declarations):** `HumphreysRootSystem.proposition_11_1`, `proposition_11_3`, `theorem_11_4`, `exercise_11_1`–`exercise_11_6` → all `[propext, Classical.choice, Quot.sound]`.
  - **§12 (10 declarations):** `theorem_12_1`, `HumphreysRootSystem.autGroup_semidirect_weylGroup`, `table_12_2`, `exercise_12_1`–`exercise_12_6`, `HumphreysRootSystem.exercise_12_7` → all `[propext, Classical.choice, Quot.sound]`.
  - **§13 (28 declarations):** `HumphreysRootSystem.card_fundamentalGroup_eq_natAbs_det`, `card_fundamentalGroup_of_isIrreducible`, `lemma_13_2A`, `table_13_1`, `lemma_13_2B`, `lemma_13_3A`, `lemma_13_3B`, `lemma_13_4A`, `lemma_13_4B`, `lemma_13_4C`, `exercise_13_1`, `exercise_13_2`, `exercise_13_3`, `exercise_13_4`, `exercise_13_5_weyl_invariant`, `exercise_13_5_counterexample`, `exercise_13_5_injective_repaired`, `exercise_13_5_neg_one_iff`, `exercise_13_6`, `exercise_13_7`, `exercise_13_8`, `exercise_13_9`, `exercise_13_10`, `exercise_13_11`, `exercise_13_12`, `exercise_13_13_equiv`, `exercise_13_13_unique_per_coset`, `exercise_13_13_classification` → all `[propext, Classical.choice, Quot.sound]`.

---

## 5. Commit Trail (`c01ddd95..HEAD` on `humphreys-ch3-neon`)

- `528d849` — `docs(humphreys): record Ch II ruling (2026-12-13) and Ch III (§§9-13) source inventory`
- `44e48f7` — `Humphreys Ch. III §9: Axiomatics and all 11 exercises (14/14 done)`
- `8a2d1be` — `Humphreys Ch. III §10: simple roots, Weyl group, and exercises 10.1-10.14`
- `a2213a0` — `Humphreys Ch. III §11: Classification and exercises (9/9 blocks, zero sorry)`
- `d09672c` — `Humphreys Ch. III §12.1: classical & exceptional constructions (Theorem 12.1, Ex. 12.1)`
- `7d17bb1` — `Humphreys Ch3 §12.2: Aut Φ = W ⋊ Γ, diagram symmetries, exceptional |W|, Table 1`
- `a0c1a19` — `Humphreys Ch. III §12: complete Exercises 12.2-12.7 and update PROGRESS.md`
- `da3e58b` — `Humphreys Ch. III §13.1-13.4: abstract theory of weights, Table 1, delta, saturated sets`
- `c8f778c` — `humphreys: formalize Ch. III §13 exercises (Ex. 13.1-13.13) and update Ch. III progress/queue`
- `8e2879e` — `humphreys: fix two Ch. III §12 namespace prefixes in PROGRESS.md`
- *(final commit)* — `docs(humphreys): add DONE-humphreys-ch3-neon.md completion report`
