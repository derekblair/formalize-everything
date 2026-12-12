# DONE — marcus-hardtail

Lane: `marcus-hardtail` (formalize-everything FE #154), book: Daniel A. Marcus,
*Number Fields* (2nd ed., Springer Universitext, 2018). Toolchain: pinned
`leanprover/lean4:v4.36.0-rc2`; TauCeti `23caf7311c77a86c3a20d58a0b596b6da705bd94`,
Mathlib lock `1b1ccf4b088b32fa3f23f2de1127433254a81e1e`. The pins were not changed.

## Verdict

**Not all 253 nodes are proved. Coverage is 247 / 253** (main text 190 / 191; flagged
exercises 57 / 62), with four partial and two open nodes. The six remaining nodes are
`X50`, `X55`, `X59`, `X60`, `X61` and `D.D1`. No statement was weakened to obtain a
coverage label.

The lane began at 246 / 253 (`main` at `4d23e85`, after PR #161) and closed one canonical
node:

* **`X6` (Ex. 1.29), covered.** 23 is the smallest prime for which `ℤ[ω_p]` is not a UFD.
  `Marcus.X6.a` proves that `ℤ[ζ]` for a primitive 23rd root of unity has factorizations
  into irreducibles that are not unique; `Marcus.X6.b` proves that `ℤ[ζ]` is a UFD for every
  prime `p < 23`, in any `p`-th cyclotomic field. The case `p = 19` is new in this lane
  (`Marcus.Aux.ch1.nineteen_pid`); `p = 17` was first proved by the counterpart lane and is
  rebuilt here on the same certificate machinery (`Marcus.Aux.ch1.seventeen_pid`).

Additional progress inside partial **`X50`**: `Marcus.X50.classNumber_dvd` proves that
`h(K⁺) ∣ h(K)` for every CM number field `K`, in particular for `K = ℚ(ζ_p)`, `p` odd
(part (i) of Kummer's factorization `h = h⁺ h⁻`), through the surjectivity of the relative
norm on class groups (`Marcus.Aux.hard_fermat_classnumber.classGroupNorm_surjective`).

## How the PID proofs for p = 17 and 19 work

Mathlib's Minkowski criterion reduces "`𝓞 ℚ(ζ_p)` is a PID" to the rational primes below
the Minkowski floor: for each, either all primes above it have norm above the floor, or one
prime above it is principal. The floors are 13254 (`p = 17`) and 105933 (`p = 19`). The
primes needing a principal representative are `2, 67, 101` and the hundred split primes
(`p = 17`), and `7, 11, 37, 113, 151, 227` and the 552 split primes (`p = 19`).

* `tools/cyclotomic_pid.py` finds a generator of one prime over each such rational prime
  (meet-in-the-middle in the prime lattice; norms screened in floating point and checked
  exactly in Python) and writes `Marcus/Ch1/CyclotomicSeventeenCertificates.lean` and
  `CyclotomicNineteenCertificates.lean`. The tool is deterministic (seed 177017) and
  re-emits both files byte for byte.
* Every certificate is an identity between polynomials in `ℤ[X]`, re-proved in Lean by
  `Marcus.Aux.ch1.exists_primesOver_isPrincipal_of_factor`. The polynomials are given as
  coefficient lists (`polyOf`), and each identity is decided by the kernel on the lists.
  Written as sums of monomials and left to `ring`, the `p = 17` certificates had cost
  178 MB of olean and about fifteen minutes; in list form the 103 (`p = 17`) and 558
  (`p = 19`) certificates build in about one and five minutes.
* Irreducibility of the Kummer factor `G` of `Φ_p` modulo `q` is proved by degree
  (`natDegree_le_of_irreducible_cyclotomic_factor`: an irreducible factor of `Φ_p` mod `q`
  has degree at least the order of `q` mod `p`, because a root of `Φ_p` in a field of
  `q ^ d` elements has order `p`), not by root-finding.
* The list of split primes is complete by a kernel computation
  (`seventeen_split_primes_table`, `nineteen_split_primes_table`): for every `k` with
  `pk + 1` below the floor, `pk + 1` has a prime divisor below the square root of the
  floor or is in the list. The `p = 19` table takes about a minute of kernel time and is
  the one place where the heartbeat budget is raised to 400000 (with a comment), below the
  convention's cap.

## Verification

Verified Lean source commit: **`212a00d5bf6d4fa47bb4c8b6bd2684237ba3b518`** (on origin).
Generated reports, this handoff and the PDF are committed on top of that source commit.

* Clean-slate build: **exit 0**, commit `212a00d`; **21,947 jobs**; **83 Marcus source
  modules** (82 modules and the root), zero build errors and zero forbidden-token hits. The
  command was
  `python3 -I tools/clean_build.py --workdir <fresh dir> --logs <log dir> --seed-from . --batch 4`
  (fresh worktree of the commit, dependency sources at the manifest revisions, Mathlib and
  TauCeti oleans from their public caches, every Marcus module compiled from source).
  Per-step results are in `books/marcus-number-fields/audit/build.json`.
* Ordinary `scripts/lake.sh build Marcus`: exit 0, no warnings in the files of this lane.
* Audit: **82 modules, 492 node declarations, 0 problems, 0 forbidden-token hits**. Every
  declaration's collected axioms are contained in
  `{propext, Classical.choice, Quot.sound}`. Explicit `#print axioms` checks of
  `Marcus.X6`, `Marcus.X6.b`, `Marcus.Aux.ch1.seventeen_pid`,
  `Marcus.Aux.ch1.nineteen_pid`, `Marcus.Aux.ch1.exists_primesOver_isPrincipal_of_factor`,
  `Marcus.Aux.ch1.nineteen_split_primes_table`,
  `Marcus.Aux.ch1.nineteen_split_primes_complete`,
  `Marcus.Aux.hard_fermat_classnumber.classGroupNorm_surjective` and
  `Marcus.X50.classNumber_dvd` each print exactly those three axioms.
* Fidelity check: 253 records, zero errors (`tools/check_fidelity.py --complete`).
  Reports: 247 covered, four partial, two open.
* PR: **#160**, draft, at https://github.com/derekblair/formalize-everything/pull/160,
  force-pushed onto `main` (the branch's first two commits, `p = 11` and `p = 13`, had
  duplicated the work merged in #161 and were dropped as instructed). It was not merged by
  this lane.

## Paper PDF: regenerated

`python3 -I tools/paper.py --pdf` rebuilt `preprint/paper.pdf` at 247 / 253 with the final
build record: 37 pages, SHA-256
**`cc843c020ef35ac32debd2db653f31545c8d715cd5ce9d34a8f8422e60c91842`**.

The engine is Tectonic 0.17.0, the binary already present on this machine as part of the
ChatGPT desktop runtime (the path `tools/paper.py` probes by default); it was not installed
by this lane. Its first run fetched the TeX bundle files it needed (44 MB) into a temporary
cache under the session's scratch directory (`TECTONIC_CACHE_DIR`), and the cached-only
`paper.py` build then used that cache. Nothing was installed on the machine and nothing was
written to the home root.

## Reconciliation of the counterpart lane's work

A Kimi lane worked in this worktree between this lane's sessions and is now weekly-capped.
Its uncommitted work was reconciled before anything was edited: the first `p = 17` proof
(`CyclotomicSeventeen.lean`, `CyclotomicSeventeenCertificates.lean`, the generator, the
`X6.b` update and its fidelity record) and `X50` (i) (`ClassNumberRatio.lean` and its
record) were reviewed, rebuilt and audited, then committed here (`988d7e8`, `87f02ec`).
The `p = 17` certificates were then regenerated in the coefficient-list form described
above; the statements and the `X50` (i) proof are unchanged.

## Remaining nodes

The authoritative node-by-node gaps are in `fidelity/*.json`, `QUEUE.md`, `FIDELITY.md` and
`PROGRESS.md`.

* **`X50` (partial).** The unit index `Q = 1`, the regulator ratio and part (i) `h⁺ ∣ h`
  (surjectivity of the norm `Cl(K) → Cl(K⁺)`) are proved. Missing: (ii) the relative class
  number formula `h⁻ = Q w ∏_{χ odd} (−½ B_{1,χ})` (Ex. 7.35), whose assembly with the
  generalized Bernoulli numbers `B_{1,χ}` and the index of the characters of `K⁺` is not
  done; (iii) `[U(K⁺) : C_p] = h⁺` (Ex. 7.36–7.49), which needs the regulator of the
  cyclotomic units as a group determinant and the full rank of `C_p`.
* **`X55` (partial).** Artin-map surjectivity and the kernel index are proved. Missing: the
  ideal norm-index equality, equivalently the kernel description with ray principal ideals
  and relative ideal norms; the pin has the idelic kernel theorem but not the required
  relative fractional-ideal norm / modulus / valuation bridge.
* **`X59` (open).** Missing the explicit cubic / ring-class-field constructions behind the
  criteria for `p = x² + 27y²` and `p = x² + 31y²`, and their connection to `X58`. The
  dossier transcribes only the title of Ex. 8.22–8.26.
* **`X60` (partial).** Genus theory proves the statement for powers of two. A general `n`
  with an odd prime factor needs an ideal class of exact order `n` (Nagell / Ankeny–Chowla),
  control of the squarefree part of the explicit family, and infinitely many distinct
  fields; those ingredients are not available at the pin.
* **`X61` (partial).** Cyclotomic ray class fields and conductors over `ℚ` are proved. The
  dossier records Ex. 8.28–8.31 only by a one-line title ("ray class field examples and
  conductor computations for non-Galois / dihedral extensions") and transcribes no exercise
  text, so there is no statement to be faithful to. The authorized Google Books preview of
  the printed second edition answered with HTTP 429 (rate limit) during this lane, so the
  exercise text could not be obtained from a legitimate source. A web search surfaced
  highlight snippets of an unofficial full-text copy, whose exercises 28–31 do not match the
  dossier's title; that copy was not opened and nothing was taken from it. X61 stays partial
  until the exercises are read in an authorized copy; the dossier title should then be
  checked as a possible transcription error.
* **`D.D1` (open).** The dossier supplies only the title of the printed prime table, not its
  entries; no legitimately obtained copy is available, so no faithful Lean table can be
  stated; no entries were invented.
