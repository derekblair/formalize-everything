# DONE — marcus-dd1-build

Lane `marcus-dd1-build` (agy, Claude Opus 5.5 high, dominic). Brief:
`/tmp/brief-marcus-dd1-build-20261213.md`. Exact-head full Marcus book build for
draft PR #169 (*Marcus D.D1: verify the Appendix D prime table*). I was the sole worker.
I did not merge, undraft or review the PR.

## Starting state (checked first-hand)

- Worktree `/root/projects/formalize-everything/worktrees/marcus-x59-neon`: clean
  (`git status`; only ignored `.lake/` and `tools/__pycache__/`). No build was running.
- `git fetch origin`. Checked out `peter/marcus-dd1` tracking origin.
- **Starting HEAD = `df128c2b3acb6dd29b352f6a9ce50e9009bf7d8a`**. That was exactly the briefed
  head, and the branch had not advanced. PR #169 at that point: draft, OPEN, MERGEABLE, head `df128c2`.
- Pins: `lean-toolchain`, `lake-manifest.json` and `lakefile.toml` match `origin/main`
  (0-line diff). Lean `v4.36.0-rc2` (installed via elan), TauCeti `23caf731…`, Mathlib `1b1ccf4b…`.
  At 19:00 UTC, each of the 10 materialized packages in `.lake/packages` had git HEAD equal to its
  manifest rev and a clean tracked tree.
- `python3 -I tools/audit.py --root` → `Marcus.lean imports 92 modules`. It left
  `Marcus.lean` byte-identical.

## Build (step 1–2)

- Deleted only `books/marcus-number-fields/.lake/build` (1015 MB). Left `.lake/packages` and
  `.lake/cache` untouched.
- Command: `LEAN_NUM_THREADS=4 scripts/lake.sh build` from `books/marcus-number-fields`
  (pinned toolchain). I did not run `tools/clean_build.py`, `lake exe cache get`, `lake cache get` or any
  other fetch. The build log has 0 download, fetch or clone lines.
- **Exit 0** — `Build completed successfully (22099 jobs).` **Wall time 766 s** (12:46),
  2026-12-13 19:00:54 → 19:13:40 UTC. Max RSS 14.8 GB.
- 93 `Built Marcus…` lines, matching 93 compiled `.olean` files (92 `Marcus/**` modules plus
  root `Marcus.olean`). Nothing was replayed or restored for Marcus. `Marcus.AppD.Primes` was built
  in 18 s. 0 `error:` lines. Warnings: Mathlib module-system advisories, plus one pre-existing
  unused-section-variable warning in `Marcus/Ch8/PrincipalIdeal.lean:55`.

## Fidelity (step 3)

`python3 -I tools/check_fidelity.py --complete` → verbatim `253 records checked, 0 errors`, **exit 0**.

## Audit (step 4)

`python3 -I tools/audit.py` (as documented in README) → verbatim
`92 modules; 511 node declarations audited; 0 problems; 0 forbidden-token hits`, **exit 0**
(1 m 51 s). Before this run the counts were 91 modules and 507 declarations. The change is additive:
the new module `Marcus.AppD.Primes` and the four `D.D1` declarations.

## Axioms (explicit `#print axioms`, `lake env lean`, exit 0)

| Declaration | Axioms |
|---|---|
| `Marcus.D.D1.dd1Columns` | none |
| `Marcus.D.D1.dd1ColumnLengths` | none |
| `Marcus.D.D1.dd1Length` | none |
| `Marcus.D.D1.dd1_mem_iff` | propext, Classical.choice, Quot.sound |
| `Marcus.D.D1.dd1Entries_eq` | none |
| `Marcus.D.D1.dd1_mem_flag` | propext, Quot.sound |
| `Marcus.D.D1.dd1Flag_prime` | propext, Classical.choice, Quot.sound |
| `Marcus.D.D1.dd1Flag_iff` | propext, Classical.choice, Quot.sound |

All of these are subsets of {propext, Classical.choice, Quot.sound}: **PASS**. Headline signature:
`dd1_mem_iff : ∀ n, n ∈ dd1Entries ↔ n ≤ 6113 ∧ Nat.Prime n`; `dd1Length : dd1Entries.length = 797`.

## Sorry grep

`grep -rnwE "sorry|admit|native_decide" Marcus Marcus.lean` → **0 hits**. In
`Marcus/AppD/Primes.lean` alone: 0. The audit's comment-stripped forbidden-token scan (`sorry`, `admit`, `native_decide`,
`ofReduceBool`, `implemented_by`, `extern`, `axiom`, `unsafe`, `debug.skipKernelTC`) also found 0.

## Coverage (step 5, `tools/report.py`, exit 0)

| | Before (`df128c2` committed) | After (`8aecd67`) |
|---|---|---|
| Total covered | 252 / 253 | **253 / 253** |
| Main text | 190 / 191 | **191 / 191** |
| Exercise clusters | 62 / 62 | 62 / 62 |
| Partial / Open | 0 / 1 (`D.D1`) | 0 / 0 |
| Deltas | 90 equal / 73 stronger / 89 representation | 90 equal / 73 stronger / 90 representation |

The promotion is supported. `D.D1` is `covered` with `delta: representation` and `audit_ok: true`. Fidelity reported 0
errors, and the audit reported 0 problems. FIDELITY.md, PROGRESS.md, QUEUE.md and `audit/coverage.json` were regenerated.
I also updated the Marcus row of CATALOGUE.md to match.

## Build record / PDF status

- **`audit/build.json` was not changed.** It still records the clean-slate build of `6c2eff2`.
  That record is produced only by `tools/clean_build.py`, which the brief forbids because it runs cache downloads. PROGRESS.md therefore
  says honestly: `clean-slate build exit 0 at 6c2eff24ec29 (stale: Lean sources changed since)`.
  The in-place build above is the build evidence for this head.
- `python3 -I tools/paper.py --pdf` regenerated `preprint/generated/*.tex` (`covered 253 / 253`,
  fingerprint `0dbe41eaced496e3a130e748e87cecf241592750c0a1d0982b710ac55cbfe876`). It then exited 1 with
  verbatim `tectonic not found (set TECTONIC); nothing is installed by this script`.
- **The PDF engine is unavailable on dominic.** Checks: no `tectonic` on PATH, `TECTONIC` unset, and nothing at
  `~/.cache/codex-runtimes/.../tectonic/tectonic`. `pdflatex`, `xelatex`, `lualatex` and `latexmk` are absent. `kpsewhich` finds
  no `latex.ltx`, `article.cls`, `booktabs.sty`, `geometry.sty`, `hyperref.sty` or `amsmath.sty`. Only plain `tex`/`pdftex` are present.
- **`preprint/paper.pdf` is unchanged and stale** (sha256 `1059704efb6c9fe046afe187bd5a9405a7a49d02e670490e1ef33dc5fbbb4d65`).
  PROGRESS.md marks it `stale: preprint/paper.pdf does not reflect the current records/audit`. I did not fake a PDF.
  To produce the PDF, run `python3 -I tools/paper.py --pdf` and then `python3 -I tools/report.py` on a host with Tectonic.

## Hazard found during the lane (not a blocker for this head)

At about 19:33 UTC, after my build had finished, the sibling worktree `worktrees/marcus-tail-neon` was removed.
This worktree's `.lake/packages/*` are `git clone --shared` copies whose `objects/info/alternates` point into
`marcus-tail-neon/.../.lake/packages/*/.git/objects`. Because that path is gone, `git` in every
dependency package now fails with `fatal: bad object HEAD`, and `lake env` warns `repository has local changes`.

The working-tree sources are intact. No file outside `.lake`/`.git` changed after 18:55 UTC, and every
`.git/HEAD` still holds its manifest rev. The oleans built at 19:13 are also intact. The audit and axiom check
therefore elaborated correctly against them. Still, the golden lane's dependency git metadata is broken, and any
future Lake operation that inspects package git state may fail. I did not repair it, because a repair needs fetching or a
copy of objects. I tried to file it on the fleet contact route
(`~/projects/fleet-harness/reports/dominic-marcus-dd1-alternates-20261213-Qm7vXe.md`), but the write was refused:
`permission denied` for root in this session's sandbox. I did not work around that. This section is
the record. **Decision needed:** how to restore the package object stores (local re-seed, or an approved re-clone).

## Commits / PR

- `8aecd677353b527cfb5d893f479af61a6a548f4e` contains the generated outputs: `audit/audit.json`,
  `audit/coverage.json`, FIDELITY/PROGRESS/QUEUE, `preprint/generated/*.tex`,
  `tools/generated/Audit.lean` and CATALOGUE.md. No Lean source or pin changed: the diff against `df128c2` is empty for
  `Marcus/`, `Marcus.lean`, `lean-toolchain`, `lake-manifest.json` and `lakefile.toml`.
  It was pushed, and `gh pr view 169` then showed head `8aecd67`, **isDraft true, MERGEABLE, OPEN**.
- Final head: the commit that adds this DONE file (on top of `8aecd67`). Its SHA is in the pushed
  branch and PR #169, and was confirmed after push.
- Crossed review of the eventual exact head is appointed after this DONE, not by this lane.

## Disk

`/` had 114 G free before the build, after it, and at the end (48 % used). That is above the 100 GB floor.
`/mnt/HC_Volume_107098187` had 517 G free.
