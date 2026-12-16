# Crossed review · PR #209 · Atiyah–Macdonald exercises 10.8 and 11.5

**Verdict: PASS.** Every claim checked below holds. There are no blocking
defects. Three non-blocking notes are at the end.

- PR: [#209](https://github.com/derekblair/formalize-everything/pull/209),
  draft, branch `am-exercises6-opus`, author lane on nibbles.
- Reviewed head `6f55fd49212b3a97f93f4579a3cc4a7029d503dc` over main
  `3a6a07da2f1226efa8351217c4bf90606ab34196` (the PR #208 merge).
- Reviewer: Claude Opus 5.5 in Claude Code on dominic, 2026-12-16, branch
  `am-exercises6-review-opus`. This is a review only. Nothing was merged or
  pushed to the PR branch, and no tracked file was edited.

## Head and diff

- The worktree HEAD, the PR `headRefOid` and `origin/am-exercises6-opus` are
  all `6f55fd49`. The tree was clean. GitHub reports the PR as mergeable,
  with no status checks.
- The diff against `3a6a07d` has 9 files, +1,187/−63, all in this book
  directory. `git diff --check 3a6a07d` is clean. No added Lean line is
  longer than 100 characters.
- Commits after the verified proof revision `3f891d1` touch only
  `PROGRESS.md` and `DONE-am-exercises6-opus.md`.

## 1. Fresh build

Setup:

- The prepared `.lake` symlink pointed to
  `/mnt/HC_Volume_107098187/projects/formalize-everything/am-exercises6-lake`.
  That directory was empty, and this session's sandbox cannot write there.
  So the symlink was replaced by a real `.lake` directory inside the worktree.
  The worktree is a bind mount of the same `/mnt` volume, so the root
  filesystem was not used. The old target directory is still there, empty.
- The dependency packages were copied from the existing dominic checkout
  `worktrees/humphreys-ch5-codex/books/humphreys-lie-algebras/.lake/packages`.
  All ten package HEADs equal the revisions in `lake-manifest.json`, and
  their trees are clean. Mathlib `1b1ccf4b` had built `.olean` files for all
  8,696 of its modules. Nothing was installed or downloaded.

Run from this directory, with no `.lake/build` present:

```sh
LEAN_NUM_THREADS=2 lake build --no-cache
```

Result, with Lean 4.36.0-rc2 and Lake 5.0.0-src+b35cb10:

- `Build completed successfully (7662 jobs).`, exit 0, wall time 3 min 28 s.
- 126 `Built AtiyahMacdonald.*` lines, one for every book module including
  the root. No dependency module was built.
- 0 warnings and 0 errors in the log. All 126 book `.olean` files were
  written during this run.
- New modules: `CompletionsConvergent` 8.5 s, `Chapter10Grothendieck` 2.2 s.

The job count and module count match the author's claim exactly.

## 2. Axioms

This audit was written independently of the author's `#print axioms`
replay. It calls `Lean.collectAxioms` on every constant whose module is
under `AtiyahMacdonald` and runs with `lake env lean -j1` after
`import AtiyahMacdonald`.

| Measure | Result |
|---|---|
| Constants audited | 2,351 |
| Private constants | 634 |
| Modules with constants | 125 |
| Union of axioms | `propext`, `Classical.choice`, `Quot.sound` |
| Constants with any other axiom | 0 |

| Changed module | Constants | Author's table |
|---|---:|---:|
| CompletionsConvergent | 85 | 85 |
| Chapter10Grothendieck | 14 | 14 |
| Chapter10Hilbert | 106 | 106 |
| Chapter10Samuel | 28 | 28 |
| Chapter10Pole | 13 | 13 |

`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for:

- `Completions.Convergent.exercise10_8`, `Convergent.flat` and
  `Convergent.completion`
- `Chapter10.GradedData.grothendieckSeries`, `GradedData.hilbertSerreGroup`,
  `GradedData.hilbertSerre` and `AdditiveWeight.ofAdditive`

The toolchain's `leanchecker` replayed the five changed modules through the
kernel. Each one exited 0.

The base count of 2,219 and the +132 delta were not re-derived. The
absolute counts at head were.

## 3. Source scan

- All 126 tracked Lean files are free of `sorry`, `admit`, `native_decide`
  and `sorryAx`, and no `axiom` token appears anywhere.
- None of them contains `skipKernelTC` or other `debug.` options,
  `implemented_by`, `extern`, `csimp`, `unsafe`, `ofReduceBool`, `addDecl`,
  `run_cmd`, `#eval`, or a custom `elab`, `macro` or `syntax`. The only
  `set_option` is `linter.unusedSectionVars`.
- The root file imports 122 modules directly. `Chapter07Jets`,
  `Chapter10Drop` and `Chapter10Growth` come in transitively, and all 125
  module files were built.

## 4. Statement fidelity

### Source used

**S1 is not available on dominic.** The search was:

- no PDF named like Atiyah or Macdonald on the root filesystem or the
  `/mnt` volume, except the copy below
- no file of S1's exact size, 2,883,599 bytes, on either disk
- the handoff location `dropbox:FleetHarness/Agents/Bunny/` no longer holds
  `AtiyahMacDonald.pdf`, and nothing matched in `FleetHarness/Agents` down to
  depth 4

The wording was instead checked against another local copy:
`/root/projects/formalize-everything/tasks/coverage-codex-20261022/research_notes/Primary decomposition coverage/atiyah-macdonald-scan-0.pdf`.
It has 137 pages and 6,050,854 bytes, with MD5
`62345f0b39f5e2eb8be95b3dc8050a26`. **By hash it is not S1.** Its pages
match the S1 inventory exactly where this review used them: 10.7 starts on
printed page 114 (PDF 123), 10.8 on 115 (PDF 124) and 11.5 on 126 (PDF 135).

### 10.8

The printed exercise defines:

- `A`, the local ring of the origin in ℂⁿ, that is, the rational functions
  `f/g` with `g(0) ≠ 0`
- `B`, the power series converging in some neighbourhood of the origin
- `C`, the formal power series, so that `A ⊂ B ⊂ C`

It asks to show that `B` is local and that its completion for the maximal
ideal topology is `C`. Then, assuming `B` Noetherian, it asks to prove that
`B` is `A`-flat. The hint in this copy is "Chapter 3, Exercise 17, and
Exercise 7 above".

```lean
theorem exercise10_8 (n : ℕ) :
    IsLocalRing (series n) ∧
      Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (series n)) (series n) ≃ₐ[series n]
        MvPowerSeries (Fin n) ℂ) ∧
      Function.Injective (algebraMap (Origin n) (series n)) ∧
      (IsNoetherianRing (series n) → Module.Flat (Origin n) (series n))
```

Each point below was checked in Lean on the built library. The checks are
`rfl` or named lemmas.

- **A.** `Origin n` is `Localization.AtPrime (idealOfVars (Fin n) ℂ)`.
  `mem_idealOfVars` shows that this ideal is the set of polynomials with
  `p(0) = 0`. Since `ℂ[z]` is a domain, this is the ring of `f/g` with
  `g(0) ≠ 0`.
- **B.** `f ∈ series n` holds exactly when some neighbourhood `U` of `0` in
  `ℂⁿ` has `α ↦ f_α z^α` summable at every `z ∈ U` (`Iff.rfl`). Unordered
  summability in ℂ is absolute convergence. Absolute convergence near the
  origin is the usual definition of the convergent power series ring
  ℂ{z₁, …, zₙ}, since every neighbourhood of `0` contains a polydisc and
  every polydisc is a neighbourhood. So the modelling choice is faithful. It
  is disclosed in the module, QUEUE.md and PROGRESS.md.
- **B → C** is the subalgebra inclusion (`rfl`). So `≃ₐ[series n]` makes
  the isomorphism compatible with the natural maps `B → B̂` and `B → C`.
  `AdicCompletion` of the maximal ideal is the completion for the 𝔪-adic
  topology.
- **A → B** extends the inclusion `ℂ[z] ⊂ B` (`algebraMap_origin`) and is
  injective. The `Module A B` in the flatness clause is `Algebra.toModule`
  of this map (`rfl`).
- **Flatness hypothesis.** The clause has exactly the printed hypothesis,
  `IsNoetherianRing B`, as an implication. Nothing is added or dropped, and
  `n` is arbitrary.
- **Proof route.** The proof follows the printed hint as read in this copy:
  10.7 makes `B̂ ≅ C` faithfully flat over `B`, and 3.17 descends flatness.
  On this copy the author's open question about the hint is settled. The
  hint names Exercise 7 above, not (10.14), and PROGRESS.md no longer
  credits (10.14) to the hint.

**Judgement:** faithful, not weakened, conclusion not trivial.

### 11.5

The printed text reads "Reformulate (11.1) in terms of the Grothendieck
group K(A₀) (Chapter 7, Exercise 25)". In this copy the 5 carries an extra
stroke, as if corrected to 6 by hand. In the S1 inventory, 7.25 is the openness of flat
finite-type spectral maps, and `K(A)` is built in 7.26. The author's note
on the cross-reference is correct.

```lean
theorem grothendieckSeries [Fintype ι] (D : GradedData R M ι) (acc : D.GradedACC) :
    (∃ N, ∀ n ≥ N, convolve (∏ i, (1 - Polynomial.X ^ D.wt i))
      (fun n => KGroup.of (D.component n)) n = 0) ∧
    ∀ (l : FGModule R → ℤ) (h : KGroup.Additive (finiteClass R) l),
      (∀ n, KGroup.lift l h (KGroup.of (D.component n)) = l (D.component n)) ∧
      ∃ p : Polynomial ℤ, (PowerSeries.mk fun n => l (D.component n)) *
        ∏ i, (1 - PowerSeries.X ^ D.wt i) = p
```

Here `{R M : Type u}` and `[IsNoetherianRing R]`.

- **Hypotheses** are those of `hilbertSerre` (11.1): the same `GradedData`
  interface, `GradedACC`, a Noetherian degree-zero ring and finitely many
  generators. Nothing is added except the universe note below.
- **K(A₀)** is `Chapter07.Grothendieck R`, the quotient `C/D` of 7.26 over
  finitely generated modules. `γ(Mₙ)` is `KGroup.of (D.component n)`.
- **The K(A₀)[t] claim.** `K(A₀)` is only a group, so `K(A₀)⟦t⟧` is a
  `ℤ[t]`-module. "Lies in `K(A₀)[t]`" means finitely many nonzero
  coefficients, and the first clause states exactly that. `convolve_apply`
  proves that the action is the coefficient formula `∑ pᵢ • a_{n−i}`, so the
  product is genuine and the clause is not trivial. It is proved through
  `hilbertSerreGroup` with the class map as the weight.
- **Universality.** The second clause recovers 11.1 for every integer-valued
  additive `λ` through `λ₀ = KGroup.lift`.
- **No weakening of 11.1.** After the refactor, the statements of
  `hilbertSerre`, `hilbertFunction`, `regularPole` and
  `filtrationPolynomial` change only from `AdditiveWeight R M` to
  `AdditiveWeight R M ℤ`. That is the same structure at `G = ℤ`.

**Judgement:** faithful. The conclusion is the reformulation the exercise
asks for and is not trivial.

## 5. Counts

The end-of-chapter tables in QUEUE.md were parsed independently. They have
217 rows, numbered 1 to N without gaps in every chapter, and the totals
match the inventory.

| Chapter | Proved | Counterexample or correction | Queued | Total |
|---|---:|---:|---:|---:|
| 1 | 26 | 2 | 0 | 28 |
| 2 | 28 | 0 | 0 | 28 |
| 3 | 28 | 2 | 0 | 30 |
| 4 | 22 | 1 | 0 | 23 |
| 5 | 33 | 2 | 0 | 35 |
| 6 | 12 | 0 | 0 | 12 |
| 7 | 26 | 1 | 0 | 27 |
| 8 | 6 | 0 | 0 | 6 |
| 9 | 8 | 1 | 0 | 9 |
| 10 | 12 | 0 | 0 | 12 |
| 11 | 7 | 0 | 0 | 7 |
| **Total** | **208** | **9** | **0** | **217** |

The correction counted in Chapter 9 is exercise 9.1, marked "Proved with
correction". The table agrees with:

- the DONE table
- the QUEUE.md chapter headers
- the PROGRESS.md chapter lines and its summary, "208 proved, 9 with
  counterexamples and 0 queued out of 217"

The rows for 10.8 and 11.5 are now Proved, and the Lean names they cite
exist.

## Non-blocking notes

1. **Universe.** `grothendieckSeries` puts `R` and `M` in one universe,
   because `K(A₀)` is built from modules whose carriers live in `R`'s
   universe. `hilbertSerre` has no such restriction. No mathematical content
   is lost: the book has no universes, and lifting both types to a common
   universe recovers the general case. But the 11.5 docstring, QUEUE row and
   PROGRESS entry do not say so, while 10.5 and 7.26 document their universe
   conventions. One sentence of disclosure would fix this.
2. **Numbering.** The QUEUE row for 11.5 says "11.1 and 11.4 follow as the
   integer case". This means text results (11.1) and (11.4), but it sits in
   a table of exercise numbers, where 11.1 and 11.4 are other exercises.
   Writing "(11.1) and (11.4)" would avoid the misreading.
3. **S1 is still unchecked.** This review could not use S1 either. The
   wording of both exercises was confirmed on a non-S1 copy whose pagination
   matches S1.

## Evidence on dominic

These files are kept untracked in this book's `.lake/review-logs/`:

- `build.log`: the full build output and resource summary
- `ReviewAudit.lean` and `audit.log`: the axiom audit
- `ReviewInstances.lean` and `instances.log`: the instance and meaning checks
- `leanchecker-changed.log`: the kernel replay

PASS
