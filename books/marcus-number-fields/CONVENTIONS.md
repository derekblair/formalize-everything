# Conventions — Marcus formalization

These rules hold for every file under `Marcus/` and every record under `fidelity/`. The bar
(brief, FE #154):

* zero `sorry`, `admit` and `native_decide` in landed modules;
* `#print axioms` on node theorems ⊆ {`propext`, `Classical.choice`, `Quot.sound`};
* a clean build, exit 0, on the pinned toolchain;
* statement fidelity as its own artifact: every reused upstream lemma that differs from the
  book is named, never hidden.

## 1. Modules

* One folder per part: `Marcus/Ch1/` … `Marcus/Ch8/`, `Marcus/AppA/`, `Marcus/AppB/`,
  `Marcus/AppC/`. Hard nodes are separate units under `Marcus/Hard/<Unit>/`.
* Plain Lean files (no `module` keyword). Import `Mathlib` (or narrower Mathlib modules) and the
  specific TauCeti modules you use, for example
  `import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber`.
* A file may import other `Marcus` files of **its own unit** only. Only the integrator edits the
  root `Marcus.lean`, the lakefile and the manifest.
* Check one file: `scripts/lake.sh env lean Marcus/Ch2/Foo.lean` (from the book directory). This
  is read-only and needs every import already built. Build a module and its imports with
  `scripts/lake.sh build Marcus.Ch2.Foo`. Build commands are serialized by a lock, so expect
  to wait when another session is building.
* The oleans for Mathlib and for TauCeti's `NumberTheory`, `FieldTheory` and `RingTheory` trees
  are already present. A TauCeti module outside those trees is fetched from TauCeti's cache by
  `scripts/lake.sh build <TauCeti.Module>`.

## 2. Declarations and names

* Everything lives in `namespace Marcus`. The node's main declaration carries the node id, with
  `.` kept as a namespace separator:
  `T1` → `Marcus.T1`, `T1.C1` → `Marcus.T1.C1`, `T4p.C` → `Marcus.T4p.C`,
  `C2.D1` → `Marcus.C2.D1`, `A.D1` → `Marcus.A.D1`, `C.L2` → `Marcus.C.L2`,
  `C8.F1` → `Marcus.C8.F1`, `X33` → `Marcus.X33`.
* A node with several printed parts can use `Marcus.T2.a`, `Marcus.T2.b`, …; list every part in
  the fidelity record. Helper lemmas are `private`, or live in the unit's namespace
  `Marcus.Aux.<unit>` (for example `Marcus.Aux.ch2a`, `Marcus.Aux.hard_fermat`); they never
  carry a node name.
* All units are imported together by `Marcus.lean`, so nothing global may clash. Never write an
  anonymous top-level `instance : C T`, because its generated name collides across files: name
  it inside the unit namespace, or use `local instance`, `attribute [local instance]` or `haveI`.
  No global `@[simp]`, notation or macros on helpers; use local or scoped versions.
* Docstring of each node declaration: first line
  `` **`T1`** — Marcus, Theorem 1 (p. 9). `` followed by one to three lines saying, in your own
  words, what the Lean statement asserts. Do **not** copy proofs or exposition from the book;
  keep statements brief (README "copyright discipline").
* Forbidden anywhere in `Marcus/`: `sorry`, `admit`, `native_decide`, `decide +native`,
  `Lean.ofReduceBool`, `axiom`, `unsafe`, `@[implemented_by]`, `@[extern]`, `opaque` used to
  hide a proof, and `set_option debug.skipKernelTC`. Raise `maxHeartbeats` only locally, with
  a comment, and never above `1000000`.
* A node statement must say what the book says. Do not settle for a vacuous restatement, a
  hypothesis that assumes the conclusion, or a hypothesis that cannot be satisfied (check
  satisfiability when a hypothesis is unusual). If you can only prove less than Marcus, record
  the node as `partial` (§4) and name exactly what is missing.

## 3. Global representation conventions (stated once in FIDELITY.md, not repeated as deltas)

| Id | Marcus | Lean |
|---|---|---|
| G1 | number field = subfield `K ⊂ ℂ` with `[K:ℚ] < ∞` | an abstract field `K` with `[Field K] [NumberField K]`; embeddings into ℂ as `K →+* ℂ`; places as `NumberField.InfinitePlace K` |
| G2 | `𝔸` = algebraic integers in ℂ; number ring `R = 𝔸 ∩ K` | `IsIntegral ℤ x`; `𝓞 K` (`NumberField.RingOfIntegers K`) |
| G3 | `ω = ω_m = e^{2πi/m}` | a primitive root `ζ` (`IsPrimitiveRoot ζ m`) in `CyclotomicField m ℚ`, or in any `K` with `[IsCyclotomicExtension {m} ℚ K]` |
| G4 | ideals of `R`; primes are nonzero primes; `‖I‖ = |R/I|` | `Ideal (𝓞 K)`; `P.IsPrime ∧ P ≠ ⊥` or `P.IsMaximal`; `Ideal.absNorm` |
| G5 | `Q` lies over `P`; `e(Q|P)`, `f(Q|P)` | `Q.LiesOver P` or `P = Q.comap (algebraMap R S)`; `Ideal.ramificationIdx`, `Ideal.inertiaDeg` |
| G6 | Galois theory of subfields of ℂ (App. B) | `IsGalois K L`, `L ≃ₐ[K] L`, `IntermediateField` |
| G7 | "for all `s > 1`" for real `s` | Mathlib/TauCeti `LSeries`/zeta are functions of `s : ℂ`; real `s > 1` is the restriction to `s = (x : ℂ)` with `1 < x` |

A difference *beyond* these conventions is a delta and must appear in the fidelity record.

## 4. Fidelity records: `fidelity/<unit>.json`

Each unit writes one JSON array with one object per node of the unit:

```json
{
  "id": "T21",
  "status": "covered",
  "decls": ["Marcus.T21"],
  "delta": "stronger",
  "lean_summary": "For a Dedekind extension S/R of number rings and a nonzero prime P of R, Σ e(Q|P) f(Q|P) over primes Q of S above P equals [L:K].",
  "delta_note": "The Lean theorem is stated for Dedekind domains R ⊆ S with finite separable fraction-field extension, which contains Marcus's number-ring case. The upstream lemma `Ideal.sum_ramification_inertia` is stated in that generality.",
  "upstream": ["Ideal.sum_ramification_inertia"],
  "gap": ""
}
```

Field rules (checked by `python3 -I tools/check_fidelity.py`):

* `status` is one of:
  * `covered`: the Lean declarations prove Marcus's statement;
  * `partial`: they prove a strictly weaker statement (a special case, or fewer conclusions);
  * `open`: nothing is proved.
* `delta` is one of:
  * `equal`: the same statement up to G1–G7;
  * `stronger`: the Lean statement implies Marcus's (more general, or with more conclusions);
  * `representation`: equivalent, but formulated differently beyond G1–G7, for example as a
    group isomorphism rather than "free abelian group on …";
  * `weaker`: only for `partial`;
  * `none`: only for `open`.
* `covered` requires `delta` ∈ {`equal`, `stronger`, `representation`}, non-empty `decls`,
  `lean_summary`, and a `delta_note` unless the delta is `equal`.
* `partial` requires `delta` = `weaker`, non-empty `decls`, `lean_summary` and `gap`.
* `open` requires `delta` = `none` and `gap`.
* `gap` names exactly what is missing (which statement, which hypothesis, which upstream
  result is absent), precisely enough to act on.
* `upstream` lists the Mathlib/TauCeti declarations the proof rests on. When one of them
  differs from the book's statement (stronger hypotheses, different normalization, a different
  but equivalent object), say so in `delta_note`.
* Definition nodes (`…D…`) are covered by a correspondence theorem named after the node. It
  identifies the upstream object with Marcus's definition, for example
  `Marcus.C3.D? : (Ideal.absNorm I : ℕ) = Nat.card (𝓞 K ⧸ I)`. If the book's notion has no
  upstream counterpart, add a `def`/`abbrev` in `Marcus` and prove its characterizing property.
* The Appendix D prime table `D.D1` is not mathematical and stays `open` unless it is proved
  without `native_decide`.
* `transcription_issue` (optional): set when the dossier's transcription of the statement is
  false or ill-formed as written. It states the defect, with a counterexample when the
  transcription is false, and which reading was formalized instead. The node's status is then
  judged against that reading. Such nodes are listed separately in `FIDELITY.md` and in the
  paper, so that they can be re-checked against the printed book.

The integrator merges these records with `nodes/nodes.json` (Marcus's wording) and the Lean
signatures from the audit into `FIDELITY.md`.
