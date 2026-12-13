import Humphreys.Ch2.KillingForm5
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import TauCeti.Algebra.Lie.CompleteReducibility
import TauCeti.Algebra.Lie.Dual
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.Killing.DualBasis
import TauCeti.Algebra.Lie.Killing.InvariantForm
import TauCeti.Algebra.Lie.Killing.JordanDecomposition.Representation
import TauCeti.Algebra.Lie.Orthogonal.Killing
import TauCeti.Algebra.Lie.Orthogonal.TypeB.Killing
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Reductive.CompleteReducibility
import TauCeti.Algebra.Lie.Schur
import TauCeti.Algebra.Lie.Submodule.Decomposition
import TauCeti.Algebra.Lie.Symplectic.Killing

/-!
# Humphreys, Chapter II, §6 — Complete Reducibility of Representations (pp. 25–31)

Formalization of J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*
(Springer GTM 9, 1972; 3rd printing, revised, 1980), Chapter II, §6:

- **§6.1 Modules (pp. 25–27):** `L`-module axioms `(M1)–(M3)`, irreducibility (zero space excluded,
  matching Mathlib's `LieModule.IsIrreducible`), complete reducibility (`IsCompletelyReducible`),
  **Schur's Lemma (§6.1)** (`schurs_lemma`, reusing `TauCeti.exists_forall_apply_eq_smul` and
  `TauCeti.LieModule.bijective_of_ne_zero`), module operations (quotients, direct sums, dual `V*`,
  tensor product `V ⊗ W`, `Hom(V, W) ≃ V* ⊗ W`), and adjoint module irreducibility / complete
  reducibility for simple / semisimple `L`.
- **§6.2 Casimir element of a representation (pp. 27–28):** Trace form `β(x, y) = Tr(φ(x) φ(y))`,
  nondegeneracy for faithful `φ` on semisimple `L`, Casimir operator `c_φ(β) = ∑ φ(x_i) φ(y_i)`
  (basis-independent, commutes with `φ(L)`, `Tr(c_φ) = dim L`, scalar `(dim L / dim V) • id` when
  faithful and irreducible), explicit `sl(2, F)` on `F²` example (`(3/2) I₂`), and non-faithful
  reduction via `L = ker φ ⊕ L'`.
- **§6.3 Weyl's Theorem (pp. 28–29):** **Lemma 6.3** (`φ(L) ≤ sl(V)` and trivial action on 1-dim
  modules) and **Theorem 6.3 (Weyl)** (every finite-dimensional module of a semisimple Lie algebra
  is completely reducible, reusing `TauCeti.exists_isCompl_of_isKilling` and
  `TauCeti.exists_isInternal_isIrreducible_of_isKilling`).
- **§6.4 Preservation of Jordan decomposition (pp. 29–30):** **Theorem 6.4** (semisimple linear
  `L ≤ gl(V)` contains the usual Jordan parts of all its elements, coinciding with abstract Jordan
  decomposition) and **Corollary 6.4** (for ANY finite-dimensional representation `φ : L → gl(V)`
  of semisimple `L`, `φ(x_s) + φ(x_n)` is the usual Jordan decomposition of `φ(x)`).
- **Exercises 6.1–6.9 (pp. 30–31):** All 9 exercises formalized, with **Fidelity Hold #1 (`Ex. 6.5(b)`)**:
  kernel-proved counterexample at `D₁ = o(2, F)` (1-dim abelian, not semisimple) alongside the
  repaired theorem for `A_ℓ, B_ℓ, C_ℓ` (`ℓ ≥ 1`) and `D_ℓ` (`ℓ ≥ 2`).
-/

open Matrix LieAlgebra LieModule Module Module.End
open HumphreysCh1
open scoped TensorProduct DirectSum

namespace HumphreysCh2

open scoped HumphreysCh1.AssocLie

/-! ## §6.1 Modules (pp. 25–27) -/

section Sec6_1

variable {F : Type*} [Field F]

/-- **Humphreys §6.1 (p. 25):** A finite-dimensional `L`-module `V` is **completely reducible**
if it is an internal direct sum of finitely many irreducible `L`-submodules. -/
def IsCompletelyReducible (F : Type*) [Field F] (L : Type*) [LieRing L] [LieAlgebra F L]
    (V : Type*) [AddCommGroup V] [Module F V] [LieRingModule L V] [LieModule F L V] : Prop :=
  ∃ (k : ℕ) (W : Fin k → LieSubmodule F L V),
    DirectSum.IsInternal (fun i => (W i).toSubmodule) ∧
    ∀ i, LieModule.IsIrreducible F L (W i)

/-- **Humphreys §6.1 (p. 25):** Zero-dimensional spaces are NOT irreducible `L`-modules
(matching Humphreys's italicized convention on p. 25). -/
theorem not_isIrreducible_of_subsingleton {L V : Type*} [LieRing L] [LieAlgebra F L]
    [AddCommGroup V] [Module F V] [LieRingModule L V] [LieModule F L V] [Subsingleton V] :
    ¬ LieModule.IsIrreducible F L V := by
  intro h
  have := LieModule.nontrivial_of_isIrreducible F L V
  exact false_of_nontrivial_of_subsingleton V

/-- **Schur's Lemma (§6.1, p. 26):** Let `φ : L → gl(V)` be a finite-dimensional irreducible
representation over an algebraically closed field `F`. Then every `L`-module endomorphism of `V`
(equivalently, every `f ∈ End V` commuting with `φ(L)`) is a scalar multiple of `id`, and
`dim Hom_L(V, V) = 1`. Moreover, any nonzero `L`-module homomorphism between irreducible modules
is an isomorphism. -/
theorem schurs_lemma [IsAlgClosed F] {L V : Type*} [LieRing L] [LieAlgebra F L]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LieRingModule L V] [LieModule F L V] [LieModule.IsIrreducible F L V] :
    (∀ f : V →ₗ⁅F,L⁆ V, ∃ c : F, ∀ v : V, f v = c • v) ∧
    (∀ f : Module.End F V, (∀ (x : L) (v : V), f ⁅x, v⁆ = ⁅x, f v⁆) →
      ∃ c : F, f = c • (1 : Module.End F V)) ∧
    Module.finrank F (V →ₗ⁅F,L⁆ V) = 1 := by
  refine ⟨fun f => TauCeti.exists_forall_apply_eq_smul F L V f, fun f hf => ?_,
    TauCeti.LieModule.finrank_lieModuleHom_self F L V⟩
  let fHom : V →ₗ⁅F,L⁆ V := { f with map_lie' := fun {x v} => hf x v }
  obtain ⟨c, hc⟩ := TauCeti.exists_forall_apply_eq_smul F L V fHom
  exact ⟨c, LinearMap.ext fun v => hc v⟩

/-- **Schur's Lemma (homomorphism form, §6.1):** Any nonzero `L`-module homomorphism between
irreducible `L`-modules is bijective (hence an `L`-module isomorphism). -/
theorem schurs_lemma_bijective {L V W : Type*} [LieRing L] [LieAlgebra F L]
    [AddCommGroup V] [Module F V] [LieRingModule L V] [LieModule F L V]
    [AddCommGroup W] [Module F W] [LieRingModule L W] [LieModule F L W]
    [LieModule.IsIrreducible F L V] [LieModule.IsIrreducible F L W]
    {f : V →ₗ⁅F,L⁆ W} (hf : f ≠ 0) :
    Function.Bijective f :=
  TauCeti.LieModule.bijective_of_ne_zero hf

/-- **Humphreys §6.1 (p. 27):** Natural `L`-module isomorphism `V* ⊗ W ≃ₗ⁅F,L⁆ Hom_F(V, W)` for
finite-dimensional `V`. -/
noncomputable def dualTensorHomLieEquiv {L V W : Type*} [LieRing L] [LieAlgebra F L]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LieRingModule L V] [LieModule F L V]
    [AddCommGroup W] [Module F W] [LieRingModule L W] [LieModule F L W] :
    (Module.Dual F V ⊗[F] W) ≃ₗ⁅F,L⁆ (V →ₗ[F] W) :=
  { dualTensorHomEquiv F V W with
    map_lie' := fun {x t} => by
      induction t using TensorProduct.inductionOn with
      | tmul f w =>
        ext v
        change dualTensorHom F V W (⁅x, f⁆ ⊗ₜ[F] w + f ⊗ₜ[F] ⁅x, w⁆) v =
          ⁅x, dualTensorHom F V W (f ⊗ₜ[F] w) v⁆ -
            dualTensorHom F V W (f ⊗ₜ[F] w) ⁅x, v⁆
        simp only [map_add, LinearMap.add_apply, dualTensorHom_apply,
          Module.Dual.lie_apply, neg_smul, lie_smul]
        abel
      | add t1 t2 h1 h2 =>
        change dualTensorHomEquiv F V W ⁅x, t1 + t2⁆ = ⁅x, dualTensorHomEquiv F V W (t1 + t2)⁆
        have hl1 : ⁅x, t1 + t2⁆ = ⁅x, t1⁆ + ⁅x, t2⁆ := lie_add x t1 t2
        have hl2 : ⁅x, dualTensorHomEquiv F V W t1 + dualTensorHomEquiv F V W t2⁆ =
            ⁅x, dualTensorHomEquiv F V W t1⁆ + ⁅x, dualTensorHomEquiv F V W t2⁆ := lie_add x _ _
        rw [hl1, LinearEquiv.map_add, LinearEquiv.map_add, hl2]
        exact congrArg₂ (· + ·) h1 h2 }

/-- **Humphreys §6.1 (p. 26):** A simple Lie algebra `L` is an irreducible `L`-module under the
adjoint representation. -/
theorem isIrreducible_ad_of_isSimple {L : Type*} [LieRing L] [LieAlgebra F L]
    [LieAlgebra.IsSimple F L] :
    LieModule.IsIrreducible F L L := by
  have h : IsSimpleOrder (LieSubmodule F L L) := inferInstance
  exact ⟨h.eq_bot_or_eq_top⟩

/-- **Humphreys §6.1 (p. 26):** A finite-dimensional semisimple Lie algebra `L` (`char F = 0`)
is completely reducible as an adjoint `L`-module (by Theorem 5.2). -/
theorem isCompletelyReducible_ad_of_hasTrivialRadical [CharZero F] {L : Type*}
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L] :
    IsCompletelyReducible F L L := by
  obtain ⟨t, Ls, hsimple, hint, -, -, -⟩ := theorem_5_2 (F := F) (L := L)
  refine ⟨t, Ls, hint, fun i => ?_⟩
  have hsi : LieAlgebra.IsSimple F (Ls i) := hsimple i
  have hnt : Nontrivial (Ls i) := hsi.nontrivial
  apply LieModule.IsIrreducible.mk
  intro N hN
  -- `N : LieSubmodule F L (Ls i)` corresponds to an ideal `N'` of `Ls i` (restricting `L`-action to `Ls i`)!
  let N' : LieIdeal F (Ls i) :=
    { N.toSubmodule with
      lie_mem := fun {a b} hb => N.lie_mem (x := (a : L)) hb }
  have hN'ne : N' ≠ ⊥ := by
    intro hbot; apply hN; rw [eq_bot_iff]; intro u hu
    have hu' : u ∈ N' := hu
    rw [hbot, LieSubmodule.mem_bot] at hu'
    rw [LieSubmodule.mem_bot]; exact hu'
  have hN'top : N' = ⊤ := (hsi.eq_bot_or_eq_top N').resolve_left hN'ne
  rw [eq_top_iff]; intro u _
  have hu' : u ∈ N' := hN'top ▸ trivial
  exact hu'

end Sec6_1

/-! ## §6.2 Casimir element of a representation (pp. 27–28) -/

section Sec6_2

variable {F : Type*} [Field F]

/-- **Humphreys §6.2 (p. 27):** The trace form `β(x, y) = Tr(φ(x) ∘ φ(y))` associated to a
finite-dimensional representation `φ : L → gl(V)`. -/
noncomputable def repTraceForm {L V : Type*} [LieRing L] [LieAlgebra F L]
    [AddCommGroup V] [Module F V] (φ : L →ₗ⁅F⁆ Module.End F V) :
    LinearMap.BilinForm F L :=
  LinearMap.mk₂ F (fun x y => LinearMap.trace F V (φ x * φ y))
    (fun x1 x2 y => by rw [map_add, add_mul, map_add])
    (fun c x y => by rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul])
    (fun x y1 y2 => by rw [map_add, mul_add, map_add])
    (fun c x y => by rw [map_smul, mul_smul_comm, map_smul, smul_eq_mul])

@[simp]
theorem repTraceForm_apply {L V : Type*} [LieRing L] [LieAlgebra F L]
    [AddCommGroup V] [Module F V] (φ : L →ₗ⁅F⁆ Module.End F V) (x y : L) :
    repTraceForm φ x y = LinearMap.trace F V (φ x * φ y) := rfl

/-- The trace form `β(x, y) = Tr(φ(x) φ(y))` is symmetric and associative. -/
theorem repTraceForm_isSymm_and_associative {L V : Type*} [LieRing L] [LieAlgebra F L]
    [AddCommGroup V] [Module F V] (φ : L →ₗ⁅F⁆ Module.End F V) :
    LinearMap.IsSymm (repTraceForm φ) ∧
    (repTraceForm φ).lieInvariant L ∧
    ∀ x y z : L, repTraceForm φ ⁅x, y⁆ z = repTraceForm φ x ⁅y, z⁆ := by
  have hsym : LinearMap.IsSymm (repTraceForm φ) :=
    ⟨fun x y => LinearMap.trace_mul_comm F (φ x) (φ y)⟩
  have hassoc : ∀ x y z : L, repTraceForm φ ⁅x, y⁆ z = repTraceForm φ x ⁅y, z⁆ := fun x y z => by
    simp only [repTraceForm_apply, LieHom.map_lie]
    exact trace_lie_mul_eq (φ x) (φ y) (φ z)
  have hinv : (repTraceForm φ).lieInvariant L := by
    intro x y z
    rw [← hassoc y x z, ← lie_skew y x, map_neg, LinearMap.neg_apply, neg_neg]
  exact ⟨hsym, hinv, hassoc⟩

/-- **Humphreys §6.2 (p. 27):** If `L` is semisimple (`char F = 0`, `IsAlgClosed F`) and
`φ : L → gl(V)` is a faithful finite-dimensional representation, then the trace form
`β(x, y) = Tr(φ(x) φ(y))` is nondegenerate. -/
theorem repTraceForm_nondegenerate [CharZero F] [IsAlgClosed F] {L V : Type*}
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (φ : L →ₗ⁅F⁆ Module.End F V) (hfaith : Function.Injective φ) :
    (repTraceForm φ).Nondegenerate := by
  obtain ⟨hsym, -, hassoc⟩ := repTraceForm_isSymm_and_associative φ
  rw [LinearMap.BilinForm.Nondegenerate, hsym.isRefl.nondegenerate_iff_separatingLeft]
  -- Let `S = ker (repTraceForm φ)`, an ideal of `L` on which `Tr(φ(x) φ(y)) = 0` for all `x, y ∈ S`.
  -- By Cartan's Criterion (`theorem_4_3_cartan`) on `φ(S)`, `φ(S)` is solvable, hence `S` is solvable,
  -- hence `S = ⊥` since `Rad L = 0`!
  let S : LieIdeal F L :=
    { carrier := {x : L | ∀ y : L, repTraceForm φ x y = 0}
      add_mem' := fun hx1 hx2 y => by rw [map_add, LinearMap.add_apply, hx1 y, hx2 y, add_zero]
      zero_mem' := fun y => by simp
      smul_mem' := fun c x hx y => by rw [map_smul, LinearMap.smul_apply, hx y, smul_zero]
      lie_mem := fun {z x} hx y => by
        rw [← lie_skew z x, map_neg, LinearMap.neg_apply, hassoc x z y, hx ⁅z, y⁆, neg_zero] }
  let Simg : LieSubalgebra F (Module.End F V) := S.toLieSubalgebra.map φ
  have hSimg_sol : LieAlgebra.IsSolvable Simg := by
    refine theorem_4_3_cartan (F := F) Simg fun A _ B => ?_
    rcases A.2 with ⟨x, hxS, hxA⟩
    rcases B.2 with ⟨y, hyS, hyB⟩
    have h0 : repTraceForm φ x y = 0 := hxS y
    change φ x = A.1 at hxA
    change φ y = B.1 at hyB
    rw [repTraceForm_apply, hxA, hyB] at h0
    exact h0
  let e : S ≃ₗ⁅F⁆ Simg := S.toLieSubalgebra.equivMapOfInjective φ hfaith
  have hS_sol : LieAlgebra.IsSolvable S := (LieAlgebra.solvable_iff_equiv_solvable e).mpr hSimg_sol
  have hS_bot : S = ⊥ :=
    eq_bot_iff.mpr (le_trans (le_sSup (s := {I : LieIdeal F L | LieAlgebra.IsSolvable I}) hS_sol)
      (by rw [← LieAlgebra.radical, LieAlgebra.radical_eq_bot]))
  intro x hx
  have hxS : x ∈ S := hx
  rw [hS_bot, LieSubmodule.mem_bot] at hxS
  exact hxS

/-- **Humphreys §6.2 (p. 27):** The **Casimir element** `c_φ(β) = ∑ φ(x_i) φ(y_i) ∈ End V`
attached to a representation `φ : L → gl(V)` and a nondegenerate symmetric associative form `β`
on `L`, computed via a basis `b` of `L` and its `β`-dual basis `β.dualBasis hβ b`. -/
noncomputable def casimirOfForm {L V ι : Type*} [Fintype ι] [DecidableEq ι]
    [LieRing L] [LieAlgebra F L] [AddCommGroup V] [Module F V]
    (φ : L →ₗ⁅F⁆ Module.End F V) {β : LinearMap.BilinForm F L} (hβ : β.Nondegenerate)
    (b : Module.Basis ι F L) : Module.End F V :=
  ∑ i : ι, φ (b i) * φ (β.dualBasis hβ b i)

/-- The bilinear map `(x, y) ↦ φ(x) * φ(y)` underlying the Casimir element. -/
private def repMulBilin {L V : Type*} [LieRing L] [LieAlgebra F L]
    [AddCommGroup V] [Module F V] (φ : L →ₗ⁅F⁆ Module.End F V) :
    L →ₗ[F] L →ₗ[F] Module.End F V :=
  LinearMap.mk₂ F (fun x y => φ x * φ y)
    (fun x1 x2 y => by rw [map_add, add_mul])
    (fun c x y => by rw [map_smul, smul_mul_assoc])
    (fun x y1 y2 => by rw [map_add, mul_add])
    (fun c x y => by rw [map_smul, mul_smul_comm])

/-- **Humphreys §6.2 (p. 27):** The Casimir element `casimirOfForm φ hβ b` is independent of the
choice of basis `b` of `L`. -/
theorem casimirOfForm_basis_independent {L V ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [LieRing L] [LieAlgebra F L] [AddCommGroup V] [Module F V]
    (φ : L →ₗ⁅F⁆ Module.End F V) {β : LinearMap.BilinForm F L} (hβ : β.Nondegenerate)
    (b : Module.Basis ι F L) (c : Module.Basis ι' F L) :
    casimirOfForm φ hβ b = casimirOfForm φ hβ c :=
  (repMulBilin φ).sum_apply_dualBasis_eq hβ b c

/-- **Humphreys §6.2 (p. 27):** If `β` is associative (`β([x, y], z) = β(x, [y, z])`), then
`c_φ(β)` commutes with `φ(z)` for every `z ∈ L` (i.e. `c_φ(β)` is an `L`-module endomorphism). -/
theorem casimirOfForm_commutes {L V ι : Type*} [Fintype ι] [DecidableEq ι]
    [LieRing L] [LieAlgebra F L] [AddCommGroup V] [Module F V]
    (φ : L →ₗ⁅F⁆ Module.End F V) {β : LinearMap.BilinForm F L} (hβ : β.Nondegenerate)
    (hassoc : ∀ x y z : L, β ⁅x, y⁆ z = β x ⁅y, z⁆)
    (b : Module.Basis ι F L) (z : L) :
    ⁅φ z, casimirOfForm φ hβ b⁆ = 0 := by
  -- `[φ z, ∑ φ(x_i) φ(y_i)] = ∑ ([φ z, φ(x_i)] φ(y_i) + φ(x_i) [φ z, φ(y_i)])`
  -- `= ∑ φ([z, x_i]) φ(y_i) + ∑ φ(x_i) φ([z, y_i]) = 0` by `sum_apply_dualBasis_of_isAdjointPair`!
  have hleib : ∀ A B C : Module.End F V, ⁅A, B * C⁆ = ⁅A, B⁆ * C + B * ⁅A, C⁆ := fun A B C => by
    change A * (B * C) - (B * C) * A = (A * B - B * A) * C + B * (A * C - C * A)
    noncomm_ring
  simp only [casimirOfForm, lie_sum, hleib, Finset.sum_add_distrib, ← LieHom.map_lie]
  have hpq : LinearMap.IsAdjointPair β β (LieAlgebra.ad F L z) ⇑(-LieAlgebra.ad F L z) := by
    intro x y
    rw [LinearMap.neg_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, map_neg]
    have h1 := hassoc x z y
    rw [← lie_skew x z, map_neg, LinearMap.neg_apply] at h1
    exact neg_eq_iff_eq_neg.mp h1
  have hmove := (repMulBilin φ).sum_apply_dualBasis_of_isAdjointPair hβ b hpq
  simp only [repMulBilin, LinearMap.mk₂_apply, LinearMap.neg_apply, LieAlgebra.ad_apply,
    map_neg, Finset.sum_neg_distrib] at hmove
  rw [← hmove, add_neg_cancel]

/-- **Humphreys §6.2 (p. 28):** For the trace form `β = repTraceForm φ`, `Tr(c_φ) = dim L`. -/
theorem trace_casimirOfRep {L V ι : Type*} [Fintype ι] [DecidableEq ι]
    [LieRing L] [LieAlgebra F L] [AddCommGroup V] [Module F V]
    (φ : L →ₗ⁅F⁆ Module.End F V) (hβ : (repTraceForm φ).Nondegenerate)
    (b : Module.Basis ι F L) :
    LinearMap.trace F V (casimirOfForm φ hβ b) = (Module.finrank F L : F) := by
  rw [casimirOfForm, map_sum]
  have hterm : ∀ i : ι, LinearMap.trace F V (φ (b i) * φ ((repTraceForm φ).dualBasis hβ b i)) = 1 := by
    intro i
    rw [LinearMap.trace_mul_comm F]
    change repTraceForm φ ((repTraceForm φ).dualBasis hβ b i) (b i) = 1
    rw [LinearMap.BilinForm.apply_dualBasis_left hβ b i i]
    simp
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Module.finrank_eq_card_basis b]

/-- **Humphreys §6.2 (p. 28):** If `φ : L → gl(V)` is a faithful finite-dimensional irreducible
representation of a semisimple Lie algebra `L` (`CharZero F`, `IsAlgClosed F`), then `c_φ` acts on
`V` by the scalar `(dim L / dim V) • 1` (nonzero whenever `L ≠ 0`). -/
theorem casimirOfRep_eq_smul_of_isIrreducible [CharZero F] [IsAlgClosed F]
    {L V ι : Type*} [Fintype ι] [DecidableEq ι]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LieRingModule L V] [LieModule F L V] [LieModule.IsIrreducible F L V]
    (hfaith : Function.Injective (LieModule.toEnd F L V))
    (b : Module.Basis ι F L) :
    let φ := LieModule.toEnd F L V
    let hβ := repTraceForm_nondegenerate φ hfaith
    casimirOfForm φ hβ b = ((Module.finrank F L : F) / (Module.finrank F V : F)) • (1 : Module.End F V) := by
  intro φ hβ
  have hcomm := casimirOfForm_commutes φ hβ (repTraceForm_isSymm_and_associative φ).2.2 b
  obtain ⟨c, hc⟩ := (schurs_lemma (F := F) (L := L) (V := V)).2.1 (casimirOfForm φ hβ b) fun x v => by
    have h0 := congrArg (fun f : Module.End F V => f v) (hcomm x)
    change (φ x * casimirOfForm φ hβ b - casimirOfForm φ hβ b * φ x) v = 0 at h0
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, sub_eq_zero] at h0
    exact h0.symm
  have htr1 := trace_casimirOfRep φ hβ b
  rw [hc, map_smul, LinearMap.trace_one, smul_eq_mul] at htr1
  have hnt : Nontrivial V := LieModule.nontrivial_of_isIrreducible F L V
  have hdimV : (Module.finrank F V : F) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := F)).ne'
  have hc_eq : c = (Module.finrank F L : F) / (Module.finrank F V : F) := by
    rw [eq_div_iff hdimV]; exact htr1
  rw [hc, hc_eq]

/-- **Humphreys §6.2 (p. 28) `sl(2, F)` example:** For the standard 2-dimensional representation
`φ` of `sl(2, F)` on `F²`, the trace-form dual basis to `(x, h, y)` is `(y, (1/2) h, x)`, and the
Casimir element is `xy + (1/2) h² + yx = (3/2) I₂` (`3/2 = dim sl(2, F) / dim F²`). -/
def sl2StdTraceDualVec (F : Type*) [Field F] : Fin 3 → LieAlgebra.SpecialLinear.sl (Fin 2) F
  | 0 => sl2Y F
  | 1 => (2 : F)⁻¹ • sl2H F
  | 2 => sl2X F

theorem casimir_sl2_standard_example (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    (∀ i j : Fin 3,
      ((sl2OrderedBasis F i : Matrix (Fin 2) (Fin 2) F) *
        (sl2StdTraceDualVec F j : Matrix (Fin 2) (Fin 2) F)).trace = if i = j then 1 else 0) ∧
    (∑ i : Fin 3,
      (sl2OrderedBasis F i : Matrix (Fin 2) (Fin 2) F) *
        (sl2StdTraceDualVec F i : Matrix (Fin 2) (Fin 2) F)) =
      ((3 : F) / 2) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2OrderedBasis_zero, sl2OrderedBasis_one, sl2OrderedBasis_two,
        sl2StdTraceDualVec, sl2X, sl2H, sl2Y, Matrix.trace, Fin.sum_univ_two]
    · have : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by field_simp [h2]; ring
      exact this
  · ext r s
    simp only [Fin.sum_univ_three, sl2OrderedBasis_zero, sl2OrderedBasis_one, sl2OrderedBasis_two,
      sl2StdTraceDualVec, SetLike.val_smul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
    fin_cases r <;> fin_cases s <;>
      simp [sl2X, sl2H, sl2Y] <;> field_simp [h2] <;> ring

end Sec6_2

/-! ## §6.3 Weyl's Theorem (pp. 28–29) -/

section Sec6_3

variable {F : Type*} [Field F] [CharZero F]

/-- **Lemma 6.3** (Humphreys p. 28): Let `φ : L → gl(V)` be a finite-dimensional representation of
a semisimple Lie algebra `L` (`char F = 0`). Then `φ(L) ⊆ sl(V)` (every `φ(x)` has trace `0`).
In particular, `L` acts trivially on any 1-dimensional `L`-module. -/
theorem lemma_6_3 {L V : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.HasTrivialRadical F L] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (φ : L →ₗ⁅F⁆ Module.End F V) :
    (∀ x : L, φ x ∈ slEnd F V) ∧
    (Module.finrank F V = 1 → ∀ x : L, φ x = 0) := by
  have : LieAlgebra.IsKilling F L := inferInstance
  have hperf : derivedSeries F L 1 = ⊤ := TauCeti.derivedSeries_one_eq_top_of_isKilling F L
  have htr0 : ∀ x : L, LinearMap.trace F V (φ x) = 0 := by
    intro x
    have hx : x ∈ derivedSeries F L 1 := hperf ▸ trivial
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨u, -, v, -, rfl⟩
      rw [LieHom.map_lie]
      change LinearMap.trace F V (φ u * φ v - φ v * φ u) = 0
      rw [map_sub, LinearMap.trace_mul_comm, sub_self]
    | zero => rw [map_zero, map_zero]
    | add _ _ _ _ h1 h2 => rw [map_add, map_add, h1, h2, add_zero]
    | smul c _ _ h1 => rw [map_smul, map_smul, h1, smul_zero]
  refine ⟨htr0, fun hdim x => ?_⟩
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨v, hv0⟩ := exists_ne (0 : V)
  have hspan : F ∙ v = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv0, hdim])
  have hxv : φ x v ∈ F ∙ v := hspan ▸ trivial
  rcases Submodule.mem_span_singleton.mp hxv with ⟨c, hc⟩
  have hfx : φ x = c • (1 : Module.End F V) := by
    ext w
    have hw : w ∈ F ∙ v := hspan ▸ trivial
    rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
    rw [map_smul, ← hc, LinearMap.smul_apply, one_apply_eq_self, smul_comm]
  have htrc : c = 0 := by
    have h0 := htr0 x
    rw [hfx, map_smul, LinearMap.trace_one, hdim] at h0
    simpa using h0
  rw [hfx, htrc, zero_smul]

/-- **Theorem 6.3 (Weyl's Theorem)** (Humphreys p. 28): Every finite-dimensional module `V` of a
finite-dimensional semisimple Lie algebra `L` (`char F = 0`) is completely reducible: every
`L`-submodule has a complementary `L`-submodule, and `V` is an internal direct sum of finitely many
irreducible `L`-submodules. -/
theorem theorem_6_3_weyl {L V : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.HasTrivialRadical F L] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LieRingModule L V] [LieModule F L V] :
    (∀ W : LieSubmodule F L V, ∃ W' : LieSubmodule F L V, IsCompl W W') ∧
    ComplementedLattice (LieSubmodule F L V) ∧
    IsCompletelyReducible F L V := by
  have : LieAlgebra.IsKilling F L := inferInstance
  refine ⟨fun W => TauCeti.exists_isCompl_of_isKilling W,
    TauCeti.complementedLattice_lieSubmodule_of_isKilling F L V, ?_⟩
  exact TauCeti.exists_isInternal_isIrreducible_of_isKilling F L V

end Sec6_3

/-! ## §6.4 Preservation of Jordan decomposition (pp. 29–30) -/

section Sec6_4

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- **Theorem 6.4** (Humphreys p. 29): Let `L ≤ gl(V)` (`dim V < ∞`) be a semisimple linear Lie
algebra (`CharZero F`, `IsAlgClosed F`). Then `L` contains the semisimple and nilpotent parts in
`gl(V)` of all its elements. In particular, the abstract and usual Jordan decompositions in `L`
coincide. -/
theorem theorem_6_4 {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (L : LieSubalgebra F (Module.End F V)) [LieAlgebra.HasTrivialRadical F L] (x : L) :
    jordanSemisimplePart (F := F) (x : Module.End F V) ∈ L ∧
    jordanNilpotentPart (F := F) (x : Module.End F V) ∈ L ∧
    (have : LieAlgebra.IsKilling F L := inferInstance
     ((TauCeti.LieAlgebra.semisimplePart F (L := L) x) : Module.End F V) =
       jordanSemisimplePart (F := F) (x : Module.End F V) ∧
     ((TauCeti.LieAlgebra.nilpotentPart F (L := L) x) : Module.End F V) =
       jordanNilpotentPart (F := F) (x : Module.End F V)) := by
  have : LieAlgebra.IsKilling F L := inferInstance
  obtain ⟨hxeq, hss, hnil, hcomm⟩ := jordanParts_spec (F := F) (x : Module.End F V)
  have hadd : jordanNilpotentPart (F := F) (x : Module.End F V) +
      jordanSemisimplePart (F := F) (x : Module.End F V) ∈ L := by
    rw [add_comm, ← hxeq]; exact x.2
  have hn_mem : jordanNilpotentPart (F := F) (x : Module.End F V) ∈ L :=
    L.mem_of_isNilpotent_of_add_mem hcomm.symm hnil hss hadd
  have hs_mem : jordanSemisimplePart (F := F) (x : Module.End F V) ∈ L :=
    L.mem_of_isSemisimple_of_add_mem hcomm.symm hnil hss hadd
  refine ⟨hs_mem, hn_mem, ?_⟩
  have hss_eq : (L.incl (TauCeti.LieAlgebra.semisimplePart F (L := L) x) : Module.End F V) =
      jordanSemisimplePart (F := F) (x : Module.End F V) :=
    L.incl.apply_semisimplePart_eq Subtype.val_injective hcomm.symm hnil hss (by rw [add_comm]; exact hxeq)
  have hnil_eq : (L.incl (TauCeti.LieAlgebra.nilpotentPart F (L := L) x) : Module.End F V) =
      jordanNilpotentPart (F := F) (x : Module.End F V) :=
    L.incl.apply_nilpotentPart_eq Subtype.val_injective hcomm.symm hnil hss (by rw [add_comm]; exact hxeq)
  exact ⟨hss_eq, hnil_eq⟩

/-- **Corollary 6.4** (Humphreys p. 30): Let `L` be a semisimple Lie algebra (`CharZero F`,
`IsAlgClosed F`) and `φ : L → gl(V)` an arbitrary (not necessarily faithful) finite-dimensional
representation of `L`. If `x = s + n` is the abstract Jordan decomposition of `x ∈ L`, then
`φ(x) = φ(s) + φ(n)` is the usual Jordan-Chevalley decomposition of `φ(x)` in `gl(V)`. -/
theorem corollary_6_4 {L V : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.HasTrivialRadical F L] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (φ : L →ₗ⁅F⁆ Module.End F V) (x : L) :
    have : LieAlgebra.IsKilling F L := inferInstance
    let s := TauCeti.LieAlgebra.semisimplePart F x
    let n := TauCeti.LieAlgebra.nilpotentPart F x
    φ x = φ s + φ n ∧ (φ s).IsSemisimple ∧ IsNilpotent (φ n) ∧ Commute (φ s) (φ n) ∧
    φ s = jordanSemisimplePart (F := F) (φ x) ∧
    φ n = jordanNilpotentPart (F := F) (φ x) := by
  have : LieAlgebra.IsKilling F L := inferInstance
  let s := TauCeti.LieAlgebra.semisimplePart F x
  let n := TauCeti.LieAlgebra.nilpotentPart F x
  have hxs : x = s + n := by rw [add_comm]; exact (TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart F x).symm
  have hsn_comm : ⁅s, n⁆ = 0 := by
    rw [← lie_skew]; simp [s, n, TauCeti.LieAlgebra.lie_nilpotentPart_semisimplePart]
  -- `φ.range` is a semisimple linear Lie subalgebra of `End V` (by Corollary 5.2)!
  have hsurj : Function.Surjective φ.rangeRestrict := by rintro ⟨_, u, rfl⟩; exact ⟨u, rfl⟩
  have hrange_ss : LieAlgebra.HasTrivialRadical F φ.range :=
    (corollary_5_2 (F := F) (L := L)).2.2.1 φ.range φ.rangeRestrict hsurj
  have : LieAlgebra.IsKilling F φ.range := inferInstance
  -- Show `(φ.rangeRestrict n, φ.rangeRestrict s)` is the abstract Jordan decomposition in `φ.range`!
  let sr : φ.range := φ.rangeRestrict s
  let nr : φ.range := φ.rangeRestrict n
  have hnr_nil : IsNilpotent (LieAlgebra.ad F φ.range nr) := by
    obtain ⟨k, hk⟩ := TauCeti.LieAlgebra.isNilpotent_ad_nilpotentPart F x
    refine ⟨k, ?_⟩
    have hpow : ∀ (m : ℕ) (u : L),
        (LieAlgebra.ad F φ.range nr ^ m) (φ.rangeRestrict u) =
          φ.rangeRestrict ((LieAlgebra.ad F L n ^ m) u) := by
      intro m u; induction m with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ihm]
        exact (LieHom.map_lie φ.rangeRestrict n _).symm
    ext y
    obtain ⟨u, rfl⟩ := hsurj y
    rw [hpow k u, hk, LinearMap.zero_apply, map_zero]; rfl
  have hsr_ss : (LieAlgebra.ad F φ.range sr).IsSemisimple := by
    -- `ad_L s` is diagonalizable, so its eigenbasis maps under `φ.rangeRestrict` to a spanning set
    -- of eigenvectors of `ad_{φ.range} sr`!
    obtain ⟨b, d, hbd⟩ := (isSemisimple_iff_diagonalizable _).mp
      (TauCeti.LieAlgebra.isSemisimple_ad_semisimplePart F x)
    rw [isSemisimple_iff_iSup_eigenspace_eq_top, eq_top_iff]
    intro y _
    obtain ⟨u, rfl⟩ := hsurj y
    rw [← b.sum_repr u, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (le_iSup (fun μ => (LieAlgebra.ad F φ.range sr).eigenspace μ) (d i) ?_)
    rw [Module.End.mem_eigenspace_iff]
    change ⁅φ.rangeRestrict s, φ.rangeRestrict (b i)⁆ = d i • φ.rangeRestrict (b i)
    rw [← LieHom.map_lie, ← map_smul]
    exact congrArg φ.rangeRestrict (hbd i)
  have hnr_sr_comm : ⁅nr, sr⁆ = 0 := by
    rw [← LieHom.map_lie, ← lie_skew, hsn_comm, neg_zero, map_zero]
  have hsum_r : φ.rangeRestrict x = nr + sr := by
    rw [← map_add, add_comm, ← hxs]
  have hjd : (nr, sr) = TauCeti.LieAlgebra.jordanDecomposition F (φ.rangeRestrict x) :=
    (TauCeti.LieAlgebra.eq_jordanDecomposition_iff F (φ.rangeRestrict x) nr sr).mpr
      ⟨hnr_nil, hsr_ss, hnr_sr_comm, hsum_r⟩
  have hthm := theorem_6_4 (F := F) φ.range (φ.rangeRestrict x)
  have hs_eq : φ s = jordanSemisimplePart (F := F) (φ x) := by
    have h1 := hthm.2.2.1
    have h2 : TauCeti.LieAlgebra.semisimplePart F (L := φ.range) (φ.rangeRestrict x) = sr :=
      (congrArg Prod.snd hjd).symm
    rw [h2] at h1
    exact h1
  have hn_eq : φ n = jordanNilpotentPart (F := F) (φ x) := by
    have h1 := hthm.2.2.2
    have h2 : TauCeti.LieAlgebra.nilpotentPart F (L := φ.range) (φ.rangeRestrict x) = nr :=
      (congrArg Prod.fst hjd).symm
    rw [h2] at h1
    exact h1
  obtain ⟨hφx, hφss, hφnil, hφcomm⟩ := jordanParts_spec (F := F) (φ x)
  rw [← hs_eq] at hφx hφss hφcomm
  rw [← hn_eq] at hφx hφnil hφcomm
  exact ⟨hφx, hφss, hφnil, hφcomm, hs_eq, hn_eq⟩

end Sec6_4

/-! ## §6 Exercises (pp. 30–31) -/

section Sec6_Exercises

/-- **Exercise 6.1 (Part 1 — Adjoint rep of `sl(2, F)`)** (Humphreys p. 30): Relative to the
standard basis `(x, h, y)` and its Killing-dual basis `((1/4) y, (1/8) h, (1/4) x)` (Exercise 5.5),
the Casimir element of the adjoint representation of `sl(2, F)` is the identity `id` (`= (3/3) id`). -/
theorem exercise_6_1_sl2_ad (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    (∑ i : Fin 3,
      LieAlgebra.ad F (LieAlgebra.SpecialLinear.sl (Fin 2) F) (sl2OrderedBasis F i) *
      LieAlgebra.ad F (LieAlgebra.SpecialLinear.sl (Fin 2) F) (sl2KillingDualVec F i)) =
      (1 : Module.End F (LieAlgebra.SpecialLinear.sl (Fin 2) F)) := by
  apply (sl2OrderedBasis F).ext
  intro j
  simp only [LinearMap.add_apply, mul_apply_eq_comp,
    LieAlgebra.ad_apply, one_apply_eq_self, Fin.sum_univ_three,
    sl2OrderedBasis_zero, sl2OrderedBasis_one, sl2OrderedBasis_two, sl2KillingDualVec]
  have hxy : ⁅sl2X F, sl2Y F⁆ = sl2H F := lie_sl2X_sl2Y
  have hyx : ⁅sl2Y F, sl2X F⁆ = -sl2H F := by rw [← lie_skew, hxy]
  have hhx : ⁅sl2H F, sl2X F⁆ = (2 : F) • sl2X F := lie_sl2H_sl2X
  have hxh : ⁅sl2X F, sl2H F⁆ = -((2 : F) • sl2X F) := by rw [← lie_skew, hhx]
  have hhy : ⁅sl2H F, sl2Y F⁆ = -((2 : F) • sl2Y F) := by rw [lie_sl2H_sl2Y, neg_smul]
  have hyh : ⁅sl2Y F, sl2H F⁆ = (2 : F) • sl2Y F := by rw [← lie_skew, hhy, neg_neg]
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 4 by ring]; exact mul_ne_zero h2 h4
  fin_cases j
  · simp only [Fin.zero_eta, sl2OrderedBasis_zero, smul_lie, lie_smul, lie_self, smul_zero,
      lie_zero, hyx, hhx, hxh, lie_neg, add_zero, smul_neg, neg_neg, smul_smul, ← add_smul]
    have hc : (4 : F)⁻¹ * 2 + (8 : F)⁻¹ * 2 * 2 = 1 := by field_simp [h2, h4, h8]; ring
    rw [show (4 : F)⁻¹ * 2 + (8 : F)⁻¹ * 2 * 2 = 1 from hc, one_smul]
  · simp only [Fin.mk_one, sl2OrderedBasis_one, smul_lie, lie_smul, lie_self, smul_zero,
      lie_zero, hyh, hxh, hxy, hyx, lie_neg, add_zero, smul_neg, neg_neg, smul_smul,
      ← add_smul]
    have hc : (4 : F)⁻¹ * 2 + (4 : F)⁻¹ * 2 = 1 := by field_simp [h2, h4]; ring
    rw [hc, one_smul]
  · simp only [Fin.reduceFinMk, sl2OrderedBasis_two, smul_lie, lie_smul, lie_self, smul_zero,
      lie_zero, hxy, hhy, hyh, lie_neg, zero_add, smul_neg, neg_neg, smul_smul, ← add_smul]
    have hc : (8 : F)⁻¹ * 2 * 2 + (4 : F)⁻¹ * 2 = 1 := by field_simp [h2, h4, h8]; ring
    rw [hc, one_smul]

/-- Trace-form dual basis vectors for the standard 3-dimensional representation of `sl(3, F)`
relative to `slStdBasis 2 F` (`e_{ij} ↦ e_{ji}`, `h_0 ↦ (1/3)(2 h_0 + h_1)`,
`h_1 ↦ (1/3)(h_0 + 2 h_1)`). -/
noncomputable def sl3TraceDualVec (F : Type*) [Field F] :
    SlStdIdx 2 → LieAlgebra.SpecialLinear.sl (Fin 3) F
  | Sum.inl ⟨⟨i, j⟩, hij⟩ => LieAlgebra.SpecialLinear.single j i hij.symm (1 : F)
  | Sum.inr 0 => (3 : F)⁻¹ • ((2 : F) • slStdVec 2 F (Sum.inr 0) + slStdVec 2 F (Sum.inr 1))
  | Sum.inr 1 => (3 : F)⁻¹ • (slStdVec 2 F (Sum.inr 0) + (2 : F) • slStdVec 2 F (Sum.inr 1))

/-- **Exercise 6.1 (Part 2 — Standard 3-dim rep of `sl(3, F)`)** (Humphreys p. 30): For the
standard 3-dimensional representation of `sl(3, F)` (`char F ≠ 3`), `sl3TraceDualVec` is the
basis dual to `slStdBasis 2 F` relative to the trace form `Tr(XY)`, and the resulting Casimir
element is `(8/3) I₃` (`8/3 = dim sl(3, F) / dim F³`). -/
theorem exercise_6_1_sl3_std (F : Type*) [Field F] (h3 : (3 : F) ≠ 0) :
    (∀ idx₁ idx₂ : SlStdIdx 2,
      ((slStdBasis 2 F idx₁ : Matrix (Fin 3) (Fin 3) F) *
        (sl3TraceDualVec F idx₂ : Matrix (Fin 3) (Fin 3) F)).trace =
        if idx₁ = idx₂ then 1 else 0) ∧
    (∑ idx : SlStdIdx 2,
      (slStdBasis 2 F idx : Matrix (Fin 3) (Fin 3) F) *
        (sl3TraceDualVec F idx : Matrix (Fin 3) (Fin 3) F)) =
      ((8 : F) / 3) • (1 : Matrix (Fin 3) (Fin 3) F) := by
  -- Use explicit `Fin 8 ≃ SlStdIdx 2` and exact `ℤ` computations scaled by `3`!
  let e : Fin 8 ≃ SlStdIdx 2 :=
    { toFun := fun
        | 0 => Sum.inr 0
        | 1 => Sum.inr 1
        | 2 => Sum.inl ⟨(0, 1), by decide⟩
        | 3 => Sum.inl ⟨(1, 0), by decide⟩
        | 4 => Sum.inl ⟨(0, 2), by decide⟩
        | 5 => Sum.inl ⟨(2, 0), by decide⟩
        | 6 => Sum.inl ⟨(1, 2), by decide⟩
        | 7 => Sum.inl ⟨(2, 1), by decide⟩
      invFun := fun
        | Sum.inr 0 => 0
        | Sum.inr 1 => 1
        | Sum.inl ⟨(a, b), _⟩ =>
          if a = 0 ∧ b = 1 then 2
          else if a = 1 ∧ b = 0 then 3
          else if a = 0 ∧ b = 2 then 4
          else if a = 2 ∧ b = 0 then 5
          else if a = 1 ∧ b = 2 then 6
          else 7
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by
        rcases x with ⟨⟨a, b⟩, hab⟩ | i
        · fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl
        · fin_cases i <;> rfl }
  -- Basis matrices `vInt` and `3 * dual` matrices `w3Int` over `ℤ` via `Matrix.single` for instant proofs:
  let vInt : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ
    | 0 => Matrix.single 0 0 1 - Matrix.single 1 1 1
    | 1 => Matrix.single 1 1 1 - Matrix.single 2 2 1
    | 2 => Matrix.single 0 1 1
    | 3 => Matrix.single 1 0 1
    | 4 => Matrix.single 0 2 1
    | 5 => Matrix.single 2 0 1
    | 6 => Matrix.single 1 2 1
    | 7 => Matrix.single 2 1 1
  let w3Int : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ
    | 0 => (2 : ℤ) • (Matrix.single 0 0 1 - Matrix.single 1 1 1) + (Matrix.single 1 1 1 - Matrix.single 2 2 1)
    | 1 => (Matrix.single 0 0 1 - Matrix.single 1 1 1) + (2 : ℤ) • (Matrix.single 1 1 1 - Matrix.single 2 2 1)
    | 2 => (3 : ℤ) • Matrix.single 1 0 1
    | 3 => (3 : ℤ) • Matrix.single 0 1 1
    | 4 => (3 : ℤ) • Matrix.single 2 0 1
    | 5 => (3 : ℤ) • Matrix.single 0 2 1
    | 6 => (3 : ℤ) • Matrix.single 2 1 1
    | 7 => (3 : ℤ) • Matrix.single 1 2 1
  have hdualInt : ∀ i j : Fin 8, (vInt i * w3Int j).trace = if i = j then 3 else 0 := by decide
  have hcasInt : ∑ i : Fin 8, vInt i * w3Int i = (8 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by decide
  have hmap_single : ∀ (a b : Fin 3) (c : ℤ),
      (Matrix.single a b c).map (fun x : ℤ => (x : F)) = Matrix.single a b (c : F) := fun a b c => by
    ext r s; by_cases h : a = r ∧ b = s <;> simp [h]
  have hv_eq : ∀ i : Fin 8, (slStdBasis 2 F (e i) : Matrix (Fin 3) (Fin 3) F) =
      (vInt i).map (Int.castRingHom F) := by
    intro i; rw [slStdBasis_apply]
    fin_cases i <;>
      simp [e, vInt, slStdVec, LieAlgebra.SpecialLinear.val_single,
        LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.map_sub, hmap_single]
  have hmap_two : ∀ A : Matrix (Fin 3) (Fin 3) ℤ,
      ((2 : Matrix (Fin 3) (Fin 3) ℤ) * A).map (fun x : ℤ => (x : F)) =
        (2 : F) • A.map (fun x : ℤ => (x : F)) := fun A => by
    rw [two_mul, Matrix.map_add, two_smul]; exact Int.cast_add
  have hmap_sum : ∀ (f : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ),
      (∑ i : Fin 8, (f i).map (Int.castRingHom F)) = (∑ i : Fin 8, f i).map (Int.castRingHom F) := fun f => by
    ext r s; simp [Matrix.sum_apply]
  have hw_eq : ∀ i : Fin 8, (sl3TraceDualVec F (e i) : Matrix (Fin 3) (Fin 3) F) =
      (3 : F)⁻¹ • (w3Int i).map (Int.castRingHom F) := by
    intro i
    fin_cases i <;>
      simp [e, w3Int, sl3TraceDualVec, slStdVec, LieAlgebra.SpecialLinear.val_single,
        LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.map_add, Matrix.map_sub,
        hmap_two, hmap_single, inv_mul_cancel₀ h3]
  constructor
  · intro idx₁ idx₂
    obtain ⟨i, rfl⟩ := e.surjective idx₁
    obtain ⟨j, rfl⟩ := e.surjective idx₂
    rw [hv_eq i, hw_eq j, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.map_mul]
    have htr_map : ((vInt i * w3Int j).map (Int.castRingHom F)).trace = ((vInt i * w3Int j).trace : F) := by
      simp [Matrix.trace, Matrix.diag]
    rw [htr_map, hdualInt i j]
    by_cases hij : i = j
    · subst hij; simp [h3]
    · have heij : e i ≠ e j := fun h => hij (e.injective h)
      simp [hij, heij]
  · rw [← Equiv.sum_comp e]
    simp_rw [hv_eq, hw_eq, Matrix.mul_smul, ← Finset.smul_sum, ← Matrix.map_mul, hmap_sum]
    rw [hcasInt]
    ext r s
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hrs : r = s <;> simp [hrs, div_eq_inv_mul]

/-- **Exercise 6.2** (Humphreys p. 30): A finite-dimensional `L`-module `V` is a direct sum of
irreducible `L`-submodules (`IsCompletelyReducible F L V`) if and only if every `L`-submodule of
`V` possesses a complement (`ComplementedLattice (LieSubmodule F L V)`). -/
theorem exercise_6_2 {F L V : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LieRingModule L V] [LieModule F L V] :
    IsCompletelyReducible F L V ↔ ComplementedLattice (LieSubmodule F L V) := by
  constructor
  · rintro ⟨k, W, hint, hirr⟩
    refine ⟨fun N => ?_⟩
    -- Pick a maximal `S : Finset (Fin k)` with `Disjoint N (S.sup W)`!
    classical
    let P : Finset (Fin k) → Prop := fun S => Disjoint N (S.sup W)
    have hP0 : P ∅ := by simp [P]
    have hex : ∃ m : ℕ, ∃ S : Finset (Fin k), P S ∧ S.card = m := ⟨0, ∅, hP0, rfl⟩
    have hbdd : ∀ S : Finset (Fin k), P S → S.card ≤ k := fun S _ => by
      simpa using Finset.card_le_univ S
    -- Maximize `S.card` over `{S : Finset (Fin k) | P S}`
    obtain ⟨S, hPS, hSmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0⟩⟩
    have hP_S : Disjoint N (S.sup W) := (Finset.mem_filter.mp hPS).2
    refine ⟨S.sup W, ⟨hP_S, ?_⟩⟩
    -- Show `N ⊔ S.sup W = ⊤`: suffices `∀ j : Fin k, W j ≤ N ⊔ S.sup W` (since `⨆ j, W j = ⊤`)!
    have htopW : ⨆ j : Fin k, (W j).toSubmodule = ⊤ :=
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hint).2
    have hWle : ∀ j : Fin k, W j ≤ N ⊔ S.sup W := by
      intro j
      by_cases hjS : j ∈ S
      · exact le_trans (Finset.le_sup (f := W) hjS) le_sup_right
      · -- `W j` is irreducible, so `(W j) ⊓ (N ⊔ S.sup W)` is `⊥` or `W j`!
        let M := N ⊔ S.sup W
        let K : LieSubmodule F L (W j) :=
          { (W j ⊓ M).toSubmodule.comap (W j).toSubmodule.subtype with
            lie_mem := fun {x u} hu => (W j ⊓ M).lie_mem hu }
        rcases (hirr j).eq_bot_or_eq_top K with hKbot | hKtop
        · -- If `W j ⊓ (N ⊔ S.sup W) = ⊥`, then `N` is disjoint from `(insert j S).sup W`, contradicting maximality!
          exfalso
          have hdisjW : Disjoint (W j) M := by
            rw [disjoint_iff, eq_bot_iff]; intro v hv
            have hvK : (⟨v, hv.1⟩ : W j) ∈ K := hv
            rw [hKbot, LieSubmodule.mem_bot] at hvK
            rw [LieSubmodule.mem_bot]; exact congrArg Subtype.val hvK
          have hP_ins : P (insert j S) := by
            dsimp only [P]
            rw [disjoint_iff, eq_bot_iff]; intro v ⟨hvN, hvSup⟩
            rw [Finset.sup_insert, LieSubmodule.sup_toSubmodule] at hvSup
            change v ∈ (W j).toSubmodule ⊔ (S.sup W).toSubmodule at hvSup
            rw [Submodule.mem_sup] at hvSup
            rcases hvSup with ⟨a, haW, b, hbS, rfl⟩
            have haM : a ∈ M := by
              have h1 : a + b ∈ M := (le_sup_left : N ≤ M) hvN
              have h2 : b ∈ M := (le_sup_right : S.sup W ≤ M) hbS
              simpa using M.sub_mem h1 h2
            have ha0 : a = 0 := by
              have ha_inf : a ∈ W j ⊓ M := ⟨haW, haM⟩
              rw [hdisjW.eq_bot, LieSubmodule.mem_bot] at ha_inf; exact ha_inf
            rw [ha0, zero_add] at hvN ⊢
            have hb_inf : b ∈ N ⊓ S.sup W := ⟨hvN, hbS⟩
            rw [hP_S.eq_bot, LieSubmodule.mem_bot] at hb_inf
            rw [LieSubmodule.mem_bot]; exact hb_inf
          have hle := hSmax (insert j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_ins⟩)
          rw [Finset.card_insert_of_notMem hjS] at hle
          omega
        · intro v hv
          have hvK : (⟨v, hv⟩ : W j) ∈ K := hKtop ▸ trivial
          exact hvK.2
    rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hv_sup : v ∈ ⨆ j : Fin k, (W j).toSubmodule := htopW ▸ trivial
    have hle_sub : (⨆ j : Fin k, (W j).toSubmodule) ≤ (N ⊔ S.sup W).toSubmodule :=
      iSup_le fun j => hWle j
    exact hle_sub hv_sup
  · intro _
    exact TauCeti.exists_isInternal_isIrreducible F L V

/-- **Exercise 6.3** (Humphreys p. 30): If `L` is a finite-dimensional solvable Lie algebra
(`CharZero F`, `IsAlgClosed F`), then every finite-dimensional irreducible `L`-module `V` is
one-dimensional. -/
theorem exercise_6_3 {F L V : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.IsSolvable L]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LieRingModule L V] [LieModule F L V] [LieModule.IsIrreducible F L V] :
    Module.finrank F V = 1 := by
  have : Nontrivial V := LieModule.nontrivial_of_isIrreducible F L V
  let φ := LieModule.toEnd F L V
  have hsurj : Function.Surjective φ.rangeRestrict := by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
  have : LieAlgebra.IsSolvable φ.range :=
    (HumphreysCh1.proposition_3_1_a (F := F) (L := L)).2 φ.rangeRestrict hsurj
  obtain ⟨v, hv0, lam, hv_eig⟩ := theorem_4_1 (F := F) φ.range
  let W : LieSubmodule F L V :=
    { F ∙ v with
      lie_mem := fun {x w} hw => by
        rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
        rw [lie_smul]
        have hx := hv_eig (φ.rangeRestrict x)
        change ⁅x, v⁆ = lam (φ.rangeRestrict x) • v at hx
        rw [hx]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)) }
  have hWne : W ≠ ⊥ := by
    intro hbot
    have hvW : v ∈ W := Submodule.mem_span_singleton_self v
    rw [hbot, LieSubmodule.mem_bot] at hvW
    exact hv0 hvW
  have hWtop : W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hWne
  have hsub : (F ∙ v : Submodule F V) = ⊤ := congrArg LieSubmodule.toSubmodule hWtop
  rw [← finrank_top F V, ← hsub, finrank_span_singleton hv0]

/-- **Exercise 6.4** (Humphreys p. 30): Second proof of Theorem 5.3 (`ad L = Der L` for semisimple
`L`) via Weyl's Theorem applied to the module `F ⊕ L` with action `x · (a, y) = (0, a δ(x) + [xy])`. -/
theorem exercise_6_4 {F L : Type*} [Field F] [CharZero F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (δ : LieDerivation F L L) :
    IsInnerDerivation (F := F) δ := by
  -- Equip `M := F × L` with the sheared `L`-action via a representation `ρ : L →ₗ⁅F⁆ End (F × L)`!
  let ρ : L →ₗ⁅F⁆ Module.End F (F × L) :=
    { toFun := fun x =>
        { toFun := fun p => (0, p.1 • δ x + ⁅x, p.2⁆)
          map_add' := fun p q => by ext <;> simp [add_smul, lie_add]; abel
          map_smul' := fun c p => by ext <;> simp [mul_smul, lie_smul] }
      map_add' := fun x y => LinearMap.ext fun p => Prod.ext (by simp) (by simp [map_add, smul_add, add_lie]; abel)
      map_smul' := fun c x => LinearMap.ext fun p => Prod.ext (by simp) (by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_snd,
          map_smul, smul_lie, smul_add, RingHom.id_apply]
        rw [smul_comm p.1 c])
      map_lie' := fun {x y} => LinearMap.ext fun p => Prod.ext (by simp) (by
        change p.1 • δ ⁅x, y⁆ + ⁅⁅x, y⁆, p.2⁆ =
          (0 • δ x + ⁅x, p.1 • δ y + ⁅y, p.2⁆⁆) - (0 • δ y + ⁅y, p.1 • δ x + ⁅x, p.2⁆⁆)
        simp only [zero_smul, zero_add, lie_add, lie_smul]
        have hδ : δ ⁅x, y⁆ = ⁅x, δ y⁆ - ⁅y, δ x⁆ := δ.leibniz' x y
        rw [hδ, smul_sub, leibniz_lie x y p.2]
        abel) }
  let : LieRingModule L (F × L) :=
    { bracket := fun x p => ρ x p
      add_lie := fun x y p => by simp [map_add]
      lie_add := fun x p q => map_add (ρ x) p q
      leibniz_lie := fun x y p => by
        have h := congrArg (fun f : Module.End F (F × L) => f p) (LieHom.map_lie ρ x y)
        change ρ ⁅x, y⁆ p = ρ x (ρ y p) - ρ y (ρ x p) at h
        rw [h]; abel }
  let : LieModule F L (F × L) :=
    { smul_lie := fun c x p => by change ρ (c • x) p = c • ρ x p; rw [map_smul]; rfl
      lie_smul := fun c x p => map_smul (ρ x) c p }
  -- `W = {0} × L` is an `L`-submodule of codimension 1
  let W : LieSubmodule F L (F × L) :=
    { carrier := {p : F × L | p.1 = 0}
      add_mem' := fun {p q} hp hq => by change p.1 + q.1 = 0; rw [hp, hq, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {p} hp => by change c * p.1 = 0; rw [hp, mul_zero]
      lie_mem := fun {x p} _ => rfl }
  -- By Weyl's Theorem (Theorem 6.3), `W` has a complementary `L`-submodule `C`!
  obtain ⟨C, hWC⟩ := (theorem_6_3_weyl (F := F) (L := L) (V := F × L)).1 W
  -- `dim C = 1` (since `dim (F × L) = 1 + dim L` and `dim W = dim L`)
  have hW_dim : Module.finrank F W = Module.finrank F L := by
    let eW : W ≃ₗ[F] L :=
      { toFun := fun p => p.1.2
        invFun := fun y => ⟨(0, y), rfl⟩
        left_inv := fun ⟨⟨a, y⟩, ha⟩ => Subtype.ext (Prod.ext ha.symm rfl)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eW.finrank_eq
  have hC_dim : Module.finrank F C = 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl (LieSubmodule.isCompl_toSubmodule.mpr hWC)
    rw [Module.finrank_prod, Module.finrank_self] at hadd
    change Module.finrank F W + Module.finrank F C = 1 + Module.finrank F L at hadd
    rw [hW_dim] at hadd
    omega
  -- By Lemma 6.3, `L` acts trivially on the 1-dimensional module `C`!
  have hC_triv : ∀ (x : L) (u : C), ⁅x, u⁆ = 0 := fun x u => by
    have h0 := (lemma_6_3 (F := F) (L := L) (V := C) (LieModule.toEnd F L C)).2 hC_dim x
    exact congrArg (fun f : Module.End F C => f u) h0
  -- Decompose `(1, 0) = w + c` with `w ∈ W`, `c ∈ C`; then `c = (1, m)` and `⁅x, c⁆ = 0` gives `δ x = ⁅m, x⁆`!
  have h10 : ((1 : F), (0 : L)) ∈ W ⊔ C := by rw [hWC.sup_eq_top]; trivial
  rw [LieSubmodule.mem_sup] at h10
  rcases h10 with ⟨w, hwW, c, hcC, hwc⟩
  have hw1 : w.1 = 0 := hwW
  have hc1 : c.1 = 1 := by
    have := congrArg Prod.fst hwc
    simp [hw1] at this; exact this
  refine ⟨c.2, ?_⟩
  ext x
  have hcx : ⁅x, c⁆ = 0 := congrArg Subtype.val (hC_triv x ⟨c, hcC⟩)
  have hcx2 := congrArg Prod.snd hcx
  change c.1 • δ x + ⁅x, c.2⁆ = 0 at hcx2
  rw [hc1, one_smul] at hcx2
  have had : LieDerivation.ad F L c.2 x = ⁅c.2, x⁆ :=
    congrArg (fun f : Module.End F L => f x) (LieDerivation.coe_ad_apply_eq_ad_apply c.2)
  rw [had, ← lie_skew]
  exact eq_neg_of_add_eq_zero_left hcx2

/-- **Exercise 6.5 — Definition (p. 30):** A Lie algebra `L` is **reductive** if `Rad L = Z(L)`
(Mathlib's `LieAlgebra.HasCentralRadical F L`). -/
abbrev IsReductive (F L : Type*) [CommRing F] [LieRing L] [LieAlgebra F L] : Prop :=
  LieAlgebra.HasCentralRadical F L

/-- **Exercise 6.5 (Examples, p. 30):** Every abelian Lie algebra, every semisimple Lie algebra,
and `gl(n, F)` (`char F = 0`, `IsAlgClosed F`) are reductive. -/
theorem exercise_6_5_examples {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] :
    (∀ (L : Type*) [LieRing L] [LieAlgebra F L] [IsLieAbelian L], IsReductive F L) ∧
    (∀ (L : Type*) [LieRing L] [LieAlgebra F L] [LieAlgebra.HasTrivialRadical F L], IsReductive F L) ∧
    (∀ n : ℕ, IsReductive F (Matrix (Fin n) (Fin n) F)) := by
  refine ⟨fun L _ _ _ => ?_, fun L _ _ _ => ?_, fun n => ?_⟩
  · have hZ : LieAlgebra.center F L = ⊤ :=
      eq_top_iff.mpr fun x _ y => trivial_lie_zero L L y x
    have hR : LieAlgebra.radical F L = ⊤ :=
      eq_top_iff.mpr (le_sSup (s := {I : LieIdeal F L | LieAlgebra.IsSolvable I})
        (show LieAlgebra.IsSolvable (⊤ : LieIdeal F L) from inferInstance))
    exact ⟨hR.trans hZ.symm⟩
  · have hZle : LieAlgebra.center F L ≤ LieAlgebra.radical F L :=
      le_sSup (s := {I : LieIdeal F L | LieAlgebra.IsSolvable I})
        (show LieAlgebra.IsSolvable (LieAlgebra.center F L) from inferInstance)
    rw [LieAlgebra.radical_eq_bot] at hZle
    exact ⟨by rw [LieAlgebra.radical_eq_bot, eq_bot_iff.mpr hZle]⟩
  -- For `gl(n, F)`, its derived ideal is `sl(n, F)` (`slAsIdeal n F`), which is semisimple (`exercise_4_1`)!
  have hder_le : derivedSeries F (Matrix (Fin n) (Fin n) F) 1 ≤ slAsIdeal n F := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      ← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span']
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨A, -, B, -, rfl⟩
    change (A * B - B * A).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  -- Conversely, every matrix in `sl(n, F)` is a sum of commutators (`[sl, sl] = sl` by `corollary_5_2`)!
  have hsl_ss : LieAlgebra.HasTrivialRadical F (slAsIdeal n F) := by
    let e : LieAlgebra.SpecialLinear.sl (Fin n) F ≃ₗ⁅F⁆ slAsIdeal n F :=
      { toFun := fun A => ⟨A.1, A.2⟩
        invFun := fun A => ⟨A.1, A.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := fun {_ _} => rfl }
    have := exercise_4_1 (F := F) n
    exact LieAlgebra.hasTrivialRadical_of_equiv e
  have hder_eq : derivedSeries F (Matrix (Fin n) (Fin n) F) 1 = slAsIdeal n F := by
    refine le_antisymm hder_le fun A hA => ?_
    have : LieAlgebra.HasTrivialRadical F (slAsIdeal n F) := hsl_ss
    have hperf : derivedSeries F (slAsIdeal n F) 1 = ⊤ :=
      (corollary_5_2.{_, _, 0} (F := F) (L := slAsIdeal n F)).1
    have hA' : (⟨A, hA⟩ : slAsIdeal n F) ∈ derivedSeries F (slAsIdeal n F) 1 := hperf ▸ trivial
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hA'
    have hmap : ∀ u : slAsIdeal n F, u ∈ Submodule.span F {w : slAsIdeal n F |
        ∃ a ∈ (⊤ : LieIdeal F (slAsIdeal n F)), ∃ b ∈ (⊤ : LieIdeal F (slAsIdeal n F)), ⁅a, b⁆ = w} →
        (u : Matrix (Fin n) (Fin n) F) ∈ derivedSeries F (Matrix (Fin n) (Fin n) F) 1 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, -, b, -, rfl⟩
        rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (a : Matrix (Fin n) (Fin n) F))
          (LieSubmodule.mem_top (b : Matrix (Fin n) (Fin n) F))
      | zero => exact (derivedSeries F _ 1).zero_mem
      | add _ _ _ _ h1 h2 => exact (derivedSeries F _ 1).add_mem h1 h2
      | smul c _ _ h1 => exact (derivedSeries F _ 1).smul_mem c h1
    exact hmap ⟨A, hA⟩ hA'
  have hder_ss : LieAlgebra.HasTrivialRadical F (derivedSeries F (Matrix (Fin n) (Fin n) F) 1) := by
    rw [hder_eq]; exact hsl_ss
  exact TauCeti.hasCentralRadical_of_hasTrivialRadical_derivedSeries F (Matrix (Fin n) (Fin n) F)

/-- **Exercise 6.5(a)** (Humphreys p. 30): If `L` is reductive (`CharZero F`, `dim L < ∞`), then
`L` is a completely reducible adjoint `L`-module, `L = Z(L) ⊕ [L, L]` (direct sum of ideals), and
`[L, L]` is semisimple. -/
theorem exercise_6_5_a {F L : Type*} [Field F] [CharZero F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [IsReductive F L] :
    ComplementedLattice (LieIdeal F L) ∧
    IsCompletelyReducible F L L ∧
    IsCompl (LieAlgebra.center F L) (derivedSeries F L 1) ∧
    LieAlgebra.HasTrivialRadical F (derivedSeries F L 1) := by
  have hcompl : IsCompl (LieAlgebra.center F L) (derivedSeries F L 1) :=
    TauCeti.isCompl_center_derivedSeries F L
  have hkill : LieAlgebra.IsKilling F (derivedSeries F L 1) :=
    TauCeti.isKilling_derivedSeries
  have hcompLat : ComplementedLattice (LieSubmodule F L L) := by
    refine ⟨TauCeti.exists_isCompl_of_forall_center_lie_eq_smul ?_⟩
    intro z hz
    refine ⟨0, fun m => ?_⟩
    rw [zero_smul, ← lie_skew, hz m, neg_zero]
  exact ⟨hcompLat, TauCeti.exists_isInternal_isIrreducible F L L, hcompl, inferInstance⟩

/-- **Exercise 6.5(b) — Counterexample to the printed statement (Fidelity Hold #1)**
(Humphreys p. 30): Printed Exercise 6.5(b) asserts without rank restriction that every classical
linear Lie algebra from §1.2 is semisimple. This fails for `D₁ = o(2, F)`: it is 1-dimensional
and abelian (over any field with `char F ≠ 2`), so `Rad(D₁) = D₁ ≠ 0`. -/
theorem exercise_6_5_b_counterexample {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    Module.finrank F (LieAlgebra.Orthogonal.typeD (Fin 1) F) = 1 ∧
    IsLieAbelian (LieAlgebra.Orthogonal.typeD (Fin 1) F) ∧
    ¬ LieAlgebra.HasTrivialRadical F (LieAlgebra.Orthogonal.typeD (Fin 1) F) := by
  have hdim : Module.finrank F (LieAlgebra.Orthogonal.typeD (Fin 1) F) = 1 := by
    simpa using HumphreysCh1.finrank_typeD (F := F) 1 h2
  have hab : IsLieAbelian (LieAlgebra.Orthogonal.typeD (Fin 1) F) := by
    have hnt : Nontrivial (LieAlgebra.Orthogonal.typeD (Fin 1) F) :=
      Module.nontrivial_of_finrank_pos (R := F) (by omega)
    obtain ⟨v, hv0⟩ := exists_ne (0 : LieAlgebra.Orthogonal.typeD (Fin 1) F)
    have hspan : F ∙ v = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv0, hdim])
    refine ⟨fun a b => ?_⟩
    obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := a))
    obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := b))
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  refine ⟨hdim, hab, fun hss => ?_⟩
  have htop_bot : (⊤ : LieIdeal F (LieAlgebra.Orthogonal.typeD (Fin 1) F)) = ⊥ :=
    (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals F _).mp hss ⊤
      ⟨fun a b => Subtype.ext (hab.trivial a.1 b.1)⟩
  have hnt : Nontrivial (LieAlgebra.Orthogonal.typeD (Fin 1) F) :=
    Module.nontrivial_of_finrank_pos (R := F) (by omega)
  exact top_ne_bot htop_bot

/-- **Exercise 6.5(b) — Repaired theorem (Fidelity Hold #1)** (Humphreys p. 30): In characteristic `0`
(over an algebraically closed field `F`), all classical linear Lie algebras from §1.2 are
semisimple under the rank guard `ℓ ≥ 1` for `A_ℓ, B_ℓ, C_ℓ` and `ℓ ≥ 2` for `D_ℓ`. -/
theorem exercise_6_5_b_repaired {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] :
    (∀ ℓ : ℕ, 1 ≤ ℓ → LieAlgebra.HasTrivialRadical F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F)) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → LieAlgebra.HasTrivialRadical F (humphreysTypeB ℓ F)) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → LieAlgebra.HasTrivialRadical F (LieAlgebra.Symplectic.sp (Fin ℓ) F)) ∧
    (∀ ℓ : ℕ, 2 ≤ ℓ → LieAlgebra.HasTrivialRadical F (LieAlgebra.Orthogonal.typeD (Fin ℓ) F)) := by
  refine ⟨fun ℓ _ => (exercise_4_1 (F := F) (ℓ + 1)).2, fun ℓ _ => ?_, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
  · -- `B_ℓ = humphreysTypeB ℓ F ≃ₗ⁅F⁆ Orthogonal.typeB (Fin ℓ) F`, which is Killing (`TauCeti.isKilling_typeB`)!
    have : LieAlgebra.IsKilling F (LieAlgebra.Orthogonal.typeB (Fin ℓ) F) := TauCeti.isKilling_typeB
    exact LieAlgebra.hasTrivialRadical_of_equiv
      (humphreysTypeBEquivMathlibTypeB ℓ F two_ne_zero).symm
  · -- `C_ℓ = sp (Fin ℓ) F` with `1 ≤ ℓ` (`Nonempty (Fin ℓ)`): `TauCeti.hasTrivialRadical_sp`!
    have : Nonempty (Fin ℓ) := ⟨⟨0, by omega⟩⟩
    exact TauCeti.hasTrivialRadical_sp F
  · -- `D_ℓ = typeD (Fin ℓ) F = skewAdjointMatricesLieSubalgebra (JD (Fin ℓ) F)` with `2 ≤ ℓ` (`3 ≤ 2ℓ`)!
    have hsym : (LieAlgebra.Orthogonal.JD (Fin ℓ) F).IsSymm := by
      simp [Matrix.IsSymm, LieAlgebra.Orthogonal.JD, Matrix.fromBlocks_transpose]
    have hsq : LieAlgebra.Orthogonal.JD (Fin ℓ) F * LieAlgebra.Orthogonal.JD (Fin ℓ) F = 1 := by
      simp [LieAlgebra.Orthogonal.JD, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    have hunit : IsUnit (LieAlgebra.Orthogonal.JD (Fin ℓ) F) :=
      isUnit_iff_exists.mpr ⟨LieAlgebra.Orthogonal.JD (Fin ℓ) F, hsq, hsq⟩
    have hcard : 3 ≤ Fintype.card (Fin ℓ ⊕ Fin ℓ) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    exact TauCeti.hasTrivialRadical_skewAdjointMatricesLieSubalgebra F hsym hunit hcard

/-- **Exercise 6.5(c)** (Humphreys p. 31): If `L` is a completely reducible adjoint `L`-module
(equivalently, every ideal of `L` has a complementary ideal), then `L` is reductive (`Rad L = Z(L)`). -/
theorem exercise_6_5_c {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] (hcr : ComplementedLattice (LieIdeal F L)) :
    IsReductive F L := by
  -- Write `L = R ⊕ S` where `R = Rad L`, and decompose `L` as internal direct sum of minimal ideals!
  -- Actually even simpler: every ideal inside `R` has a complement in `R`, so `R` is a completely
  -- reducible `L`-module `R = ⨁ I_j` of minimal nonzero ideals of `L` inside `R`!
  let R : LieIdeal F L := LieAlgebra.radical F L
  obtain ⟨S, hRS⟩ := exists_isCompl R
  have hcomm_RS : ∀ r ∈ R, ∀ s ∈ S, ⁅r, s⁆ = 0 := fun r hr s hs => by
    have hmem : ⁅r, s⁆ ∈ R ⊓ S := ⟨by rw [← lie_skew]; exact R.neg_mem (R.lie_mem hr), S.lie_mem hs⟩
    rwa [hRS.inf_eq_bot, LieSubmodule.mem_bot] at hmem
  -- Show `R` has complemented lattice of `L`-submodules (every `L`-submodule of `R` is an ideal of `L`)!
  have hRcomp : ComplementedLattice (LieSubmodule F L R) := by
    refine ⟨fun N => ?_⟩
    let N' : LieIdeal F L :=
      { N.toSubmodule.map R.incl.toLinearMap with
        lie_mem := fun {x w} hw => by
          rcases hw with ⟨u, hu, rfl⟩
          exact ⟨⁅x, u⁆, N.lie_mem hu, rfl⟩ }
    obtain ⟨K, hNK⟩ := exists_isCompl N'
    let M : LieSubmodule F L R :=
      { (K ⊓ R).toSubmodule.comap R.incl.toLinearMap with
        lie_mem := fun {x u} hu => (K ⊓ R).lie_mem hu }
    refine ⟨M, ⟨?_, ?_⟩⟩
    · rw [disjoint_iff, eq_bot_iff]; intro u ⟨huN, huM⟩
      have huN' : (u : L) ∈ N' := ⟨u, huN, rfl⟩
      have huK : (u : L) ∈ K := huM.1
      have h0 : (u : L) ∈ N' ⊓ K := ⟨huN', huK⟩
      rw [hNK.inf_eq_bot, LieSubmodule.mem_bot] at h0
      rw [LieSubmodule.mem_bot]; exact Subtype.ext h0
    · rw [codisjoint_iff, eq_top_iff]; intro u _
      have hu : (u : L) ∈ N' ⊔ K := by rw [hNK.sup_eq_top]; trivial
      rw [LieSubmodule.mem_sup] at hu
      rcases hu with ⟨a, haN', b, hbK, hab⟩
      rcases haN' with ⟨v, hvN, rfl⟩
      have hbR : b ∈ R := by
        have hsub : (u : L) - (v : L) ∈ R := R.sub_mem u.2 v.2
        change (v : L) + b = (u : L) at hab
        simpa [← hab] using hsub
      rw [LieSubmodule.mem_sup]
      refine ⟨v, hvN, ⟨b, hbR⟩, ⟨hbK, hbR⟩, Subtype.ext hab⟩
  -- Decompose `R` into irreducible `L`-submodules `I_1, …, I_k`!
  obtain ⟨k, Is, hint, hirr⟩ := TauCeti.exists_isInternal_isIrreducible F L R
  obtain ⟨hind, htop⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hint
  -- Each `I_j` is a solvable minimal ideal of `L` inside `R`, hence `[I_j, I_j] = 0`!
  have hI_ab : ∀ j : Fin k, ∀ a b : Is j, ⁅(a.1 : L), (b.1 : L)⁆ = 0 := by
    intro j
    -- Lift `Is j` to an ideal `Ij` of `L`
    let Ij : LieIdeal F L :=
      { (Is j).toSubmodule.map R.incl.toLinearMap with
        lie_mem := fun {x w} hw => by rcases hw with ⟨u, hu, rfl⟩; exact ⟨⁅x, u⁆, (Is j).lie_mem hu, rfl⟩ }
    have hIj_le : Ij ≤ R := fun x hx => by rcases hx with ⟨u, -, rfl⟩; exact u.2
    have hIj_sol : LieAlgebra.IsSolvable Ij := by
      let f : Ij →ₗ⁅F⁆ R :=
        { toFun := fun w => ⟨w.1, hIj_le w.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          map_lie' := fun {_ _} => rfl }
      have hf_inj : Function.Injective f := fun a b h =>
        Subtype.ext (congrArg (fun x : R => (x : L)) h)
      let e : Ij ≃ₗ⁅F⁆ f.range := LieEquiv.ofBijective f.rangeRestrict
        ⟨fun a b h => hf_inj (congrArg Subtype.val h), fun ⟨_, a, rfl⟩ => ⟨a, rfl⟩⟩
      have hRsol : LieAlgebra.IsSolvable R := inferInstance
      have hfr_sol : LieAlgebra.IsSolvable f.range := by
        obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff F R).mp hRsol
        refine LieAlgebra.IsSolvable.mk (R := F) (k := k) (eq_bot_iff.mpr fun x hx => ?_)
        have hsub : ∀ m : ℕ, ∀ y : f.range, y ∈ derivedSeries F f.range m →
            (y : R) ∈ derivedSeries F R m := by
          intro m; induction m with
          | zero => intro _ _; trivial
          | succ m ih =>
            intro y hy
            rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
              LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
            induction hy using Submodule.span_induction with
            | mem _ hm =>
              rcases hm with ⟨a, ha, b, hb, rfl⟩
              rw [derivedSeries_def, derivedSeriesOfIdeal_succ]
              exact LieSubmodule.lie_mem_lie (ih a ha) (ih b hb)
            | zero => exact (derivedSeries F R _).zero_mem
            | add _ _ _ _ h1 h2 => exact (derivedSeries F R _).add_mem h1 h2
            | smul c _ _ h1 => exact (derivedSeries F R _).smul_mem c h1
        have h0 := hsub k x hx
        rw [hk, LieSubmodule.mem_bot] at h0
        rw [LieSubmodule.mem_bot]; exact Subtype.ext h0
      exact (LieAlgebra.solvable_iff_equiv_solvable e).mpr hfr_sol
    -- `[Ij, Ij]` is an ideal of `L` contained in `Ij` (by Exercise 3.1 / Jacobi)!
    let inclIj : Is j →ₗ[F] L := R.incl.toLinearMap.comp (Is j).incl.toLinearMap
    let Dij : LieSubmodule F L (Is j) :=
      { ((derivedSeries F Ij 1).toSubmodule.map Ij.toSubmodule.subtype).comap inclIj with
        lie_mem := fun {x u} hu => by
          rcases hu with ⟨w, hw, hwu⟩
          -- `⁅x, w⁆ ∈ derivedSeries F Ij 1` because `derivedSeries F Ij 1` is an ideal of `L` (`exercise_3_1`)!
          obtain ⟨D', hD'⟩ := (HumphreysCh1.exercise_3_1 (F := F) (L := L) Ij 1).1
          have hwD' : (w : L) ∈ D' := by rw [← LieSubmodule.mem_toSubmodule, ← hD']; exact ⟨w, hw, rfl⟩
          have hxw : ⁅x, (w : L)⁆ ∈ D' := D'.lie_mem hwD'
          rw [← LieSubmodule.mem_toSubmodule, ← hD'] at hxw
          rcases hxw with ⟨v, hv, hvx⟩
          refine ⟨v, hv, ?_⟩
          change (v : L) = ⁅x, (w : L)⁆ at hvx
          change (w : L) = (u.1 : L) at hwu
          change (v : L) = ⁅x, (u.1 : L)⁆
          rw [hvx, hwu] }
    have hDij_ne_top : Dij ≠ ⊤ := by
      intro htopD
      have hder_top : derivedSeries F Ij 1 = ⊤ := by
        rw [eq_top_iff]; intro w _
        rcases w.2 with ⟨u, hu, hwu⟩
        have huD : (⟨u, hu⟩ : Is j) ∈ Dij := htopD ▸ trivial
        rcases huD with ⟨v, hv, hvu⟩
        change (v : L) = (u : L) at hvu
        change (u : L) = (w : L) at hwu
        have hvw : v = w := Subtype.ext (hvu.trans hwu)
        exact hvw ▸ hv
      have hnt : Nontrivial Ij := by
        have hnt' := LieModule.nontrivial_of_isIrreducible F L (Is j)
        obtain ⟨u, hu0⟩ := exists_ne (0 : Is j)
        refine nontrivial_of_ne ⟨(u.1 : L), ⟨u.1, u.2, rfl⟩⟩ 0 fun h => hu0 ?_
        have h0 : (u.1 : L) = 0 := congrArg (fun x : Ij => (x : L)) h
        exact Subtype.ext (Subtype.ext h0)
      exact (LieAlgebra.derivedSeries_lt_top_of_solvable F Ij).ne hder_top
    have hDij_bot : Dij = ⊥ := (hirr j).eq_bot_or_eq_top Dij |>.resolve_right hDij_ne_top
    intro a b
    let a' : Ij := ⟨(a.1 : L), ⟨a.1, a.2, rfl⟩⟩
    let b' : Ij := ⟨(b.1 : L), ⟨b.1, b.2, rfl⟩⟩
    have hab_der : ⁅a', b'⁆ ∈ derivedSeries F Ij 1 := by
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a') (LieSubmodule.mem_top b')
    have hu : ⁅(a.1 : L), b.1⁆ ∈ Is j := (Is j).lie_mem b.2
    have huD : (⟨⁅(a.1 : L), b.1⁆, hu⟩ : Is j) ∈ Dij := ⟨⁅a', b'⁆, hab_der, rfl⟩
    rw [hDij_bot, LieSubmodule.mem_bot] at huD
    exact congrArg (fun t : Is j => (t.1 : L)) huD
  -- Now show every `r ∈ R` is central (`R ≤ Z(L)`)!
  have hR_le_Z : R ≤ LieAlgebra.center F L := by
    intro r hr x
    -- Write `x = r' + s` with `r' ∈ R, s ∈ S`; `[s, r] = 0` by `hcomm_RS`, and `[r', r] = 0` since `R` is abelian!
    have hx : x ∈ R ⊔ S := by rw [hRS.sup_eq_top]; trivial
    rw [LieSubmodule.mem_sup] at hx
    rcases hx with ⟨r', hr', s, hs, rfl⟩
    rw [add_lie, show ⁅s, r⁆ = 0 by rw [← lie_skew, hcomm_RS r hr s hs, neg_zero], add_zero]
    -- Show `∀ u v ∈ R, ⁅u, v⁆ = 0` via `R = ⨆ j, Is j`!
    have hR_ab : ∀ u v : R, ⁅(u : L), (v : L)⁆ = 0 := by
      intro u v
      have hu : u ∈ ⨆ j : Fin k, (Is j).toSubmodule := htop ▸ trivial
      have hleft : ∀ u ∈ ⨆ j : Fin k, (Is j).toSubmodule, ⁅(u : L), (v : L)⁆ = 0 := by
        intro u hu
        induction hu using Submodule.iSup_induction' with
        | mem j a ha =>
          have hv : v ∈ ⨆ i : Fin k, (Is i).toSubmodule := htop ▸ trivial
          have hright : ∀ v ∈ ⨆ i : Fin k, (Is i).toSubmodule, ⁅(a : L), (v : L)⁆ = 0 := by
            intro v hv
            induction hv using Submodule.iSup_induction' with
            | mem i b hb =>
              by_cases hij : j = i
              · subst hij; exact hI_ab j ⟨a, ha⟩ ⟨b, hb⟩
              · have hdisj : Disjoint (Is j).toSubmodule (Is i).toSubmodule := hind.pairwiseDisjoint hij
                have hmem1 : ⁅(a : L), b⁆ ∈ (Is j).toSubmodule := by
                  have h1 : ⁅(b : L), a⁆ ∈ Is j := (Is j).lie_mem ha
                  have h2 : ⁅(a : L), b⁆ = -⁅(b : L), a⁆ := Subtype.ext (by
                    change ⁅(a : L), (b : L)⁆ = -⁅(b : L), (a : L)⁆; exact (lie_skew _ _).symm)
                  rw [h2]; exact (Is j).neg_mem h1
                have hmem2 : ⁅(a : L), b⁆ ∈ (Is i).toSubmodule := (Is i).lie_mem hb
                have h0 : ⁅(a : L), b⁆ = 0 := Submodule.disjoint_def.mp hdisj _ hmem1 hmem2
                exact congrArg Subtype.val h0
            | zero => simp
            | add _ _ _ _ h1 h2 => rw [AddSubmonoid.coe_add, lie_add, h1, h2, add_zero]
          exact hright v hv
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [AddSubmonoid.coe_add, add_lie, h1, h2, add_zero]
      exact hleft u hu
    exact hR_ab ⟨r', hr'⟩ ⟨r, hr⟩
  -- `HasCentralRadical F L` means `radical F L = center F L` (equality follows since `center ≤ radical`)!
  have hZ_le_R : LieAlgebra.center F L ≤ R :=
    le_sSup (s := {I : LieIdeal F L | LieAlgebra.IsSolvable I})
      (show LieAlgebra.IsSolvable (LieAlgebra.center F L) from inferInstance)
  exact ⟨le_antisymm hR_le_Z hZ_le_R⟩

/-- **Exercise 6.5(d)** (Humphreys p. 31): If `L` is reductive (`CharZero F`, `IsAlgClosed F`),
then every finite-dimensional representation of `L` in which `Z(L)` acts by semisimple
endomorphisms is completely reducible. -/
theorem exercise_6_5_d {F L V : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [IsReductive F L]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LieRingModule L V] [LieModule F L V]
    (hZ : ∀ z : LieAlgebra.center F L, (LieModule.toEnd F (LieAlgebra.center F L) V z).IsSemisimple) :
    ComplementedLattice (LieSubmodule F L V) ∧ IsCompletelyReducible F L V := by
  have : ComplementedLattice (LieSubmodule F L V) :=
    TauCeti.complementedLattice_lieSubmodule_of_isSemisimple_center hZ
  exact ⟨inferInstance, TauCeti.exists_isInternal_isIrreducible F L V⟩

/-- **Exercise 6.6** (Humphreys p. 31): Let `L` be a finite-dimensional simple Lie algebra
(`CharZero F`, `IsAlgClosed F`). If `β` and `γ` are two nondegenerate symmetric associative
bilinear forms on `L`, then `β` and `γ` are proportional (`∃ c ≠ 0, γ = c • β`). -/
theorem exercise_6_6 {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.IsSimple F L]
    {β γ : LinearMap.BilinForm F L}
    (hβ_nd : β.Nondegenerate) (hβ_assoc : ∀ x y z : L, β ⁅x, y⁆ z = β x ⁅y, z⁆)
    (hγ_nd : γ.Nondegenerate) (hγ_assoc : ∀ x y z : L, γ ⁅x, y⁆ z = γ x ⁅y, z⁆) :
    ∃ c : F, c ≠ 0 ∧ γ = c • β := by
  have : LieModule.IsIrreducible F L L := isIrreducible_ad_of_isSimple
  have : LieAlgebra.IsKilling F L := inferInstance
  have hinv_of_assoc : ∀ B : LinearMap.BilinForm F L,
      (∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) → B.lieInvariant L := fun B hB x y z => by
    have h1 := hB y x z
    rw [← lie_skew y x, map_neg, LinearMap.neg_apply] at h1
    rw [← h1]
    abel
  obtain ⟨a, rfl⟩ := TauCeti.LieAlgebra.exists_eq_smul_killingForm (hinv_of_assoc β hβ_assoc)
  obtain ⟨b, rfl⟩ := TauCeti.LieAlgebra.exists_eq_smul_killingForm (hinv_of_assoc γ hγ_assoc)
  have hnt : Nontrivial L := LieAlgebra.IsSimple.nontrivial F L
  have ha0 : a ≠ 0 := by
    intro h0; subst h0; rw [zero_smul] at hβ_nd
    exact LinearMap.BilinForm.not_nondegenerate_zero F L hβ_nd
  have hb0 : b ≠ 0 := by
    intro h0; subst h0; rw [zero_smul] at hγ_nd
    exact LinearMap.BilinForm.not_nondegenerate_zero F L hγ_nd
  refine ⟨b / a, div_ne_zero hb0 ha0, ?_⟩
  rw [smul_smul, div_mul_cancel₀ b ha0]

/-- **Exercise 6.7** (Humphreys p. 31): Assuming `sl(n, F)` (`n ≥ 2`) is simple, using Exercise 6.6
derive `κ(X, Y) = 2n Tr(XY)` on `sl(n, F)` (also unconditionally true for all `n` by
`killingForm_sl_apply`). -/
theorem exercise_6_7_from_simple {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (n : ℕ) (hn : 2 ≤ n) [LieAlgebra.IsSimple F (LieAlgebra.SpecialLinear.sl (Fin n) F)]
    (X Y : LieAlgebra.SpecialLinear.sl (Fin n) F) :
    killingForm F (LieAlgebra.SpecialLinear.sl (Fin n) F) X Y =
      2 * (n : F) * (X.1 * Y.1).trace := by
  -- Both `κ` and `β(X, Y) = Tr(XY)` are nondegenerate symmetric associative forms on `sl(n, F)`!
  let φ : LieAlgebra.SpecialLinear.sl (Fin n) F →ₗ⁅F⁆ Module.End F (Fin n → F) :=
    { toFun := fun A => Matrix.toLin' A.1
      map_add' := fun _ _ => map_add Matrix.toLin' _ _
      map_smul' := fun _ _ => map_smul Matrix.toLin' _ _
      map_lie' := fun {A B} => by
        change Matrix.toLin' (A.1 * B.1 - B.1 * A.1) = Matrix.toLin' A.1 * Matrix.toLin' B.1 -
          Matrix.toLin' B.1 * Matrix.toLin' A.1
        rw [map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]
        rfl }
  have hφ_inj : Function.Injective φ := fun A B h => by
    apply Subtype.ext
    exact Matrix.toLin'.injective h
  have hβ_nd : (repTraceForm φ).Nondegenerate := repTraceForm_nondegenerate φ hφ_inj
  have hβ_val : ∀ A B : LieAlgebra.SpecialLinear.sl (Fin n) F,
      repTraceForm φ A B = (A.1 * B.1).trace := fun A B => by
    rw [repTraceForm_apply]
    change LinearMap.trace F (Fin n → F) (Matrix.toLin' A.1 ∘ₗ Matrix.toLin' B.1) = (A.1 * B.1).trace
    rw [← Matrix.toLin'_mul, LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (Fin n))]
    have hmat : LinearMap.toMatrix (Pi.basisFun F (Fin n)) (Pi.basisFun F (Fin n))
        (Matrix.toLin' (A.1 * B.1)) = A.1 * B.1 := by
      ext i j; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [hmat]
  have : LieAlgebra.IsKilling F (LieAlgebra.SpecialLinear.sl (Fin n) F) := inferInstance
  obtain ⟨c, -, hc⟩ := exercise_6_6 (F := F) (L := LieAlgebra.SpecialLinear.sl (Fin n) F)
    hβ_nd (repTraceForm_isSymm_and_associative φ).2.2
    (LieAlgebra.IsKilling.killingForm_nondegenerate F _)
    (killingForm_isSymm_and_associative (F := F)).2
  -- Evaluate `κ = c • β` at `h = e_{00} - e_{11}` to determine `c = 2n`!
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let h : LieAlgebra.SpecialLinear.sl (Fin n) F := LieAlgebra.SpecialLinear.singleSubSingle i0 i1 (1 : F)
  have hβ_hh : repTraceForm φ h h = 2 := by
    rw [hβ_val]
    have hne : i0 ≠ i1 := by intro heq; have := congrArg Fin.val heq; norm_num [i0, i1] at this
    have hsq : h.1 * h.1 = Matrix.single i0 i0 (1 : F) + Matrix.single i1 i1 (1 : F) := by
      ext r s
      simp only [h, LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single r]
      · by_cases hr0 : i0 = r <;> by_cases hr1 : i1 = r <;> by_cases hrs : r = s
        · subst hr0; exact absurd hr1.symm hne
        · subst hr0; exact absurd hr1.symm hne
        · subst hr0; subst hrs; simp [hne.symm]
        · subst hr0; simp [hrs, hne.symm]
        · subst hr1; subst hrs; simp [hne]
        · subst hr1; simp [hrs, hne]
        · simp [hr0, hr1]
        · simp [hr0, hr1]
      · intro k _ hkr
        have h1 : ¬ (i0 = r ∧ i0 = k) := fun ⟨a, b⟩ => hkr (b.symm.trans a)
        have h2 : ¬ (i1 = r ∧ i1 = k) := fun ⟨a, b⟩ => hkr (b.symm.trans a)
        simp [h1, h2]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hsq, Matrix.trace_add, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same]
    norm_num
  have hκ_hh : killingForm F (LieAlgebra.SpecialLinear.sl (Fin n) F) h h = 4 * (n : F) := by
    rw [killingForm_sl_apply]
    have : (h.1 * h.1).trace = 2 := by rw [← hβ_val]; exact hβ_hh
    rw [this]; ring
  have hc_val : c = 2 * (n : F) := by
    have hev := congrArg (fun B : LinearMap.BilinForm F _ => B h h) hc
    simp only [LinearMap.smul_apply, smul_eq_mul] at hev
    rw [hκ_hh, hβ_hh] at hev
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    linear_combination -(2 : F)⁻¹ * hev
  have hXY := congrArg (fun B : LinearMap.BilinForm F _ => B X Y) hc
  simp only [LinearMap.smul_apply, smul_eq_mul] at hXY
  rw [hXY, hc_val, hβ_val]

/-- **Exercise 6.8** (Humphreys p. 31): Under the canonical identification
`Module.Dual F (L ⊗[F] L) ≃ LinearMap.BilinForm F L`, a bilinear form `β` on `L` is associative
(`β([x, y], z) = β(x, [y, z])`) if and only if `L · β = 0` in the dual tensor `L`-module
`(L ⊗ L)*`. -/
theorem exercise_6_8 {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (β : LinearMap.BilinForm F L) :
    let βDual : Module.Dual F (L ⊗[F] L) := TensorProduct.lift β
    (∀ x y z : L, β ⁅x, y⁆ z = β x ⁅y, z⁆) ↔
    ∀ x : L, ⁅x, βDual⁆ = 0 := by
  intro βDual
  have hact : ∀ x y z : L, ⁅x, βDual⁆ (y ⊗ₜ[F] z) = -(β ⁅x, y⁆ z + β y ⁅x, z⁆) := fun x y z => by
    rw [Module.Dual.lie_apply, TensorProduct.LieModule.lie_tmul_right, map_add]
    simp [βDual]
  constructor
  · intro hassoc x
    apply TensorProduct.ext'
    intro y z
    rw [hact, LinearMap.zero_apply, neg_eq_zero]
    have h1 := hassoc y x z
    rw [← lie_skew y x, map_neg, LinearMap.neg_apply] at h1
    rw [← h1]
    abel
  · intro hzero x y z
    have h0 := congrArg (fun f : Module.Dual F (L ⊗[F] L) => f (x ⊗ₜ[F] z)) (hzero y)
    rw [hact, LinearMap.zero_apply, neg_eq_zero] at h0
    rw [← lie_skew y x, map_neg, LinearMap.neg_apply] at h0
    exact eq_of_sub_eq_zero (by linear_combination -h0)

/-- **Exercise 6.9** (Humphreys p. 31): Let `L'` be a semisimple Lie subalgebra of a semisimple
Lie algebra `L` (`CharZero F`, `IsAlgClosed F`, `dim L < ∞`). Then for every `x ∈ L'`, the
abstract Jordan decomposition of `x` in `L'` coincides with its abstract Jordan decomposition
in `L`. -/
theorem exercise_6_9 {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (L' : LieSubalgebra F L) [LieAlgebra.HasTrivialRadical F L'] (x : L') :
    have : LieAlgebra.IsKilling F L := inferInstance
    have : LieAlgebra.IsKilling F L' := inferInstance
    (TauCeti.LieAlgebra.semisimplePart F (L := L') x : L) =
      TauCeti.LieAlgebra.semisimplePart F (L := L) (x : L) ∧
    (TauCeti.LieAlgebra.nilpotentPart F (L := L') x : L) =
      TauCeti.LieAlgebra.nilpotentPart F (L := L) (x : L) := by
  have : LieAlgebra.IsKilling F L := inferInstance
  have : LieAlgebra.IsKilling F L' := inferInstance
  -- Apply Corollary 6.4 to the representation `φ = (ad_L).comp L'.incl : L' →ₗ⁅F⁆ Module.End F L`!
  let φ : L' →ₗ⁅F⁆ Module.End F L := (LieAlgebra.ad F L).comp L'.incl
  obtain ⟨-, hss, hnil, -, -, -⟩ := corollary_6_4 (F := F) φ x
  let s' : L' := TauCeti.LieAlgebra.semisimplePart F (L := L') x
  let n' : L' := TauCeti.LieAlgebra.nilpotentPart F (L := L') x
  have hcomm : ⁅(n' : L), (s' : L)⁆ = 0 :=
    congrArg Subtype.val (TauCeti.LieAlgebra.lie_nilpotentPart_semisimplePart F (L := L') x)
  have hsum : (x : L) = (n' : L) + (s' : L) :=
    (congrArg Subtype.val (TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart F (L := L') x)).symm
  have hjd : ((n' : L), (s' : L)) = TauCeti.LieAlgebra.jordanDecomposition F (x : L) :=
    (TauCeti.LieAlgebra.eq_jordanDecomposition_iff F (x : L) (n' : L) (s' : L)).mpr
      ⟨hnil, hss, hcomm, hsum⟩
  exact ⟨congrArg Prod.snd hjd, congrArg Prod.fst hjd⟩

end Sec6_Exercises

end HumphreysCh2
