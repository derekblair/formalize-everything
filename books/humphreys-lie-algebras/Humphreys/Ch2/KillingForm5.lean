import Humphreys.Ch2.LieAndCartan4
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Lie.GeneralLinear.Killing
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Killing.JordanDecomposition.Canonical
import TauCeti.Algebra.Lie.Sl2.Killing
import TauCeti.Algebra.Lie.Whitehead

/-!
# Humphreys, Chapter II, §5 — Killing Form (pp. 21–24)

Formalization of J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*
(Springer GTM 9, 1972; 3rd printing, revised, 1980), Chapter II, §5:

- **§5.1 Criterion for semisimplicity (pp. 21–22):** Symmetry, associativity, and ideal radical of
  the Killing form `κ(x, y) = Tr(ad x ad y)`, **Lemma 5.1** (`κ_I = κ|_{I × I}` for ideals `I ◁ L`),
  Gram-determinant nondegeneracy test, universal `sl(n, F)` Killing formula `κ(X, Y) = 2n Tr(XY)`
  in every characteristic, explicit `sl(2, F)` Killing matrix and determinant `-128`, equivalence of
  `Rad L = 0` with having no nonzero abelian ideals, **Theorem 5.1** (Cartan's semisimplicity
  criterion `Rad L = 0 ↔ κ` nondegenerate), and `rad(κ) ≤ Rad L`.
- **§5.2 Simple ideals of `L` (pp. 22–23):** **Theorem 5.2** (unique internal direct-sum
  decomposition `L = L_1 ⊕ … ⊕ L_t` of semisimple `L` into simple ideals, with `κ_{L_i} = κ|_{L_i × L_i}`),
  and **Corollary 5.2** (`L = [LL]`, ideals and homomorphic images are semisimple, every ideal is a
  sum of simple ideals).
- **§5.3 Inner derivations (p. 23):** Identity `(*)` (`[δ, ad x] = ad(δ x)`) and **Theorem 5.3**
  (`ad L = Der L` for semisimple `L`).
- **§5.4 Abstract Jordan decomposition (p. 24):** Existence and uniqueness of `x = x_s + x_n` in any
  semisimple Lie algebra, and agreement with usual Jordan decomposition in `sl(V)`.
- **Exercises 5.1–5.8 (p. 24):** All 8 exercises formalized literally (including both the specific
  `psl(3, F)` char-3 counterexample from Humphreys's hint and a universal prime-characteristic
  counterexample for every prime `p` in Exercise 5.6).
-/

open Matrix LieAlgebra LieModule Module Module.End
open HumphreysCh1
open scoped DirectSum

universe u

namespace HumphreysCh2

open scoped HumphreysCh1.AssocLie

/-! ## §5.1 Criterion for semisimplicity (pp. 21–22) -/

section Sec5_1

variable {F : Type*} [Field F]

/-- **Humphreys §5.1 (p. 21):** The Killing form `κ(x, y) = Tr(ad x ad y)` is symmetric and
associative (`κ([x, y], z) = κ(x, [y, z])`). -/
theorem killingForm_isSymm_and_associative {L : Type*} [LieRing L] [LieAlgebra F L] :
    LinearMap.IsSymm (killingForm F L) ∧
    ∀ x y z : L, killingForm F L ⁅x, y⁆ z = killingForm F L x ⁅y, z⁆ :=
  ⟨LieModule.traceForm_isSymm F L L, fun x y z => LieModule.traceForm_apply_lie_apply F L L x y z⟩

/-- **Lemma 5.1** (Humphreys p. 21): Let `I` be an ideal of `L` (`dim L < ∞`, arbitrary field `F`).
If `κ` is the Killing form of `L` and `κ_I` the Killing form of `I` (viewed as Lie algebra), then
`κ_I = κ|_{I × I}`. -/
theorem lemma_5_1 {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (I : LieIdeal F L) (x y : I) :
    killingForm F I x y = killingForm F L (x : L) (y : L) :=
  congrArg (fun B : LinearMap.BilinForm F I => B x y) (LieIdeal.killingForm_eq (R := F) (L := L) I)

/-- **Humphreys §5.1 (p. 22):** Practical Gram-matrix determinant test for nondegeneracy of any
symmetric bilinear form `β` (in particular the Killing form `κ`) relative to a basis `b`. -/
theorem bilinForm_nondegenerate_iff_det_ne_zero {V ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module F V] (b : Module.Basis ι F V) (β : LinearMap.BilinForm F V)
    (hsym : LinearMap.IsSymm β) :
    β.Nondegenerate ↔ (LinearMap.BilinForm.toMatrix b β).det ≠ 0 := by
  rw [LinearMap.BilinForm.Nondegenerate, hsym.isRefl.nondegenerate_iff_separatingLeft,
    LinearMap.separatingLeft_iff_ker_eq_bot]
  -- `ker β = ⊥ ↔ Function.Injective β`
  rw [LinearMap.ker_eq_bot]
  have hmat : LinearMap.BilinForm.toMatrix b β =
      LinearMap.toMatrix b b.dualBasis β := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr]
    exact hsym.eq _ _
  rw [hmat, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  have : FiniteDimensional F V := Module.Finite.of_basis b
  have heq : IsUnit (LinearMap.toMatrix b b.dualBasis β) ↔ Function.Bijective β := by
    constructor
    · intro hu
      let M := LinearMap.toMatrix b b.dualBasis β
      obtain ⟨N, hMN, hNM⟩ := isUnit_iff_exists.mp hu
      let g : Module.Dual F V →ₗ[F] V := Matrix.toLin b.dualBasis b N
      have hcomp1 : g.comp β = LinearMap.id := by
        apply (LinearMap.toMatrix b b).injective
        rw [LinearMap.toMatrix_comp b b.dualBasis b, LinearMap.toMatrix_toLin, hNM,
          LinearMap.toMatrix_id]
      have hcomp2 : LinearMap.comp β g = LinearMap.id := by
        apply (LinearMap.toMatrix b.dualBasis b.dualBasis).injective
        rw [LinearMap.toMatrix_comp b.dualBasis b b.dualBasis, LinearMap.toMatrix_toLin, hMN,
          LinearMap.toMatrix_id]
      refine ⟨fun x y h => ?_, fun f => ⟨g f, ?_⟩⟩
      · have hx := LinearMap.congr_fun hcomp1 x
        have hy := LinearMap.congr_fun hcomp1 y
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
        rw [← hx, h, hy]
      · simpa using LinearMap.congr_fun hcomp2 f
    · intro hbij
      let e := LinearEquiv.ofBijective β hbij
      refine isUnit_iff_exists.mpr ⟨LinearMap.toMatrix b.dualBasis b e.symm.toLinearMap, ?_, ?_⟩
      · rw [← LinearMap.toMatrix_comp b.dualBasis b b.dualBasis]
        have : LinearMap.comp β e.symm.toLinearMap = LinearMap.id :=
          LinearMap.ext fun f => e.apply_symm_apply f
        rw [this, LinearMap.toMatrix_id]
      · rw [← LinearMap.toMatrix_comp b b.dualBasis b]
        have : e.symm.toLinearMap.comp β = LinearMap.id :=
          LinearMap.ext fun v => e.symm_apply_apply v
        rw [this, LinearMap.toMatrix_id]
  rw [heq]
  have hfin : Module.finrank F V = Module.finrank F (Module.Dual F V) :=
    (Subspace.dual_finrank_eq (K := F) (V := V)).symm
  exact ⟨fun hinj => ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin |>.mp hinj⟩,
    fun hbij => hbij.1⟩

/-- `sl(n, F)` viewed as a `LieIdeal` of `gl(n, F) = Matrix (Fin n) (Fin n) F` (every commutator
has trace `0`). -/
def slAsIdeal (n : ℕ) (F : Type*) [Field F] : LieIdeal F (Matrix (Fin n) (Fin n) F) where
  toSubmodule := (LieAlgebra.SpecialLinear.sl (Fin n) F).toSubmodule
  lie_mem {A B} _ := by
    change (A * B - B * A).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- **Universal Killing form of `sl(n, F)` (arbitrary characteristic):**
`κ(X, Y) = 2n Tr(XY)` for all `X, Y ∈ sl(n, F)`, proved via Lemma 5.1 (`LieIdeal.killingForm_eq`)
and `Matrix.killingForm_apply`. -/
theorem killingForm_sl_apply (n : ℕ) (X Y : LieAlgebra.SpecialLinear.sl (Fin n) F) :
    killingForm F (LieAlgebra.SpecialLinear.sl (Fin n) F) X Y =
      2 * (n : F) * (X.1 * Y.1).trace := by
  let e : slAsIdeal n F ≃ₗ⁅F⁆ LieAlgebra.SpecialLinear.sl (Fin n) F :=
    { toFun := fun A => ⟨A.1, A.2⟩
      invFun := fun A => ⟨A.1, A.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  have h1 : killingForm F (LieAlgebra.SpecialLinear.sl (Fin n) F) X Y =
      killingForm F (slAsIdeal n F) ⟨X.1, X.2⟩ ⟨Y.1, Y.2⟩ :=
    LieAlgebra.killingForm_of_equiv_apply e ⟨X.1, X.2⟩ ⟨Y.1, Y.2⟩
  have h2 := lemma_5_1 (F := F) (slAsIdeal n F) ⟨X.1, X.2⟩ ⟨Y.1, Y.2⟩
  have h3 := Matrix.killingForm_apply (R := F) X.1 Y.1
  have htrX : X.1.trace = 0 := X.2
  have htrY : Y.1.trace = 0 := Y.2
  rw [h1, h2, h3, Fintype.card_fin, htrX, htrY]
  ring

/-- **Humphreys §5.1 (p. 22) `sl(2, F)` example:** Relative to the standard ordered basis `(x, h, y)`
of `sl(2, F)`, the Killing form `κ` has matrix `[[0, 0, 4], [0, 8, 0], [4, 0, 0]]`, determinant
`-128`, and is nondegenerate whenever `char F ≠ 2`. -/
theorem killingForm_sl2_matrix :
    LinearMap.BilinForm.toMatrix (sl2OrderedBasis F)
      (killingForm F (LieAlgebra.SpecialLinear.sl (Fin 2) F)) =
      !![(0 : F), 0, 4; 0, 8, 0; 4, 0, 0] ∧
    (LinearMap.BilinForm.toMatrix (sl2OrderedBasis F)
      (killingForm F (LieAlgebra.SpecialLinear.sl (Fin 2) F))).det = -128 ∧
    ((2 : F) ≠ 0 → (killingForm F (LieAlgebra.SpecialLinear.sl (Fin 2) F)).Nondegenerate) := by
  have hmat : LinearMap.BilinForm.toMatrix (sl2OrderedBasis F)
      (killingForm F (LieAlgebra.SpecialLinear.sl (Fin 2) F)) =
      !![(0 : F), 0, 4; 0, 8, 0; 4, 0, 0] := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, killingForm_sl_apply]
    fin_cases i <;> fin_cases j <;>
      simp [sl2OrderedBasis_zero, sl2OrderedBasis_one, sl2OrderedBasis_two,
        sl2X, sl2H, sl2Y, Matrix.trace, Fin.sum_univ_two] <;> ring
  have hdet : (LinearMap.BilinForm.toMatrix (sl2OrderedBasis F)
      (killingForm F (LieAlgebra.SpecialLinear.sl (Fin 2) F))).det = -128 := by
    rw [hmat, Matrix.det_fin_three]
    simp; ring
  refine ⟨hmat, hdet, fun h2 => ?_⟩
  rw [bilinForm_nondegenerate_iff_det_ne_zero (sl2OrderedBasis F) _ (LieModule.traceForm_isSymm F _ _),
    hdet]
  have h128 : (-128 : F) = -((2 : F) ^ 7) := by ring
  rw [h128]
  exact neg_ne_zero.mpr (pow_ne_zero 7 h2)

/-- **Humphreys §5.1 (p. 22):** `Rad L = 0` iff `L` has no nonzero abelian ideals. -/
theorem hasTrivialRadical_iff_no_nonzero_abelian_ideals {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] :
    LieAlgebra.HasTrivialRadical F L ↔ ∀ I : LieIdeal F L, IsLieAbelian I → I = ⊥ :=
  LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals F L

/-- **Humphreys §5.1 (p. 22):** The radical `S` of the Killing form is an ideal contained in
`Rad L` (for `char F = 0`). -/
theorem killingForm_radical_le_radical [CharZero F] {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] :
    LieIdeal.killingCompl F L ⊤ ≤ LieAlgebra.radical F L :=
  LieAlgebra.killingCompl_top_le_radical F L

/-- **Theorem 5.1 (Cartan's Criterion for Semisimplicity)** (Humphreys p. 22): Let `L` be a
finite-dimensional Lie algebra over a field of characteristic `0`. Then `L` is semisimple
(`Rad L = 0`) if and only if its Killing form is nondegenerate. -/
theorem theorem_5_1 [CharZero F] {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] :
    LieAlgebra.HasTrivialRadical F L ↔ (killingForm F L).Nondegenerate := by
  rw [LieAlgebra.hasTrivialRadical_iff_isKilling F L,
    TauCeti.isKilling_iff_killingForm_nondegenerate]

end Sec5_1

/-! ## §5.2 Simple ideals of `L` (pp. 22–23) -/

section Sec5_2

variable {F : Type*} [Field F] [CharZero F]

/-- Helper: Right-ideal bracket closure `x ∈ I ⟹ ⁅x, y⁆ ∈ I`. -/
private lemma ideal_lie_right {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) {x y : L} (hx : x ∈ I) : ⁅x, y⁆ ∈ I := by
  rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx)

omit [CharZero F] in
/-- Any ideal of a direct-summand ideal `I` (`L = I ⊕ J`) is an ideal of `L`, and `[I, J] = 0`. -/
private theorem ideal_of_isCompl_is_ideal {L : Type*} [LieRing L] [LieAlgebra F L]
    {I J : LieIdeal F L} (hIJ : IsCompl I J) (K : LieIdeal F I) :
    ∃ K' : LieIdeal F L, K'.toSubmodule = K.toSubmodule.map I.toSubmodule.subtype := by
  have hcomm : ∀ x ∈ I, ∀ y ∈ J, ⁅x, y⁆ = 0 := by
    intro x hx y hy
    have hmem : ⁅x, y⁆ ∈ I ⊓ J := ⟨ideal_lie_right I hx, J.lie_mem hy⟩
    rwa [hIJ.inf_eq_bot, LieSubmodule.mem_bot] at hmem
  refine ⟨{ K.toSubmodule.map I.toSubmodule.subtype with
    lie_mem := fun {z w} hw => by
      rcases hw with ⟨u, hu, rfl⟩
      have hz : z ∈ I ⊔ J := by rw [hIJ.sup_eq_top]; trivial
      rw [LieSubmodule.mem_sup] at hz
      rcases hz with ⟨x, hx, y, hy, rfl⟩
      change ⁅x + y, (u : L)⁆ ∈ K.toSubmodule.map I.toSubmodule.subtype
      rw [add_lie, show ⁅y, (u : L)⁆ = 0 by rw [← lie_skew, hcomm u.1 u.2 y hy, neg_zero],
        add_zero]
      exact ⟨⁅⟨x, hx⟩, u⁆, K.lie_mem hu, rfl⟩ }, rfl⟩

/-- Helper: Any ideal `I` of a finite-dimensional semisimple Lie algebra `L` is itself semisimple
(`HasTrivialRadical F I`). -/
theorem hasTrivialRadical_of_lieIdeal {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L] (I : LieIdeal F L) :
    LieAlgebra.HasTrivialRadical F I := by
  have : LieAlgebra.IsKilling F L := inferInstance
  have hIJ : IsCompl I I.killingCompl := I.isCompl_killingCompl
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro K hKab
  obtain ⟨K', hK'⟩ := ideal_of_isCompl_is_ideal hIJ K
  have hK'ab : IsLieAbelian K' := by
    refine ⟨fun a b => ?_⟩
    have ha : (a : L) ∈ K.toSubmodule.map I.toSubmodule.subtype := hK' ▸ a.2
    have hb : (b : L) ∈ K.toSubmodule.map I.toSubmodule.subtype := hK' ▸ b.2
    rcases ha with ⟨u, hu, hua⟩
    rcases hb with ⟨v, hv, hvb⟩
    apply Subtype.ext
    change ⁅(a : L), (b : L)⁆ = 0
    rw [← hua, ← hvb]
    have h0 : ⁅(⟨u, hu⟩ : K), (⟨v, hv⟩ : K)⁆ = 0 := hKab.trivial _ _
    exact congrArg (fun t : K => (t.1 : L)) h0
  have hK'bot : K' = ⊥ :=
    (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals F L).mp inferInstance K' hK'ab
  rw [eq_bot_iff]
  intro u hu
  have hu' : (u : L) ∈ K' := by rw [← LieSubmodule.mem_toSubmodule, hK']; exact ⟨u, hu, rfl⟩
  rw [hK'bot, LieSubmodule.mem_bot] at hu'
  rw [LieSubmodule.mem_bot]
  exact Subtype.ext hu'

/-- Helper: existence of a finite family of simple ideals whose internal direct sum is `L`,
by strong induction on `dim L`. -/
private theorem theorem_5_2_exists_aux :
    ∀ (n : ℕ) (L : Type*) [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
      [LieAlgebra.HasTrivialRadical F L],
      Module.finrank F L = n →
      ∃ (t : ℕ) (Ls : Fin t → LieIdeal F L),
        (∀ i, LieAlgebra.IsSimple F (Ls i)) ∧
        DirectSum.IsInternal (fun i => (Ls i).toSubmodule) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L _ _ _ hss hdim
    by_cases hn0 : n = 0
    · have : Subsingleton L := Module.finrank_zero_iff.mp (hdim.trans hn0)
      refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      refine ⟨by simp [iSupIndep], ?_⟩
      rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    · have hnt : Nontrivial L := Module.nontrivial_of_finrank_pos (R := F) (by omega)
      -- Pick a minimal nonzero ideal `L₁` of `L` (minimizing `finrank F I` among `I ≠ ⊥`)
      have hex_ne : ∃ d : ℕ, ∃ I : LieIdeal F L, I ≠ ⊥ ∧ Module.finrank F I = d :=
        ⟨Module.finrank F L, ⊤, top_ne_bot, finrank_top F L⟩
      classical
      let d0 := Nat.find hex_ne
      obtain ⟨L1, hL1_ne, hL1_dim⟩ := Nat.find_spec hex_ne
      have hL1_min : ∀ I : LieIdeal F L, I ≠ ⊥ → d0 ≤ Module.finrank F I := fun I hIne =>
        Nat.find_min' hex_ne ⟨I, hIne, rfl⟩
      have : LieAlgebra.IsKilling F L := inferInstance
      have hcompl : IsCompl L1 L1.killingCompl := L1.isCompl_killingCompl
      -- `L1` is simple: non-abelian (since `HasTrivialRadical F L`) and no proper nonzero ideal!
      have hL1_notab : ¬ IsLieAbelian L1 := fun hab =>
        hL1_ne ((LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals F L).mp hss L1 hab)
      have hL1_simple : LieAlgebra.IsSimple F L1 := by
        refine ⟨fun K => ?_, hL1_notab⟩
        by_cases hK : K = ⊥
        · exact Or.inl hK
        · right
          obtain ⟨K', hK'⟩ := ideal_of_isCompl_is_ideal hcompl K
          have hK'ne : K' ≠ ⊥ := by
            intro hbot
            apply hK
            rw [eq_bot_iff]; intro u hu
            have hu' : (u : L) ∈ K' := by rw [← LieSubmodule.mem_toSubmodule, hK']; exact ⟨u, hu, rfl⟩
            rw [hbot, LieSubmodule.mem_bot] at hu'
            rw [LieSubmodule.mem_bot]
            exact Subtype.ext hu'
          have hK'le : K' ≤ L1 := by
            intro x hx
            have hx' : x ∈ K.toSubmodule.map L1.toSubmodule.subtype := hK' ▸ hx
            rcases hx' with ⟨u, -, rfl⟩; exact u.2
          have hdim_eq : Module.finrank F K' = Module.finrank F L1 :=
            le_antisymm (Submodule.finrank_mono hK'le) (hL1_dim ▸ hL1_min K' hK'ne)
          have hK'eq : K' = L1 :=
            LieSubmodule.toSubmodule_injective
              (Submodule.eq_of_le_of_finrank_eq hK'le hdim_eq)
          rw [eq_top_iff]; intro u _
          have hu : (u : L) ∈ K.toSubmodule.map L1.toSubmodule.subtype := by
            rw [← hK', hK'eq]; exact u.2
          rcases hu with ⟨v, hv, hvu⟩
          exact (Subtype.ext hvu) ▸ hv
      -- Apply IH to `L2 = L1.killingCompl`
      let L2 := L1.killingCompl
      have : LieAlgebra.HasTrivialRadical F L2 := hasTrivialRadical_of_lieIdeal L2
      have hL1_pos : 0 < Module.finrank F L1 := by
        have : Nontrivial L1 := (LieSubmodule.nontrivial_iff_ne_bot F L L).mpr hL1_ne
        exact Module.finrank_pos
      have hL2_lt : Module.finrank F L2 < n := by
        have hadd := Submodule.finrank_add_eq_of_isCompl (LieSubmodule.isCompl_toSubmodule.mpr hcompl)
        change Module.finrank F L1 + Module.finrank F L2 = Module.finrank F L at hadd
        rw [hdim] at hadd; omega
      obtain ⟨s, Ms, hMs_simple, hMs_int⟩ := ih (Module.finrank F L2) hL2_lt L2 rfl
      -- Lift each `Ms i : LieIdeal F L2` to a `LieIdeal F L`
      have hlift : ∀ i : Fin s, ∃ M' : LieIdeal F L,
          M'.toSubmodule = (Ms i).toSubmodule.map L2.toSubmodule.subtype := fun i =>
        ideal_of_isCompl_is_ideal hcompl.symm (Ms i)
      choose M' hM' using hlift
      let Ls : Fin (s + 1) → LieIdeal F L := Fin.cases L1 M'
      have hLs_simple : ∀ i : Fin (s + 1), LieAlgebra.IsSimple F (Ls i) := by
        intro i
        refine Fin.cases hL1_simple (fun j => ?_) i
        have hMj : LieAlgebra.IsSimple F (Ms j) := hMs_simple j
        -- `Ms j ≃ₗ⁅F⁆ M' j`
        let e : Ms j ≃ₗ⁅F⁆ M' j :=
          { toFun := fun u => ⟨(u.1 : L), by rw [← LieSubmodule.mem_toSubmodule, hM' j]; exact ⟨u.1, u.2, rfl⟩⟩
            invFun := fun v => ⟨⟨v.1, by
              have hv : v.1 ∈ (Ms j).toSubmodule.map L2.toSubmodule.subtype := hM' j ▸ v.2
              rcases hv with ⟨u, -, hvu⟩; exact hvu ▸ u.2⟩, by
              have hv : v.1 ∈ (Ms j).toSubmodule.map L2.toSubmodule.subtype := hM' j ▸ v.2
              rcases hv with ⟨u, hu, hvu⟩
              have hsub : (⟨v.1, hvu ▸ u.2⟩ : L2) = u := Subtype.ext hvu.symm
              simpa [hsub] using hu⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            map_lie' := fun {_ _} => rfl }
        refine ⟨fun I => ?_, fun hab => hMj.non_abelian ⟨fun a b => e.injective (by
          rw [LieHom.map_lie, map_zero]; exact hab.trivial (e a) (e b))⟩⟩
        have hI := hMj.eq_bot_or_eq_top (I.comap e.toLieHom)
        rcases hI with hbot | htop
        · left; rw [eq_bot_iff]; intro x hx
          have hmem : e.symm x ∈ I.comap e.toLieHom := by
            change e (e.symm x) ∈ I; exact hx
          rw [hbot, LieSubmodule.mem_bot] at hmem
          rw [LieSubmodule.mem_bot]
          have h0 : e (e.symm x) = 0 := by simpa only [map_zero] using congrArg e hmem
          exact (e.apply_symm_apply x).symm.trans h0
        · right; rw [eq_top_iff]; intro x _
          have hmem : e.symm x ∈ I.comap e.toLieHom := htop ▸ trivial
          exact hmem
      -- Internal direct sum of `Ls = Fin.cases L1 M'`
      have hLs_int : DirectSum.IsInternal (fun i => (Ls i).toSubmodule) := by
        rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hMs_int ⊢
        obtain ⟨hMs_ind, hMs_top⟩ := hMs_int
        have hM'_sup : ⨆ j : Fin s, (M' j).toSubmodule = L2.toSubmodule := by
          simp_rw [hM', ← Submodule.map_iSup, hMs_top, Submodule.map_top, Submodule.range_subtype]
        constructor
        · rw [iSupIndep_def]
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · -- `L1` disjoint from `⨆ j, M' j = L2`
            have hsup : ⨆ (k : Fin (s + 1)) (_ : k ≠ 0), (Ls k).toSubmodule = L2.toSubmodule := by
              rw [← hM'_sup]
              apply le_antisymm
              · refine iSup₂_le fun k hk => ?_
                refine Fin.cases (fun h => absurd rfl h) (fun j _ => le_iSup (fun j => (M' j).toSubmodule) j) k hk
              · refine iSup_le fun j => le_iSup₂_of_le j.succ (Fin.succ_ne_zero j) le_rfl
            rw [hsup]
            exact (LieSubmodule.isCompl_toSubmodule.mpr hcompl).disjoint
          · -- `M' j` disjoint from `L1 ⊔ ⨆ k ≠ j, M' k`
            have hsup : ⨆ (k : Fin (s + 1)) (_ : k ≠ j.succ), (Ls k).toSubmodule =
                L1.toSubmodule ⊔ ⨆ (k : Fin s) (_ : k ≠ j), (M' k).toSubmodule := by
              apply le_antisymm
              · refine iSup₂_le fun k hk => ?_
                refine Fin.cases (fun _ => le_sup_left) (fun k' hk' => ?_) k hk
                exact le_sup_of_le_right (le_iSup₂_of_le k' (fun h => hk' (by rw [h])) le_rfl)
              · refine sup_le (le_iSup₂_of_le 0 (Fin.succ_ne_zero j).symm le_rfl)
                  (iSup₂_le fun k' hk' => le_iSup₂_of_le k'.succ (fun h => hk' (Fin.succ_inj.mp h)) le_rfl)
            rw [hsup, Submodule.disjoint_def]
            intro x hxM hxR
            rw [Submodule.mem_sup] at hxR
            rcases hxR with ⟨a, haL1, b, hbM, rfl⟩
            have hM'le : ∀ k : Fin s, (M' k).toSubmodule ≤ L2.toSubmodule := fun k => by
              rw [hM' k]; rintro _ ⟨u, -, rfl⟩; exact u.2
            have hsumL2 : a + b ∈ L2.toSubmodule := hM'le j hxM
            have hbL2 : b ∈ L2.toSubmodule := by
              have : (⨆ (k : Fin s) (_ : k ≠ j), (M' k).toSubmodule) ≤ L2.toSubmodule :=
                iSup₂_le fun k _ => hM'le k
              exact this hbM
            have haL2 : a ∈ L2.toSubmodule := by simpa using L2.toSubmodule.sub_mem hsumL2 hbL2
            have ha0 : a = 0 :=
              Submodule.disjoint_def.mp (LieSubmodule.isCompl_toSubmodule.mpr hcompl).disjoint a haL1 haL2
            rw [ha0, zero_add] at hxM ⊢
            have hb_mem : (⟨b, hbL2⟩ : L2) ∈ Ms j := by
              change b ∈ (M' j).toSubmodule at hxM
              rw [hM' j] at hxM; rcases hxM with ⟨u, hu, hub⟩
              have hsub : (⟨b, hbL2⟩ : L2) = u := Subtype.ext hub.symm
              simpa [hsub] using hu
            have hb_sup : (⟨b, hbL2⟩ : L2) ∈ ⨆ (k : Fin s) (_ : k ≠ j), (Ms k).toSubmodule := by
              have hmap : (⨆ (k : Fin s) (_ : k ≠ j), (M' k).toSubmodule) =
                  (⨆ (k : Fin s) (_ : k ≠ j), (Ms k).toSubmodule).map L2.toSubmodule.subtype := by
                simp_rw [hM', Submodule.map_iSup]
              rw [hmap] at hbM; rcases hbM with ⟨u, hu, hub⟩
              have hsub : (⟨b, hbL2⟩ : L2) = u := Subtype.ext hub.symm
              simpa [hsub] using hu
            have hb0 : (⟨b, hbL2⟩ : L2) = 0 :=
              Submodule.disjoint_def.mp (iSupIndep_def.mp hMs_ind j) _ hb_mem hb_sup
            exact congrArg Subtype.val hb0
        · rw [eq_top_iff]
          have htop_eq : (⊤ : Submodule F L) = L1.toSubmodule ⊔ L2.toSubmodule :=
            (LieSubmodule.isCompl_toSubmodule.mpr hcompl).sup_eq_top.symm
          rw [htop_eq, ← hM'_sup]
          refine sup_le (le_iSup (fun i => (Ls i).toSubmodule) 0)
            (iSup_le fun j => le_iSup (fun i => (Ls i).toSubmodule) j.succ)
      exact ⟨s + 1, Ls, hLs_simple, hLs_int⟩

/-- **Theorem 5.2** (Humphreys p. 23): Let `L` be a finite-dimensional semisimple Lie algebra
(`char F = 0`). Then there exist simple ideals `L_1, …, L_t` of `L` such that
`L = L_1 ⊕ … ⊕ L_t` (internal direct sum, with `[L_i, L_j] = 0` for `i ≠ j`). Every simple ideal
of `L` coincides with a unique `L_i`. Moreover, the Killing form of `L_i` is the restriction of
`κ` to `L_i × L_i`. -/
theorem theorem_5_2 {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.HasTrivialRadical F L] :
    ∃ (t : ℕ) (Ls : Fin t → LieIdeal F L),
      (∀ i, LieAlgebra.IsSimple F (Ls i)) ∧
      DirectSum.IsInternal (fun i => (Ls i).toSubmodule) ∧
      (∀ i j, i ≠ j → ∀ x ∈ Ls i, ∀ y ∈ Ls j, ⁅x, y⁆ = 0) ∧
      (∀ I : LieIdeal F L, LieAlgebra.IsSimple F I → ∃! i : Fin t, I = Ls i) ∧
      (∀ i (x y : Ls i), killingForm F (Ls i) x y = killingForm F L (x : L) (y : L)) := by
  obtain ⟨t, Ls, hsimple, hint⟩ := theorem_5_2_exists_aux (F := F) (Module.finrank F L) L rfl
  obtain ⟨hind, htop⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hint
  have hcomm : ∀ i j, i ≠ j → ∀ x ∈ Ls i, ∀ y ∈ Ls j, ⁅x, y⁆ = 0 := by
    intro i j hij x hx y hy
    have hdisj : Disjoint (Ls i).toSubmodule (Ls j).toSubmodule := hind.pairwiseDisjoint hij
    exact Submodule.disjoint_def.mp hdisj ⁅x, y⁆
      (ideal_lie_right (Ls i) hx)
      ((Ls j).lie_mem hy)
  have huniq : ∀ I : LieIdeal F L, LieAlgebra.IsSimple F I → ∃! i : Fin t, I = Ls i := by
    intro I hI
    -- First show `∃ i, I = Ls i`
    have hex : ∃ i : Fin t, I = Ls i := by
      by_contra hno
      push Not at hno
      -- For every `i`, `I ⊓ Ls i = ⊥` (by simplicity of `I` and `Ls i`)
      have hinf : ∀ i : Fin t, I ⊓ Ls i = ⊥ := by
        intro i
        have hIsub : I.restrict (I ⊓ Ls i) = ⊥ ∨ I.restrict (I ⊓ Ls i) = ⊤ :=
          hI.eq_bot_or_eq_top _
        rcases hIsub with hbot | htopI
        · exact (LieIdeal.restrict_eq_bot_iff inf_le_left).mp hbot
        · have hIle : I ≤ Ls i := by
            intro x hx
            have hx' : (⟨x, hx⟩ : I) ∈ I.restrict (I ⊓ Ls i) := htopI ▸ trivial
            exact ((LieIdeal.mem_restrict (I := I) (J := I ⊓ Ls i)).mp hx').2
          -- Similarly `I` as a nonzero ideal of simple `Ls i` equals `Ls i`, contradicting `hno i`
          have hLsub := (hsimple i).eq_bot_or_eq_top ((Ls i).restrict I)
          rcases hLsub with hbotL | htopL
          · exfalso
            have hIbot : I = ⊥ := (LieIdeal.restrict_eq_bot_iff hIle).mp hbotL
            have hnt := hI.nontrivial
            obtain ⟨⟨x, hx⟩, hx0⟩ := exists_ne (0 : I)
            rw [hIbot, LieSubmodule.mem_bot] at hx
            exact hx0 (Subtype.ext hx)
          · exfalso; apply hno i
            refine le_antisymm hIle fun x hx => ?_
            have : (⟨x, hx⟩ : Ls i) ∈ (Ls i).restrict I := htopL ▸ trivial
            exact (LieIdeal.mem_restrict (I := Ls i) (J := I)).mp this
      -- Then `[I, Ls i] ≤ I ⊓ Ls i = ⊥` for all `i`, so `[I, L] = 0`, contradicting `Z(L) = 0`!
      have hIL : ∀ x ∈ I, ∀ y : L, ⁅x, y⁆ = 0 := by
        intro x hx y
        have hy : y ∈ ⨆ i : Fin t, (Ls i).toSubmodule := htop ▸ trivial
        induction hy using Submodule.iSup_induction' with
        | mem i z hz =>
          have hmem : ⁅x, z⁆ ∈ I ⊓ Ls i :=
            ⟨ideal_lie_right I hx, (Ls i).lie_mem hz⟩
          rwa [hinf i, LieSubmodule.mem_bot] at hmem
        | zero => exact lie_zero x
        | add _ _ _ _ h1 h2 => rw [lie_add, h1, h2, add_zero]
      have hIab : IsLieAbelian I := ⟨fun a b => Subtype.ext (hIL a.1 a.2 b.1)⟩
      exact hI.non_abelian hIab
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hji
    have hdisj : Disjoint (Ls j).toSubmodule (Ls i).toSubmodule := hind.pairwiseDisjoint hji
    have hbot : Ls i = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      exact Submodule.disjoint_def.mp hdisj x (hj ▸ hi ▸ hx) hx
    have hnt := (hsimple i).nontrivial
    obtain ⟨⟨x, hx⟩, hx0⟩ := exists_ne (0 : Ls i)
    rw [hbot, LieSubmodule.mem_bot] at hx
    exact hx0 (Subtype.ext hx)
  exact ⟨t, Ls, hsimple, hint, hcomm, huniq, fun i x y => lemma_5_1 (Ls i) x y⟩

/-- **Corollary 5.2** (Humphreys p. 23): If `L` is semisimple (`dim L < ∞`, `char F = 0`), then:
1. `L = [LL]`,
2. every ideal `I` of `L` is semisimple,
3. every homomorphic image of `L` is semisimple, and
4. every ideal `I` of `L` is a sum of certain simple ideals of `L`. -/
theorem corollary_5_2 {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.HasTrivialRadical F L] :
    derivedSeries F L 1 = ⊤ ∧
    (∀ I : LieIdeal F L, LieAlgebra.HasTrivialRadical F I) ∧
    (∀ (L' : Type*) [LieRing L'] [LieAlgebra F L'] (φ : L →ₗ⁅F⁆ L'),
      Function.Surjective φ → LieAlgebra.HasTrivialRadical F L') ∧
    (∀ I : LieIdeal F L, ∃ (S : Finset (LieIdeal F L)),
      (∀ J ∈ S, LieAlgebra.IsSimple F J) ∧ I = S.sup id) := by
  obtain ⟨t, Ls, hsimple, hint, hcomm, -, -⟩ := theorem_5_2 (F := F) (L := L)
  obtain ⟨hind, htop⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hint
  -- (1) `L = [L, L]`
  have hperf : derivedSeries F L 1 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmem_der : ∀ x ∈ ⨆ i : Fin t, (Ls i).toSubmodule, x ∈ derivedSeries F L 1 := by
      intro x hx
      induction hx using Submodule.iSup_induction' with
      | mem i z hz =>
        have hder_i : derivedSeries F (Ls i) 1 = ⊤ :=
          (HumphreysCh1.simple_center_eq_bot_and_derived_eq_top (F := F) (L := Ls i)).2
        have hz' : (⟨z, hz⟩ : Ls i) ∈ derivedSeries F (Ls i) 1 := hder_i ▸ trivial
        rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
          ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz'
        have hmap : ∀ u : Ls i, u ∈ Submodule.span F {w : Ls i | ∃ a ∈ (⊤ : LieIdeal F (Ls i)),
            ∃ b ∈ (⊤ : LieIdeal F (Ls i)), ⁅a, b⁆ = w} → (u : L) ∈ derivedSeries F L 1 := by
          intro u hu
          induction hu using Submodule.span_induction with
          | mem _ h =>
            rcases h with ⟨a, -, b, -, rfl⟩
            rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
            exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (a : L)) (LieSubmodule.mem_top (b : L))
          | zero => exact (derivedSeries F L 1).zero_mem
          | add _ _ _ _ h1 h2 => exact (derivedSeries F L 1).add_mem h1 h2
          | smul c _ _ h1 => exact (derivedSeries F L 1).smul_mem c h1
        exact hmap ⟨z, hz⟩ hz'
      | zero => exact (derivedSeries F L 1).zero_mem
      | add _ _ _ _ h1 h2 => exact (derivedSeries F L 1).add_mem h1 h2
    exact hmem_der x (htop ▸ trivial)
  -- (2) Every ideal is semisimple
  have hideal : ∀ I : LieIdeal F L, LieAlgebra.HasTrivialRadical F I :=
    fun I => hasTrivialRadical_of_lieIdeal I
  refine ⟨hperf, hideal, ?_, ?_⟩
  · -- (3) Every homomorphic image is semisimple (via `L' ≃ L ⧸ ker φ ≃ (ker φ)^⊥`)
    intro L' _ _ φ hsurj
    have : LieAlgebra.IsKilling F L := inferInstance
    let K := φ.ker
    let Kperp := K.killingCompl
    have hcompl : IsCompl K Kperp := K.isCompl_killingCompl
    have : LieAlgebra.HasTrivialRadical F Kperp := hasTrivialRadical_of_lieIdeal Kperp
    -- Restrict `φ` to `Kperp`: it is a bijective Lie homomorphism `Kperp ≃ₗ⁅F⁆ L'`!
    let ψ : Kperp →ₗ⁅F⁆ L' := φ.comp Kperp.incl
    have hψ_inj : Function.Injective ψ := by
      rw [← LieHom.ker_eq_bot, eq_bot_iff]
      intro u hu
      have huK : (u : L) ∈ K := hu
      have hu0 : (u : L) = 0 :=
        Submodule.disjoint_def.mp (LieSubmodule.isCompl_toSubmodule.mpr hcompl).disjoint
          (u : L) huK u.2
      rw [LieSubmodule.mem_bot]
      exact Subtype.ext hu0
    have hψ_surj : Function.Surjective ψ := by
      intro y
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ K ⊔ Kperp := by rw [hcompl.sup_eq_top]; trivial
      rw [LieSubmodule.mem_sup] at hx
      rcases hx with ⟨a, haK, b, hbKp, rfl⟩
      refine ⟨⟨b, hbKp⟩, ?_⟩
      change φ b = φ (a + b)
      rw [map_add, LieHom.mem_ker.mp haK, zero_add]
    exact LieAlgebra.hasTrivialRadical_of_equiv (LieEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
  · -- (4) Every ideal `I` is a sum of simple ideals (`{Ls i | Ls i ≤ I}`)
    classical
    intro I
    let idx := Finset.univ.filter (fun i : Fin t => Ls i ≤ I)
    refine ⟨idx.image Ls, ?_, ?_⟩
    · intro J hJ
      rcases Finset.mem_image.mp hJ with ⟨i, -, rfl⟩
      exact hsimple i
    · apply le_antisymm
      · intro x hxI
        have : LieAlgebra.HasTrivialRadical F I := hideal I
        have hx_sum : ∃ c : ∀ i : Fin t, Ls i, x = ∑ i : Fin t, (c i : L) := by
          have hcoe_sum : ∀ d : DirectSum (Fin t) (fun i => (Ls i).toSubmodule),
              DirectSum.coeLinearMap (fun i => (Ls i).toSubmodule) d = ∑ i : Fin t, (d i : L) := by
            intro d
            induction d using DirectSum.induction_on with
            | zero => simp
            | of i y =>
              rw [DirectSum.coeLinearMap_of, Finset.sum_eq_single i]
              · simp [DirectSum.of_eq_same]
              · intro j _ hji
                have h0 : (DirectSum.of (fun i => (Ls i).toSubmodule) i y) j = 0 :=
                  DirectSum.of_eq_of_ne (β := fun i => (Ls i).toSubmodule) i j y hji
                exact congrArg Subtype.val h0
              · intro hi; exact absurd (Finset.mem_univ i) hi
            | add d1 d2 h1 h2 =>
              rw [map_add, h1, h2, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => rfl
          let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun i => (Ls i).toSubmodule)) hint
          refine ⟨fun i => ⟨(e.symm x i : L), (e.symm x i).2⟩, ?_⟩
          have h1 := e.apply_symm_apply x
          change DirectSum.coeLinearMap (fun i => (Ls i).toSubmodule) (e.symm x) = x at h1
          rw [hcoe_sum] at h1
          exact h1.symm
        obtain ⟨c, rfl⟩ := hx_sum
        refine sum_mem fun i _ => ?_
        by_cases hci : (c i : L) = 0
        · rw [hci]; exact LieSubmodule.zero_mem _
        · have hLsi_le : Ls i ≤ I := by
            have hnotZ : ∃ y : Ls i, ⁅c i, y⁆ ≠ 0 := by
              by_contra hall; push Not at hall
              have hcZ : c i ∈ LieAlgebra.center F (Ls i) := fun y => by
                rw [← lie_skew, hall y, neg_zero]
              rw [(HumphreysCh1.simple_center_eq_bot_and_derived_eq_top (F := F) (L := Ls i)).1,
                LieSubmodule.mem_bot] at hcZ
              exact hci (congrArg Subtype.val hcZ)
            obtain ⟨y, hy⟩ := hnotZ
            have hbr_eq : ⁅∑ j : Fin t, (c j : L), (y : L)⁆ = ⁅(c i : L), (y : L)⁆ := by
              rw [sum_lie]
              rw [Finset.sum_eq_single i]
              · intro j _ hji; exact hcomm j i hji (c j).1 (c j).2 y.1 y.2
              · intro hi; exact absurd (Finset.mem_univ i) hi
            have hbr_inI : ⁅(c i : L), (y : L)⁆ ∈ I := by
              rw [← hbr_eq]; exact ideal_lie_right I hxI
            have hres_ne : (Ls i).restrict I ≠ ⊥ := by
              intro hbot
              have hmem : ⁅c i, y⁆ ∈ (Ls i).restrict I :=
                (LieIdeal.mem_restrict (I := Ls i) (J := I)).mpr hbr_inI
              rw [hbot, LieSubmodule.mem_bot] at hmem
              exact hy hmem
            have hres_top : (Ls i).restrict I = ⊤ :=
              ((hsimple i).eq_bot_or_eq_top _).resolve_left hres_ne
            intro z hz
            have : (⟨z, hz⟩ : Ls i) ∈ (Ls i).restrict I := hres_top ▸ trivial
            exact (LieIdeal.mem_restrict (I := Ls i) (J := I)).mp this
          have hi_idx : i ∈ idx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hLsi_le⟩
          have hle_sup : Ls i ≤ (idx.image Ls).sup id :=
            Finset.le_sup (f := id) (Finset.mem_image_of_mem Ls hi_idx)
          exact hle_sup (c i).2
      · refine Finset.sup_le fun J hJ => ?_
        rcases Finset.mem_image.mp hJ with ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2

end Sec5_2

/-! ## §5.3 Inner derivations (p. 23) & §5.4 Abstract Jordan decomposition (p. 24) -/

section Sec5_3_4

variable {F : Type*} [Field F] [CharZero F]

/-- **Humphreys §5.3 identity `(*)` (p. 23):** For any derivation `δ ∈ Der L` and `x ∈ L`,
`[δ, ad x] = ad (δ x)`. -/
theorem derivation_ad_bracket {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (δ : LieDerivation K L L) (x : L) :
    ⁅δ, LieDerivation.ad K L x⁆ = LieDerivation.ad K L (δ x) :=
  LieDerivation.lie_der_ad_eq_ad_der δ x

/-- **Theorem 5.3** (Humphreys p. 23): If `L` is semisimple (`dim L < ∞`, `char F = 0`), then
`ad L = Der L` (i.e., every derivation of `L` is inner). -/
theorem theorem_5_3 {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.HasTrivialRadical F L] (δ : LieDerivation F L L) :
    IsInnerDerivation (F := F) δ := by
  have : LieAlgebra.IsKilling F L := inferInstance
  obtain ⟨m, hm⟩ := LieDerivation.IsKilling.exists_eq_inner (K := F) (L := L) (M := L) δ
  refine ⟨-m, ?_⟩
  ext y
  have h1 := congrArg (fun d : LieDerivation F L L => d y) hm
  have had : LieDerivation.ad F L (-m) y = ⁅-m, y⁆ :=
    congrArg (fun f : Module.End F L => f y) (LieDerivation.coe_ad_apply_eq_ad_apply (-m))
  rw [had, neg_lie]
  have h2 : LieDerivation.inner F L L m y = ⁅y, m⁆ := rfl
  rw [h2, ← lie_skew] at h1
  simpa using h1.symm

omit [CharZero F] in
/-- Helper: Over an algebraically closed field (`dim V < ∞`), `x : Module.End F V` is semisimple
iff its eigenspaces span `V`. -/
theorem isSemisimple_iff_iSup_eigenspace_eq_top [IsAlgClosed F] {V : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (x : Module.End F V) :
    x.IsSemisimple ↔ ⨆ μ : F, x.eigenspace μ = ⊤ := by
  constructor
  · exact Module.End.IsSemisimple.iSup_eigenspace_eq_top
  · intro htop
    classical
    rw [isSemisimple_iff_diagonalizable]
    let decomp := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      x.eigenspaces_iSupIndep htop
    let b0 := decomp.collectedBasis fun μ => Module.finBasis F (x.eigenspace μ)
    have : Fintype ((μ : F) × Fin (Module.finrank F (x.eigenspace μ))) :=
      FiniteDimensional.fintypeBasisIndex b0
    let e : Fin (Module.finrank F V) ≃ ((μ : F) × Fin (Module.finrank F (x.eigenspace μ))) :=
      (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis b0])).symm
    refine ⟨b0.reindex e.symm, fun i => (e i).1, fun i => ?_⟩
    simp only [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact Module.End.mem_eigenspace_iff.mp (decomp.collectedBasis_mem _ (e i))

/-- **Humphreys §5.4 (p. 24) — Abstract Jordan decomposition:** For any finite-dimensional
semisimple Lie algebra `L` over an algebraically closed field of characteristic `0`, every `x ∈ L`
admits a unique decomposition `x = x_s + x_n` with `x_s` ad-semisimple, `x_n` ad-nilpotent, and
`[x_s, x_n] = 0`. -/
theorem abstractJordan_existsUnique [IsAlgClosed F] {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L] (x : L) :
    ∃! p : L × L,
      x = p.1 + p.2 ∧ (LieAlgebra.ad F L p.1).IsSemisimple ∧
      IsNilpotent (LieAlgebra.ad F L p.2) ∧ ⁅p.1, p.2⁆ = 0 := by
  have : LieAlgebra.IsKilling F L := inferInstance
  refine ⟨(TauCeti.LieAlgebra.semisimplePart F x, TauCeti.LieAlgebra.nilpotentPart F x),
    ⟨by rw [add_comm, TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart],
     TauCeti.LieAlgebra.isSemisimple_ad_semisimplePart F x,
     TauCeti.LieAlgebra.isNilpotent_ad_nilpotentPart F x,
     by rw [← lie_skew, TauCeti.LieAlgebra.lie_nilpotentPart_semisimplePart, neg_zero]⟩, ?_⟩
  rintro ⟨s, n⟩ ⟨hxeq, hss, hnil, hcomm⟩
  have heq : (n, s) = TauCeti.LieAlgebra.jordanDecomposition F x :=
    (TauCeti.LieAlgebra.eq_jordanDecomposition_iff F x n s).mpr
      ⟨hnil, hss, by rw [← lie_skew, hcomm, neg_zero], by rw [hxeq, add_comm]⟩
  exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)

/-- **Humphreys §5.4 (p. 24) — Agreement in `sl(V)`:** For `L = sl(V)` (`dim V < ∞`), the usual
Jordan-Chevalley parts `x_s, x_n ∈ End V` of `x ∈ sl(V)` both lie in `sl(V)` and coincide with the
abstract Jordan decomposition of `x` in `sl(V)`. -/
theorem abstractJordan_sl_eq_usual [IsAlgClosed F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (x : slEnd F V) :
    jordanSemisimplePart (F := F) (x : Module.End F V) ∈ slEnd F V ∧
    jordanNilpotentPart (F := F) (x : Module.End F V) ∈ slEnd F V ∧
    (have : LieAlgebra.HasTrivialRadical F (slEnd F V) := (exercise_4_1_slEnd (F := F) (V := V)).2
     have : LieAlgebra.IsKilling F (slEnd F V) := inferInstance
     ((TauCeti.LieAlgebra.semisimplePart F (L := slEnd F V) x) : Module.End F V) =
       jordanSemisimplePart (F := F) (x : Module.End F V) ∧
     ((TauCeti.LieAlgebra.nilpotentPart F (L := slEnd F V) x) : Module.End F V) =
       jordanNilpotentPart (F := F) (x : Module.End F V)) := by
  obtain ⟨hxeq, hss, hnil, hcomm⟩ := jordanParts_spec (F := F) (x : Module.End F V)
  have htr_n : LinearMap.trace F V (jordanNilpotentPart (F := F) (x : Module.End F V)) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have hn_mem : jordanNilpotentPart (F := F) (x : Module.End F V) ∈ slEnd F V := htr_n
  have hs_mem : jordanSemisimplePart (F := F) (x : Module.End F V) ∈ slEnd F V := by
    show LinearMap.trace F V (jordanSemisimplePart (F := F) (x : Module.End F V)) = 0
    have hxtr : LinearMap.trace F V (x : Module.End F V) = 0 := x.2
    rw [hxeq, map_add, htr_n, add_zero] at hxtr
    exact hxtr
  refine ⟨hs_mem, hn_mem, ?_⟩
  have : LieAlgebra.HasTrivialRadical F (slEnd F V) := (exercise_4_1_slEnd (F := F) (V := V)).2
  have : LieAlgebra.IsKilling F (slEnd F V) := inferInstance
  let xs : slEnd F V := ⟨jordanSemisimplePart (F := F) (x : Module.End F V), hs_mem⟩
  let xn : slEnd F V := ⟨jordanNilpotentPart (F := F) (x : Module.End F V), hn_mem⟩
  have hpair : (xn, xs) = TauCeti.LieAlgebra.jordanDecomposition F x := by
    rw [TauCeti.LieAlgebra.eq_jordanDecomposition_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (slEnd F V)
        (LieAlgebra.ad_nilpotent_of_nilpotent (R := F) hnil)
    · have had_ss := LieAlgebra.ad_isSemisimple_of_isSemisimple hss
      have hinv : ∀ z ∈ (slEnd F V).toSubmodule,
          LieAlgebra.ad F (Module.End F V) (xs : Module.End F V) z ∈ (slEnd F V).toSubmodule :=
        fun z hz => (slEnd F V).lie_mem xs.2 hz
      exact had_ss.restrict hinv
    · apply Subtype.ext
      change (xn : Module.End F V) * (xs : Module.End F V) -
        (xs : Module.End F V) * (xn : Module.End F V) = 0
      rw [hcomm.symm.eq, sub_self]
    · apply Subtype.ext
      change (x : Module.End F V) = (xn : Module.End F V) + (xs : Module.End F V)
      rw [hxeq, add_comm]
  exact ⟨congrArg (fun p => (p.2 : Module.End F V)) hpair.symm,
    congrArg (fun p => (p.1 : Module.End F V)) hpair.symm⟩

end Sec5_3_4

/-! ## §5 Exercises (p. 24) -/

section Sec5_Exercises

/-- **Exercise 5.1** (Humphreys p. 24): If `L` is nilpotent, the Killing form of `L` is identically
zero (holds over any field `F` of arbitrary characteristic). -/
theorem exercise_5_1 {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieRing.IsNilpotent L] :
    killingForm F L = 0 := by
  ext x y
  rw [killingForm_apply_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  have hnil : IsNilpotent (LieAlgebra.ad F L x ∘ₗ LieAlgebra.ad F L y) := by
    have hL : LieModule.IsNilpotent L L := inferInstance
    obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff F L L).mp hL
    refine ⟨k, ?_⟩
    ext z
    have hmem : ∀ m : ℕ, ((LieAlgebra.ad F L x ∘ₗ LieAlgebra.ad F L y) ^ m) z ∈
        LieModule.lowerCentralSeries F L L m := by
      intro m
      induction m with
      | zero => trivial
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp]
        have h1 : LieAlgebra.ad F L y (((LieAlgebra.ad F L x ∘ₗ LieAlgebra.ad F L y) ^ m) z) ∈
            LieModule.lowerCentralSeries F L L (m + 1) := by
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) ihm
        exact (LieModule.lowerCentralSeries F L L (m + 1)).lie_mem h1
    have hk_mem := hmem k
    rw [hk, LieSubmodule.mem_bot] at hk_mem
    exact hk_mem
  exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero

/-- **Exercise 5.2** (Humphreys p. 24): `L` is solvable if and only if `[LL]` lies in the radical
of the Killing form (`derivedSeries F L 1 ≤ LieIdeal.killingCompl F L ⊤`). -/
theorem exercise_5_2 {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] :
    LieAlgebra.IsSolvable L ↔ derivedSeries F L 1 ≤ LieIdeal.killingCompl F L ⊤ := by
  constructor
  · intro hsol x hx
    rw [LieIdeal.mem_killingCompl]
    intro y _
    -- Apply Exercise 4.7 to `ad L ≤ End L`!
    let adL : LieSubalgebra F (Module.End F L) := (LieAlgebra.ad F L).range
    have hsurj : Function.Surjective (LieAlgebra.ad F L).rangeRestrict := by
      rintro ⟨_, u, rfl⟩; exact ⟨u, rfl⟩
    have : LieAlgebra.IsSolvable adL :=
      (HumphreysCh1.proposition_3_1_a (F := F) (L := L)).2 (LieAlgebra.ad F L).rangeRestrict hsurj
    have hx_ad : (LieAlgebra.ad F L).rangeRestrict x ∈ derivedSeries F adL 1 := by
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
        ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      induction hx using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨u, -, v, -, rfl⟩
        rw [LieHom.map_lie, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      | zero => rw [map_zero]; exact (derivedSeries F adL 1).zero_mem
      | add _ _ _ _ h1 h2 => rw [map_add]; exact (derivedSeries F adL 1).add_mem h1 h2
      | smul c _ _ h1 => rw [map_smul]; exact (derivedSeries F adL 1).smul_mem c h1
    rw [LieModule.traceForm_comm, killingForm_apply_apply]
    exact exercise_4_7 adL ((LieAlgebra.ad F L).rangeRestrict x) hx_ad
      ((LieAlgebra.ad F L).rangeRestrict y)
  · intro hle
    refine corollary_4_3 (F := F) (L := L) fun x hx y => ?_
    have hmem := (LieIdeal.mem_killingCompl F L ⊤).mp (hle hx) y (LieSubmodule.mem_top y)
    rw [LieModule.traceForm_comm, killingForm_apply_apply] at hmem
    exact hmem

/-- **Exercise 5.3** (Humphreys p. 24): The 2-dimensional nonabelian solvable Lie algebra
`nonabelianDim2 F` (§1.4) has nontrivial Killing form (`κ(y, y) = 1 ≠ 0` over every field `F`). -/
theorem exercise_5_3 (F : Type*) [Field F] :
    killingForm F (nonabelianDim2 F) (nonabelianDim2Y F) (nonabelianDim2Y F) = 1 ∧
    killingForm F (nonabelianDim2 F) ≠ 0 := by
  let b : Module.Basis (Fin 2) F (nonabelianDim2 F) :=
    Module.Basis.ofEquivFun
      { toFun := fun u => ![u.2, -u.1]
        invFun := fun v => (-v 1, v 0)
        left_inv := fun ⟨a, b⟩ => by ext <;> simp
        right_inv := fun v => by ext i; fin_cases i <;> simp
        map_add' := fun _ _ => by ext i; fin_cases i <;> simp; ring
        map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
  have hb0 : b 0 = nonabelianDim2X F := by
    apply b.repr.injective; ext i; fin_cases i <;> simp [b, nonabelianDim2X]
  have hb1 : b 1 = nonabelianDim2Y F := by
    apply b.repr.injective; ext i; fin_cases i <;> simp [b, nonabelianDim2Y]
  have hkyy : killingForm F (nonabelianDim2 F) (nonabelianDim2Y F) (nonabelianDim2Y F) = 1 := by
    rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace F b, Matrix.trace]
    simp only [Fin.sum_univ_two, Matrix.diag_apply, LinearMap.toMatrix_apply,
      LinearMap.comp_apply, LieAlgebra.ad_apply, hb0, hb1]
    have hyx : ⁅nonabelianDim2Y F, nonabelianDim2X F⁆ = -nonabelianDim2X F := by
      rw [← lie_skew, lie_nonabelianDim2X_Y]
    rw [hyx, lie_neg, hyx, neg_neg, lie_self, lie_zero, ← hb0, b.repr_self, LinearEquiv.map_zero]
    simp
  refine ⟨hkyy, fun h0 => ?_⟩
  rw [h0, LinearMap.zero_apply, LinearMap.zero_apply] at hkyy
  exact zero_ne_one hkyy

/-- **Exercise 5.4** (Humphreys p. 24): For the 3-dimensional solvable Lie algebra `Ex1_2Lie F`
of Exercise 1.2 (`[x, y] = z`, `[x, z] = y`, `[y, z] = 0`), the radical of its Killing form is
`span {y, z} = {u | u 0 = 0}` (whenever `(2 : F) ≠ 0`, in particular `CharZero F`). -/
theorem exercise_5_4 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    ∀ u : Ex1_2Lie F, u ∈ LieIdeal.killingCompl F (Ex1_2Lie F) ⊤ ↔ u 0 = 0 := by
  let b : Module.Basis (Fin 3) F (Ex1_2Lie F) :=
    Module.Basis.ofEquivFun
      { toFun := fun u => (u : Fin 3 → F)
        invFun := fun u => (u : Ex1_2Lie F)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hb_at : ∀ i r : Fin 3, b i r = (Pi.single i (1 : F) : Fin 3 → F) r := fun i r => by
    have h1 : b.repr (b i) r = (Finsupp.single i (1 : F)) r := by rw [b.repr_self]
    change b.repr (b i) r = _
    rw [h1, Finsupp.single_apply, Pi.single_apply]; simp [eq_comm]
  have hb0 : b 0 = ex1_2X F := by ext r; rw [hb_at]; fin_cases r <;> simp
  have hb1 : b 1 = ex1_2Y F := by ext r; rw [hb_at]; fin_cases r <;> simp
  have hb2 : b 2 = ex1_2Z F := by ext r; rw [hb_at]; fin_cases r <;> simp
  have hrepr : ∀ u : Ex1_2Lie F, ∀ r : Fin 3, b.repr u r = u r := fun _ _ => rfl
  have hk_formula : ∀ u v : Ex1_2Lie F, killingForm F (Ex1_2Lie F) u v = 2 * u 0 * v 0 := by
    intro u v
    rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace F b, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
      LieAlgebra.ad_apply, hrepr, Fin.sum_univ_three, hb0, hb1, hb2]
    simp; ring
  intro u
  rw [LieIdeal.mem_killingCompl]
  constructor
  · intro hu
    have h0 := hu (ex1_2X F) (LieSubmodule.mem_top _)
    rw [hk_formula] at h0
    simp only [ex1_2X_apply, Matrix.cons_val_zero, mul_one] at h0
    exact (mul_eq_zero.mp h0).resolve_left h2
  · intro hu0 v _
    rw [hk_formula, hu0, mul_zero]

/-- **Exercise 5.5** (Humphreys p. 24): For `L = sl(2, F)` (`(2 : F) ≠ 0`), the basis dual to the
standard basis `(x, h, y)` relative to the Killing form `κ` is `((1/4) y, (1/8) h, (1/4) x)`. -/
def sl2KillingDualVec (F : Type*) [Field F] : Fin 3 → LieAlgebra.SpecialLinear.sl (Fin 2) F
  | 0 => (4 : F)⁻¹ • sl2Y F
  | 1 => (8 : F)⁻¹ • sl2H F
  | 2 => (4 : F)⁻¹ • sl2X F

theorem exercise_5_5 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    ∀ i j : Fin 3,
      killingForm F (LieAlgebra.SpecialLinear.sl (Fin 2) F)
        (sl2OrderedBasis F i) (sl2KillingDualVec F j) = if i = j then 1 else 0 := by
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  intro i j
  have hmat := (killingForm_sl2_matrix (F := F)).1
  have hentry : ∀ a b : Fin 3,
      killingForm F (LieAlgebra.SpecialLinear.sl (Fin 2) F)
        (sl2OrderedBasis F a) (sl2OrderedBasis F b) =
      (!![(0 : F), 0, 4; 0, 8, 0; 4, 0, 0]) a b := fun a b => by
    rw [← LinearMap.BilinForm.toMatrix_apply, hmat]
  fin_cases i <;> fin_cases j <;>
    simp only [sl2KillingDualVec, map_smul, smul_eq_mul, ← sl2OrderedBasis_zero,
      ← sl2OrderedBasis_one, ← sl2OrderedBasis_two, hentry] <;>
    simp [h4, h8]

/-- **Exercise 5.6 (Part 1)** (Humphreys p. 24): In prime characteristic `p > 0`, if the Killing
form of `L` is nondegenerate, then `L` is semisimple (`HasTrivialRadical F L`). -/
theorem exercise_5_6_nondegenerate_imp_semisimple {F L : Type*} [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (hnd : (killingForm F L).Nondegenerate) :
    LieAlgebra.HasTrivialRadical F L := by
  have : LieAlgebra.IsKilling F L := TauCeti.isKilling_of_killingForm_nondegenerate F L hnd
  exact inferInstance

/-- Helper: For `p ≥ 3` prime and `CharP F p`, `psl(p, F) = sl(p, F) ⧸ center F (sl(p, F))` is
simple (hence semisimple) yet has identically zero Killing form. -/
theorem exercise_5_6_psl_odd_prime {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp3 : 3 ≤ p) :
    let P := LieAlgebra.SpecialLinear.sl (Fin p) F ⧸
      LieAlgebra.center F (LieAlgebra.SpecialLinear.sl (Fin p) F)
    LieAlgebra.IsSimple F P ∧ LieAlgebra.HasTrivialRadical F P ∧ killingForm F P = 0 := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : F) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h2
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  let S := LieAlgebra.SpecialLinear.sl (Fin p) F
  let Z := LieAlgebra.center F S
  let P := S ⧸ Z
  let q : S →ₗ⁅F⁆ P := Z.mkQ
  have hq_surj : Function.Surjective q := Submodule.Quotient.mk_surjective Z.toSubmodule
  have hq_zero : ∀ x : S, q x = 0 ↔ x ∈ Z := fun _ => Z.mkQ_eq_zero
  -- `Z` consists of scalar matrices `a • 1` (by Ex. 2.3!)
  have hZ_eq : ∀ A : S, A ∈ Z ↔ ∃ c : F, A.1 = c • (1 : Matrix (Fin p) (Fin p) F) := by
    intro A
    have h := HumphreysCh1.exercise_2_3_sl (F := F) p
    have hdvd : ringChar F ∣ p := by rw [ringChar.eq F p]
    have hif := h.2.1 hdvd A
    simpa [Z, S, scalarMatrices, Submodule.mem_span_singleton] using hif
  -- Helper: matrix unit `E i j` (`i ≠ j`) in `sl(p, F)`
  let E : ∀ (i j : Fin p), i ≠ j → S := fun i j hij =>
    LieAlgebra.SpecialLinear.single i j hij (1 : F)
  have hE_val : ∀ (i j : Fin p) (hij : i ≠ j),
      (E i j hij : Matrix (Fin p) (Fin p) F) = Matrix.single i j (1 : F) := fun _ _ _ => rfl
  have hE_bracket : ∀ (i j k l : Fin p) (hij : i ≠ j) (hkl : k ≠ l),
      ((⁅E i j hij, E k l hkl⁆ : S) : Matrix (Fin p) (Fin p) F) =
      (if j = k then Matrix.single i l (1 : F) else 0) -
        (if l = i then Matrix.single k j (1 : F) else 0) := fun i j k l hij hkl =>
    HumphreysCh1.matrix_unit_bracket (F := F) i j k l
  -- Any ideal `I ◁ S` strictly containing `Z` must equal `⊤`!
  have hmax : ∀ I : LieIdeal F S, Z < I → I = ⊤ := by
    intro I hZI
    obtain ⟨A, hAI, hAZ⟩ := IsConcreteLE.exists_of_lt hZI
    -- Step 1: obtain some off-diagonal matrix unit `E a b ∈ I` (`a ≠ b`)
    have hex_unit : ∃ (a b : Fin p) (hab : a ≠ b), E a b hab ∈ I := by
      by_cases hoff : ∃ i j : Fin p, i ≠ j ∧ A.1 i j ≠ 0
      · obtain ⟨i, j, hij, hAij⟩ := hoff
        -- Compute `[[A, E j i], E j i] = -2 * A i j • E j i`!
        have hsingle_mul : ∀ (a b c d : Fin p),
            Matrix.single a b (1 : F) * Matrix.single c d (1 : F) =
              if b = c then Matrix.single a d (1 : F) else 0 := fun a b c d => by
          ext r s
          simp only [Matrix.mul_apply, Matrix.single_apply]
          by_cases hbc : b = c
          · subst c
            rw [ite_eq_left rfl, Finset.sum_eq_single b]
            · by_cases hra : a = r <;> by_cases hsd : d = s <;> simp [hra, hsd]
            · intro k _ hkb; simp [Ne.symm hkb]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · rw [ite_eq_right hbc]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hkb : b = k
            · subst k; simp [Ne.symm hbc]
            · simp [hkb]
        have heAe : Matrix.single j i (1 : F) * A.1 * Matrix.single j i (1 : F) =
            A.1 i j • Matrix.single j i (1 : F) := by
          ext r s
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single i]
            · by_cases hr : j = r <;> by_cases hs : i = s <;> simp [hr, hs]
            · intro k _ hki; simp [Ne.symm hki]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro k _ hkj; simp [Ne.symm hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hbr : ⁅⁅A, E j i hij.symm⁆, E j i hij.symm⁆ = (-2 * A.1 i j) • E j i hij.symm := by
          apply Subtype.ext
          change ((A.1 * Matrix.single j i (1 : F) - Matrix.single j i (1 : F) * A.1) *
              Matrix.single j i (1 : F) -
            Matrix.single j i (1 : F) *
              (A.1 * Matrix.single j i (1 : F) - Matrix.single j i (1 : F) * A.1)) =
            (-2 * A.1 i j) • Matrix.single j i (1 : F)
          have hee : Matrix.single j i (1 : F) * Matrix.single j i (1 : F) = 0 := by
            rw [hsingle_mul, ite_eq_right hij]
          calc ((A.1 * Matrix.single j i 1 - Matrix.single j i 1 * A.1) * Matrix.single j i 1 -
                Matrix.single j i 1 * (A.1 * Matrix.single j i 1 - Matrix.single j i 1 * A.1))
              = A.1 * (Matrix.single j i 1 * Matrix.single j i 1) -
                (Matrix.single j i 1 * A.1 * Matrix.single j i 1) -
                (Matrix.single j i 1 * A.1 * Matrix.single j i 1) +
                (Matrix.single j i 1 * Matrix.single j i 1) * A.1 := by noncomm_ring
            _ = -((2 : F) • (A.1 i j • Matrix.single j i 1)) := by
                rw [hee, Matrix.mul_zero, Matrix.zero_mul, heAe]; module
            _ = (-2 * A.1 i j) • Matrix.single j i 1 := by
                rw [smul_smul, ← neg_smul, neg_mul]
        have hmem : (-2 * A.1 i j) • E j i hij.symm ∈ I := by
          rw [← hbr]
          exact ideal_lie_right I (ideal_lie_right I hAI)
        have hne : (-2 * A.1 i j : F) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2ne) hAij
        refine ⟨j, i, hij.symm, ?_⟩
        have hsm := I.smul_mem (-2 * A.1 i j)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
      · -- `A` is diagonal, not scalar: pick `i ≠ j` with `A i i ≠ A j j`
        push Not at hoff
        have hex_diff : ∃ i j : Fin p, i ≠ j ∧ A.1 i i ≠ A.1 j j := by
          by_contra hall
          push Not at hall
          apply hAZ
          rw [hZ_eq]
          refine ⟨A.1 ⟨0, hp.pos⟩ ⟨0, hp.pos⟩, ?_⟩
          ext r s
          by_cases hrs : r = s
          · subst hrs
            simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
            by_cases hr0 : r = ⟨0, hp.pos⟩
            · rw [hr0]
            · exact hall r ⟨0, hp.pos⟩ hr0
          · simp [hrs, hoff r s hrs]
        obtain ⟨i, j, hij, hdiff⟩ := hex_diff
        have hbr : ⁅A, E i j hij⁆ = (A.1 i i - A.1 j j) • E i j hij := by
          apply Subtype.ext; ext r s
          change ((A.1 * Matrix.single i j (1 : F) - Matrix.single i j (1 : F) * A.1) :
              Matrix (Fin p) (Fin p) F) r s =
            (A.1 i i - A.1 j j) * Matrix.single i j (1 : F) r s
          simp only [Matrix.sub_apply, Matrix.mul_apply]
          have h1 : ∑ k : Fin p, A.1 r k * Matrix.single i j (1 : F) k s =
              A.1 r r * Matrix.single i j (1 : F) r s := by
            rw [Finset.sum_eq_single r]
            · intro k _ hkr; rw [hoff r k (Ne.symm hkr), zero_mul]
            · intro hr; exact absurd (Finset.mem_univ r) hr
          have h2 : ∑ k : Fin p, Matrix.single i j (1 : F) r k * A.1 k s =
              Matrix.single i j (1 : F) r s * A.1 s s := by
            rw [Finset.sum_eq_single s]
            · intro k _ hks; rw [hoff k s hks, mul_zero]
            · intro hs; exact absurd (Finset.mem_univ s) hs
          rw [h1, h2]
          by_cases hr : r = i <;> by_cases hs : s = j
          · subst r; subst s; simp
          · simp [hr, Ne.symm hs]
          · simp [hs, Ne.symm hr]
          · simp [Ne.symm hr, Ne.symm hs]
        have hmem : (A.1 i i - A.1 j j) • E i j hij ∈ I := by
          rw [← hbr]; exact ideal_lie_right I hAI
        have hne : A.1 i i - A.1 j j ≠ 0 := sub_ne_zero.mpr hdiff
        exact ⟨i, j, hij, by simpa [inv_smul_smul₀ hne] using I.smul_mem (A.1 i i - A.1 j j)⁻¹ hmem⟩
    obtain ⟨a, b, hab, hEab⟩ := hex_unit
    -- Step 2: From one off-diagonal `E a b ∈ I`, generate all off-diagonal `E r s ∈ I` and all `E_rr - E_ss ∈ I`
    have hE_all : ∀ (r s : Fin p) (hrs : r ≠ s), E r s hrs ∈ I := by
      -- First get `E a s ∈ I` for all `s ≠ a` (if `s ≠ b`, `[E a b, E b s] = E a s`)
      have hEa : ∀ (s : Fin p) (has : a ≠ s), E a s has ∈ I := by
        intro s has
        by_cases hsb : s = b
        · subst hsb; exact hEab
        · have hbr : ⁅E a b hab, E b s (Ne.symm hsb)⁆ = E a s has := by
            apply Subtype.ext
            rw [hE_bracket]; simp [Ne.symm has, E]
          rw [← hbr]; exact ideal_lie_right I hEab
      -- Next get `E r b ∈ I` for all `r ≠ b` (if `r ≠ a`, `[E r a, E a b] = E r b`)
      have hEb : ∀ (r : Fin p) (hrb : r ≠ b), E r b hrb ∈ I := by
        intro r hrb
        by_cases hra : r = a
        · subst hra; exact hEab
        · have hbr : ⁅E r a hra, E a b hab⁆ = E r b hrb := by
            apply Subtype.ext
            rw [hE_bracket]; simp [Ne.symm hrb, E]
          rw [← hbr]; exact I.lie_mem hEab
      -- Now for any `r ≠ s`: if `r = a`, use `hEa`; else pick `k ∉ {r, s}` or bridge via `a` or `b`
      intro r s hrs
      by_cases hra : r = a
      · subst hra; exact hEa s hrs
      · by_cases hsb : s = b
        · subst hsb; exact hEb r hrs
        · by_cases hsa : s = a
          · -- First get `E b a` via `[[E a b, E b a], E b a] = -2 E b a`!
            have hEba : E b a hab.symm ∈ I := by
              have hbr : ⁅⁅E a b hab, E b a hab.symm⁆, E b a hab.symm⁆ = (-2 : F) • E b a hab.symm := by
                apply Subtype.ext
                have h1 := hE_bracket a b b a hab hab.symm
                simp only [↓reduceIte] at h1
                change ⁅((⁅E a b hab, E b a hab.symm⁆ : S) : Matrix (Fin p) (Fin p) F),
                  (E b a hab.symm : Matrix (Fin p) (Fin p) F)⁆ =
                  (-2 : F) • Matrix.single b a (1 : F)
                rw [h1, hE_val, sub_lie, HumphreysCh1.matrix_unit_bracket,
                  HumphreysCh1.matrix_unit_bracket]
                have hba : b ≠ a := hab.symm
                simp only [hab, ↓reduceIte, zero_sub, sub_zero]
                ext x y; simp; ring
              have hmem : (-2 : F) • E b a hab.symm ∈ I := by
                rw [← hbr]
                exact ideal_lie_right I (ideal_lie_right I hEab)
              have hne : (-2 : F) ≠ 0 := neg_ne_zero.mpr h2ne
              have hsm := I.smul_mem (-2 : F)⁻¹ hmem
              rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
            subst s
            by_cases hrb : r = b
            · subst hrb; exact hEba
            · have hbr : ⁅E r b hrb, E b a hab.symm⁆ = E r a hra := by
                apply Subtype.ext
                rw [hE_bracket]; simp [Ne.symm hra, E]
              rw [← hbr]; exact I.lie_mem hEba
          · -- `r ≠ a` and `s ≠ a`: `[E r a, E a s] = E r s`, using `E a s ∈ I`!
            have hbr : ⁅E r a hra, E a s (Ne.symm hsa)⁆ = E r s hrs := by
              apply Subtype.ext
              rw [hE_bracket]; simp [Ne.symm hrs, E]
            rw [← hbr]; exact I.lie_mem (hEa s (Ne.symm hsa))
    -- Now every `sl(p, F)` standard basis vector lies in `I` (off-diagonals `E r s`, and
    -- diagonals `e_kk - e_{k+1, k+1} = [E k (k+1), E (k+1) k]`)!
    rw [eq_top_iff]; intro X _
    -- Decompose `X = (∑_{i ≠ j} X_{ij} E_{ij}) + ∑_{i ≠ 0} X_{ii} (E_{ii} - E_{00})`, where
    -- `E_{ii} - E_{00} = [E i 0, E 0 i]`!
    let offDiag : S := ∑ i : Fin p, ∑ j : Fin p,
      if hij : i ≠ j then X.1 i j • E i j hij else 0
    let diagPart : S := ∑ i : Fin p,
      if hi : i ≠ ⟨0, hp.pos⟩ then X.1 i i • ⁅E i ⟨0, hp.pos⟩ hi, E ⟨0, hp.pos⟩ i hi.symm⁆ else 0
    have hoff_mem : offDiag ∈ I := by
      refine sum_mem fun i _ => sum_mem fun j _ => ?_
      split_ifs with hij
      · exact I.smul_mem _ (hE_all i j hij)
      · exact I.zero_mem
    have hdiag_mem : diagPart ∈ I := by
      refine sum_mem fun i _ => ?_
      split_ifs with hi
      · exact I.smul_mem _ (ideal_lie_right I (hE_all i ⟨0, hp.pos⟩ hi))
      · exact I.zero_mem
    have hsum_eq : X = offDiag + diagPart := by
      apply Subtype.ext; ext r s
      change X.1 r s = (offDiag : Matrix (Fin p) (Fin p) F) r s +
        (diagPart : Matrix (Fin p) (Fin p) F) r s
      have hoff_rs : (offDiag : Matrix (Fin p) (Fin p) F) r s = if r ≠ s then X.1 r s else 0 := by
        have h1 : (offDiag : Matrix (Fin p) (Fin p) F) =
            ∑ i : Fin p, ∑ j : Fin p,
              ((if hij : i ≠ j then X.1 i j • E i j hij else 0 : S) : Matrix (Fin p) (Fin p) F) := by
          change (LieSubalgebra.incl S).toLinearMap offDiag = _
          simp only [offDiag, map_sum]
          rfl
        rw [h1, Matrix.sum_apply, Finset.sum_eq_single r]
        · rw [Matrix.sum_apply, Finset.sum_eq_single s]
          · by_cases hrs : r ≠ s
            · rw [dite_eq_left hrs, ite_eq_left hrs]
              change X.1 r s * Matrix.single r s (1 : F) r s = X.1 r s
              simp
            · rw [dite_eq_right hrs, ite_eq_right hrs]; rfl
          · intro j _ hjs
            by_cases hrj : r ≠ j
            · rw [dite_eq_left hrj]
              change X.1 r j * Matrix.single r j (1 : F) r s = 0
              simp [hjs]
            · rw [dite_eq_right hrj]; rfl
          · intro hs; exact absurd (Finset.mem_univ s) hs
        · intro i _ hir
          rw [Matrix.sum_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hij : i ≠ j
          · rw [dite_eq_left hij]
            change X.1 i j * Matrix.single i j (1 : F) r s = 0
            simp [hir]
          · rw [dite_eq_right hij]; rfl
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hdiag_rs : (diagPart : Matrix (Fin p) (Fin p) F) r s =
          if r = s then X.1 r r else 0 := by
        have h1 : (diagPart : Matrix (Fin p) (Fin p) F) =
            ∑ i : Fin p, ((if hi : i ≠ ⟨0, hp.pos⟩ then
                X.1 i i • ⁅E i ⟨0, hp.pos⟩ hi, E ⟨0, hp.pos⟩ i hi.symm⁆ else 0 : S) :
              Matrix (Fin p) (Fin p) F) := by
          change (LieSubalgebra.incl S).toLinearMap diagPart = _
          simp only [diagPart, map_sum]
          rfl
        rw [h1, Matrix.sum_apply]
        have hterm : ∀ (i : Fin p) (hi : i ≠ ⟨0, hp.pos⟩),
            ((X.1 i i • ⁅E i ⟨0, hp.pos⟩ hi, E ⟨0, hp.pos⟩ i hi.symm⁆ : S) :
              Matrix (Fin p) (Fin p) F) r s =
            X.1 i i * ((if i = r ∧ i = s then (1 : F) else 0) -
              (if (⟨0, hp.pos⟩ : Fin p) = r ∧ (⟨0, hp.pos⟩ : Fin p) = s then 1 else 0)) := fun i hi => by
          have hbr := hE_bracket i ⟨0, hp.pos⟩ ⟨0, hp.pos⟩ i hi hi.symm
          simp only [↓reduceIte] at hbr
          change X.1 i i * ((⁅E i ⟨0, hp.pos⟩ hi, E ⟨0, hp.pos⟩ i hi.symm⁆ : S) :
            Matrix (Fin p) (Fin p) F) r s = _
          rw [hbr, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
        by_cases hrs : r = s
        · subst s
          by_cases hr0 : r = ⟨0, hp.pos⟩
          · subst r
            simp only [↓reduceIte]
            have htr0 : ∑ i : Fin p, X.1 i i = 0 := X.2
            have hsplit : X.1 ⟨0, hp.pos⟩ ⟨0, hp.pos⟩ +
                ∑ i ∈ Finset.univ.erase ⟨0, hp.pos⟩, X.1 i i = 0 := by
              rw [Finset.add_sum_erase Finset.univ (fun i => X.1 i i) (Finset.mem_univ _)]; exact htr0
            have hsum_neg : ∑ i : Fin p,
                ((if hi : i ≠ ⟨0, hp.pos⟩ then X.1 i i • ⁅E i ⟨0, hp.pos⟩ hi, E ⟨0, hp.pos⟩ i hi.symm⁆ else 0 : S) :
                  Matrix (Fin p) (Fin p) F) ⟨0, hp.pos⟩ ⟨0, hp.pos⟩ =
                -(∑ i ∈ Finset.univ.erase ⟨0, hp.pos⟩, X.1 i i) := by
              rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.pos⟩ : Fin p))]
              rw [dite_eq_right (not_not.mpr rfl)]
              change (0 : Matrix (Fin p) (Fin p) F) ⟨0, hp.pos⟩ ⟨0, hp.pos⟩ + _ = _
              rw [Matrix.zero_apply, zero_add]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hne : i ≠ ⟨0, hp.pos⟩ := (Finset.mem_erase.mp hi).1
              have hne0 : i ≠ (0 : Fin p) := hne
              rw [dite_eq_left hne, hterm i hne]
              simp [hne0]
            rw [hsum_neg]
            exact (eq_neg_of_add_eq_zero_left hsplit).symm
          · simp only [↓reduceIte]
            have hr0' : (0 : Fin p) ≠ r := Ne.symm hr0
            rw [Finset.sum_eq_single r]
            · rw [dite_eq_left hr0, hterm r hr0]
              simp [hr0']
            · intro i _ hir
              by_cases hi : i ≠ ⟨0, hp.pos⟩
              · rw [dite_eq_left hi, hterm i hi]
                simp [hir, hr0']
              · rw [dite_eq_right hi]; rfl
            · intro hr; exact absurd (Finset.mem_univ r) hr
        · simp only [hrs, ↓reduceIte]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i ≠ ⟨0, hp.pos⟩
          · rw [dite_eq_left hi, hterm i hi]
            have h1 : ¬ (i = r ∧ i = s) := fun ⟨h1, h2⟩ => hrs (h1.symm.trans h2)
            have h2 : ¬ ((0 : Fin p) = r ∧ (0 : Fin p) = s) :=
              fun ⟨h1, h2⟩ => hrs (h1.symm.trans h2)
            simp [h1, h2]
          · rw [dite_eq_right hi]; rfl
      rw [hoff_rs, hdiag_rs]
      by_cases hrs : r = s
      · subst hrs; simp
      · simp [hrs]
    rw [hsum_eq]
    exact I.add_mem hoff_mem hdiag_mem
  -- Now prove `P = S ⧸ Z` is simple!
  have hP_notab : ¬ IsLieAbelian P := by
    intro hab
    have h01_ne : (⟨0, hp.pos⟩ : Fin p) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; norm_num at this
    let e01 := E ⟨0, hp.pos⟩ ⟨1, by omega⟩ h01_ne
    let e10 := E ⟨1, by omega⟩ ⟨0, hp.pos⟩ h01_ne.symm
    have h0 : ⁅q e01, q e10⁆ = 0 := hab.trivial _ _
    rw [← LieHom.map_lie] at h0
    have hmem : ⁅e01, e10⁆ ∈ Z := (hq_zero _).mp h0
    obtain ⟨c, hc⟩ := (hZ_eq _).mp hmem
    have hbr := hE_bracket ⟨0, hp.pos⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, hp.pos⟩ h01_ne h01_ne.symm
    have h00 := congrFun (congrFun hc ⟨0, hp.pos⟩) ⟨0, hp.pos⟩
    have h11 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
    have h22 := congrFun (congrFun hc ⟨2, by omega⟩) ⟨2, by omega⟩
    rw [hbr] at h00 h11 h22
    simp at h00 h11 h22
    rw [← h22] at h00
    exact one_ne_zero h00
  have hP_simple : LieAlgebra.IsSimple F P := by
    refine ⟨fun J => ?_, hP_notab⟩
    by_cases hJ : J = ⊥
    · exact Or.inl hJ
    · right
      let I : LieIdeal F S := J.comap q
      have hZ_le : Z ≤ I := by
        intro x hx; show q x ∈ J
        rw [(hq_zero x).mpr hx]; exact J.zero_mem
      have hZ_lt : Z < I := lt_of_le_of_ne hZ_le fun heq => by
        apply hJ
        rw [eq_bot_iff]; intro y hy
        obtain ⟨x, rfl⟩ := hq_surj y
        have hxI : x ∈ I := hy
        rw [← heq] at hxI
        rw [LieSubmodule.mem_bot]
        exact (hq_zero x).mpr hxI
      have hI_top : I = ⊤ := hmax I hZ_lt
      rw [eq_top_iff]; intro y _
      obtain ⟨x, rfl⟩ := hq_surj y
      have hxI : x ∈ I := hI_top ▸ trivial
      exact hxI
  -- Finally prove `killingForm F P = 0`!
  have hP_kill0 : killingForm F P = 0 := by
    ext u v
    obtain ⟨x, rfl⟩ := hq_surj u
    obtain ⟨y, rfl⟩ := hq_surj v
    rw [LinearMap.zero_apply, LinearMap.zero_apply, killingForm_apply_apply]
    let f : Module.End F S := LieAlgebra.ad F S x ∘ₗ LieAlgebra.ad F S y
    have hfZ : ∀ z ∈ Z.toSubmodule, f z = 0 := by
      intro z hz
      simp only [f, LinearMap.comp_apply, LieAlgebra.ad_apply]
      have hyz : ⁅y, z⁆ = 0 := hz y
      rw [hyz, lie_zero]
    have htr_eq : LinearMap.trace F P (LieAlgebra.ad F P (q x) ∘ₗ LieAlgebra.ad F P (q y)) =
        LinearMap.trace F S f := by
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl Z.toSubmodule
      let bZ := Module.finBasis F Z.toSubmodule
      let bC := Module.finBasis F C
      let eZC : (Z.toSubmodule × C) ≃ₗ[F] S := Submodule.prodEquivOfIsCompl Z.toSubmodule C hC
      let bS := (bZ.prod bC).map eZC
      let eCP : C ≃ₗ[F] P :=
        LinearEquiv.ofBijective (q.toLinearMap.comp C.subtype) ⟨by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro ⟨c, hcC⟩ hc0
          have hcZ : c ∈ Z.toSubmodule := (hq_zero c).mp hc0
          rw [Submodule.mem_bot]
          exact Subtype.ext (Submodule.disjoint_def.mp hC.disjoint c hcZ hcC),
          fun w => by
            obtain ⟨s, rfl⟩ := hq_surj w
            have hs : s ∈ Z.toSubmodule ⊔ C := by rw [hC.sup_eq_top]; trivial
            rw [Submodule.mem_sup] at hs
            rcases hs with ⟨a, haZ, c, hcC, rfl⟩
            refine ⟨⟨c, hcC⟩, ?_⟩
            change q c = q (a + c)
            rw [map_add, (hq_zero a).mpr haZ, zero_add]⟩
      let bP := bC.map eCP
      rw [LinearMap.trace_eq_matrix_trace F bP, LinearMap.trace_eq_matrix_trace F bS,
        Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
      simp only [Matrix.diag_apply]
      have hZ0 : ∑ i, (LinearMap.toMatrix bS bS f) (Sum.inl i) (Sum.inl i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [LinearMap.toMatrix_apply]
        have hbZi : bS (Sum.inl i) = (bZ i : S) := by simp [bS, eZC]
        rw [hbZi, hfZ _ (bZ i).2, map_zero, Finsupp.zero_apply]
      rw [hZ0, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      have hbCi : bS (Sum.inr i) = (bC i : S) := by simp [bS, eZC]
      have hbPi : bP i = q (bC i : S) := rfl
      rw [hbCi, hbPi]
      have hcomm_q : (LieAlgebra.ad F P (q x) ∘ₗ LieAlgebra.ad F P (q y)) (q (bC i : S)) =
          q (f (bC i : S)) := by
        simp [f, LieHom.map_lie]
      rw [hcomm_q]
      have hf_mem : f (bC i : S) ∈ Z.toSubmodule ⊔ C := by rw [hC.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hf_mem
      rcases hf_mem with ⟨a, haZ, c, hcC, hfac⟩
      rw [← hfac]
      have hq_ac : q (a + c) = eCP ⟨c, hcC⟩ := by
        change q (a + c) = q c
        rw [map_add, (hq_zero a).mpr haZ, zero_add]
      rw [hq_ac]
      have hrepr_P : bP.repr (eCP ⟨c, hcC⟩) i = bC.repr ⟨c, hcC⟩ i := by
        simp [bP]
      rw [hrepr_P]
      have hrepr_S : bS.repr (a + c) (Sum.inr i) = bC.repr ⟨c, hcC⟩ i := by
        have hpair : eZC.symm (a + c) = (⟨a, haZ⟩, ⟨c, hcC⟩) :=
          eZC.symm_apply_eq.mpr rfl
        simp [bS, hpair]
      exact hrepr_S.symm
    rw [htr_eq]
    have hkillS : LinearMap.trace F S f = killingForm F S x y := rfl
    rw [hkillS, killingForm_sl_apply, CharP.cast_eq_zero F p, mul_zero, zero_mul]
  exact ⟨hP_simple, inferInstance, hP_kill0⟩

/-- **Exercise 5.6 (Part 2 — Humphreys's char-3 `psl(3, F)` example)** (Humphreys p. 24):
When `char F = 3`, `sl(3, F) ⧸ Z(sl(3, F))` is simple (hence semisimple) yet has degenerate
(identically zero) Killing form. -/
theorem exercise_5_6_charThree_psl3 {F : Type*} [Field F] [CharP F 3] :
    let P := LieAlgebra.SpecialLinear.sl (Fin 3) F ⧸
      LieAlgebra.center F (LieAlgebra.SpecialLinear.sl (Fin 3) F)
    LieAlgebra.IsSimple F P ∧ LieAlgebra.HasTrivialRadical F P ∧
      ¬ (killingForm F P).Nondegenerate := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hsim, hss, hk0⟩ := exercise_5_6_psl_odd_prime (F := F) 3 le_rfl
  refine ⟨hsim, hss, fun hnd => ?_⟩
  have hnt : Nontrivial (LieAlgebra.SpecialLinear.sl (Fin 3) F ⧸
      LieAlgebra.center F (LieAlgebra.SpecialLinear.sl (Fin 3) F)) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hsim.non_abelian ⟨fun x y => Subsingleton.elim _ _⟩
  obtain ⟨x, hx0⟩ := exists_ne (0 : LieAlgebra.SpecialLinear.sl (Fin 3) F ⧸
    LieAlgebra.center F (LieAlgebra.SpecialLinear.sl (Fin 3) F))
  exact hx0 (hnd.1 x fun y => by rw [hk0]; rfl)

/-- **Exercise 5.6 (Part 2 — Universal counterexample for every prime characteristic `p > 0`)**:
For every prime `p` and every field `F` of characteristic `p`, there exists a finite-dimensional
simple (hence semisimple) Lie algebra over `F` whose Killing form is degenerate (identically zero). -/
theorem exercise_5_6_all_primes {F : Type u} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra F L) (_ : FiniteDimensional F L),
      LieAlgebra.IsSimple F L ∧ LieAlgebra.HasTrivialRadical F L ∧
      ¬ (killingForm F L).Nondegenerate := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have h3 : ringChar F ≠ 3 := by rw [ringChar.eq F 2]; decide
    have hsim : LieAlgebra.IsSimple F (LieAlgebra.SpecialLinear.sl (Fin 3) F) :=
      (HumphreysCh1.exercise_2_6 (F := F)).mpr h3
    have hk0 : killingForm F (LieAlgebra.SpecialLinear.sl (Fin 3) F) = 0 := by
      ext x y
      rw [killingForm_sl_apply, h2, zero_mul, zero_mul, LinearMap.zero_apply, LinearMap.zero_apply]
    refine ⟨LieAlgebra.SpecialLinear.sl (Fin 3) F, inferInstance, inferInstance, inferInstance,
      hsim, inferInstance, fun hnd => ?_⟩
    have hnt : Nontrivial (LieAlgebra.SpecialLinear.sl (Fin 3) F) := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      exact hsim.non_abelian ⟨fun x y => Subsingleton.elim _ _⟩
    obtain ⟨x, hx0⟩ := exists_ne (0 : LieAlgebra.SpecialLinear.sl (Fin 3) F)
    exact hx0 (hnd.1 x fun y => by rw [hk0]; rfl)
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨hsim, hss, hk0⟩ := exercise_5_6_psl_odd_prime (F := F) p hp3
    refine ⟨LieAlgebra.SpecialLinear.sl (Fin p) F ⧸
        LieAlgebra.center F (LieAlgebra.SpecialLinear.sl (Fin p) F),
      inferInstance, inferInstance, inferInstance, hsim, hss, fun hnd => ?_⟩
    have hnt : Nontrivial (LieAlgebra.SpecialLinear.sl (Fin p) F ⧸
        LieAlgebra.center F (LieAlgebra.SpecialLinear.sl (Fin p) F)) := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      exact hsim.non_abelian ⟨fun x y => Subsingleton.elim _ _⟩
    obtain ⟨x, hx0⟩ := exists_ne (0 : LieAlgebra.SpecialLinear.sl (Fin p) F ⧸
      LieAlgebra.center F (LieAlgebra.SpecialLinear.sl (Fin p) F))
    exact hx0 (hnd.1 x fun y => by rw [hk0]; rfl)

/-- **Exercise 5.7** (Humphreys p. 24): Relative to the standard basis `slStdBasis 2 F` of
`sl(3, F)`, the determinant of the Killing form `κ` is `-5038848 = -(2^8 · 3^9)`, and the primes
dividing `5038848` are precisely `2` and `3`. -/
theorem exercise_5_7 (F : Type*) [Field F] :
    (LinearMap.BilinForm.toMatrix (slStdBasis 2 F)
      (killingForm F (LieAlgebra.SpecialLinear.sl (Fin 3) F))).det = -5038848 ∧
    (5038848 : ℕ) = 2 ^ 8 * 3 ^ 9 ∧
    (∀ p : ℕ, p.Prime → (p ∣ 5038848 ↔ p = 2 ∨ p = 3)) := by
  -- Reindex `SlStdIdx 2` (`{p : Fin 3 × Fin 3 // p.1 ≠ p.2} ⊕ Fin 2`) to `Fin 8`!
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
  have hdet_eq : (LinearMap.BilinForm.toMatrix (slStdBasis 2 F)
      (killingForm F (LieAlgebra.SpecialLinear.sl (Fin 3) F))).det =
      ((LinearMap.BilinForm.toMatrix (slStdBasis 2 F)
        (killingForm F (LieAlgebra.SpecialLinear.sl (Fin 3) F))).submatrix e e).det := by
    exact (Matrix.det_reindex_self e.symm _).symm
  -- Compute the `3 × 3` basis matrices over `ℤ` via `Matrix.single` so BOTH `hv_eq` and `hgramInt` are instant!
  let vInt : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ
    | 0 => Matrix.single 0 0 1 - Matrix.single 1 1 1
    | 1 => Matrix.single 1 1 1 - Matrix.single 2 2 1
    | 2 => Matrix.single 0 1 1
    | 3 => Matrix.single 1 0 1
    | 4 => Matrix.single 0 2 1
    | 5 => Matrix.single 2 0 1
    | 6 => Matrix.single 1 2 1
    | 7 => Matrix.single 2 1 1
  let gramInt : Fin 8 → Fin 8 → ℤ := fun i j =>
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 12
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -6
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
            (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) then 6
    else 0
  have hgramInt : ∀ i j : Fin 8, 6 * (vInt i * vInt j).trace = gramInt i j := by decide
  have hmap_single : ∀ a b : Fin 3,
      (Matrix.single a b (1 : ℤ)).map (fun x : ℤ => (x : F)) = Matrix.single a b (1 : F) := fun a b => by
    ext r s; by_cases h : a = r ∧ b = s <;> simp [h]
  have hv_eq : ∀ i : Fin 8, (slStdBasis 2 F (e i) : Matrix (Fin 3) (Fin 3) F) =
      (vInt i).map (Int.castRingHom F) := by
    intro i; rw [slStdBasis_apply]
    fin_cases i <;>
      simp [e, vInt, slStdVec, LieAlgebra.SpecialLinear.val_single,
        LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.map_sub, hmap_single]
  let M : Matrix (Fin 8) (Fin 8) F :=
    (LinearMap.BilinForm.toMatrix (slStdBasis 2 F)
      (killingForm F (LieAlgebra.SpecialLinear.sl (Fin 3) F))).submatrix e e
  have hM : M = Matrix.of (fun i j : Fin 8 => (gramInt i j : F)) := by
    ext i j
    simp only [M, Matrix.submatrix_apply, LinearMap.BilinForm.toMatrix_apply,
      killingForm_sl_apply, hv_eq, Matrix.of_apply]
    have hcast : (((vInt i).map (Int.castRingHom F) * (vInt j).map (Int.castRingHom F)).trace : F) =
        ((vInt i * vInt j).trace : F) := by
      rw [← Matrix.map_mul]
      simp [Matrix.trace, Matrix.diag]
    rw [hcast, ← hgramInt i j]
    push_cast
    ring
  -- Evaluate `M.det = -5038848` via `Matrix.det_fromBlocks_zero₁₂` (splitting `2 + 6`, then `2 + 2 + 2`)!
  let f2 : Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2 ≃ Fin 8 :=
    { toFun := fun
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr (Sum.inl i) => ⟨2 + i.1, by omega⟩
        | Sum.inr (Sum.inr (Sum.inl i)) => ⟨4 + i.1, by omega⟩
        | Sum.inr (Sum.inr (Sum.inr i)) => ⟨6 + i.1, by omega⟩
      invFun := fun i =>
        if h0 : i.1 < 2 then Sum.inl ⟨i.1, h0⟩
        else if h1 : i.1 < 4 then Sum.inr (Sum.inl ⟨i.1 - 2, by omega⟩)
        else if h2 : i.1 < 6 then Sum.inr (Sum.inr (Sum.inl ⟨i.1 - 4, by omega⟩))
        else Sum.inr (Sum.inr (Sum.inr ⟨i.1 - 6, by omega⟩))
      left_inv := fun x => by
        rcases x with i | (i | (i | i)) <;> fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have hMdet : M.det = -5038848 := by
    rw [← Matrix.det_reindex_self f2.symm M]
    have hblocksInt : Matrix.reindex f2.symm f2.symm (Matrix.of gramInt) =
        Matrix.fromBlocks !![(12 : ℤ), -6; -6, 12] 0 0
          (Matrix.fromBlocks !![(0 : ℤ), 6; 6, 0] 0 0
            (Matrix.fromBlocks !![(0 : ℤ), 6; 6, 0] 0 0 !![(0 : ℤ), 6; 6, 0])) := by decide
    have hmap22 : ∀ a b c d : ℤ,
        (!![a, b; c, d]).map (fun x : ℤ => (x : F)) = !![(a : F), b; c, d] := fun a b c d => by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hblocks : Matrix.reindex f2.symm f2.symm M =
        Matrix.fromBlocks !![(12 : F), -6; -6, 12] 0 0
          (Matrix.fromBlocks !![(0 : F), 6; 6, 0] 0 0
            (Matrix.fromBlocks !![(0 : F), 6; 6, 0] 0 0 !![(0 : F), 6; 6, 0])) := by
      rw [hM]
      have hmap := congrArg (Matrix.map · (Int.castRingHom F)) hblocksInt
      have hsub : (Matrix.reindex f2.symm f2.symm (Matrix.of gramInt)).map (Int.castRingHom F) =
          Matrix.reindex f2.symm f2.symm (Matrix.of fun i j => (gramInt i j : F)) := by
        ext x y; rfl
      rw [hsub] at hmap
      simpa [Matrix.fromBlocks_map, hmap22] using hmap
    rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_fromBlocks_zero₁₂]
    simp only [Matrix.det_fin_two]
    norm_num
  refine ⟨hdet_eq.trans hMdet, by norm_num, fun p hp => ?_⟩
  constructor
  · intro hdvd
    rw [show (5038848 : ℕ) = 2 ^ 8 * 3 ^ 9 by norm_num] at hdvd
    rcases hp.dvd_mul.mp hdvd with h2 | h3
    · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    · right; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
  · rintro (rfl | rfl) <;> norm_num

/-- **Exercise 5.8** (Humphreys p. 24): Let `L = L_1 ⊕ … ⊕ L_t` be the decomposition of a
semisimple Lie algebra `L` into its simple ideals. Then the abstract semisimple and nilpotent parts
of `x = ∑ x_i ∈ L` (`x_i ∈ L_i`) are the sums `∑ (x_i)_s` and `∑ (x_i)_n` of the semisimple and
nilpotent parts in each `L_i` of the components `x_i`. -/
theorem exercise_5_8 {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    {t : ℕ} (Ls : Fin t → LieIdeal F L)
    (hsimple : ∀ i, LieAlgebra.IsSimple F (Ls i))
    (hint : DirectSum.IsInternal (fun i => (Ls i).toSubmodule))
    (x : ∀ i : Fin t, Ls i) :
    have : LieAlgebra.IsKilling F L := inferInstance
    have : ∀ i, LieAlgebra.IsKilling F (Ls i) := fun i => by
      have := hsimple i; exact inferInstance
    TauCeti.LieAlgebra.semisimplePart F (∑ i : Fin t, (x i : L)) =
      ∑ i : Fin t, (TauCeti.LieAlgebra.semisimplePart F (L := Ls i) (x i) : L) ∧
    TauCeti.LieAlgebra.nilpotentPart F (∑ i : Fin t, (x i : L)) =
      ∑ i : Fin t, (TauCeti.LieAlgebra.nilpotentPart F (L := Ls i) (x i) : L) := by
  have : LieAlgebra.IsKilling F L := inferInstance
  have : ∀ i, LieAlgebra.IsKilling F (Ls i) := fun i => by
    have := hsimple i; exact inferInstance
  obtain ⟨hind, htop⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hint
  have hcomm : ∀ i j, i ≠ j → ∀ a ∈ Ls i, ∀ b ∈ Ls j, ⁅a, b⁆ = 0 := fun i j hij a ha b hb =>
    Submodule.disjoint_def.mp (hind.pairwiseDisjoint hij) ⁅a, b⁆
      (ideal_lie_right (Ls i) ha)
      ((Ls j).lie_mem hb)
  let sVec : ∀ i : Fin t, Ls i := fun i => TauCeti.LieAlgebra.semisimplePart F (L := Ls i) (x i)
  let nVec : ∀ i : Fin t, Ls i := fun i => TauCeti.LieAlgebra.nilpotentPart F (L := Ls i) (x i)
  let sL : L := ∑ i : Fin t, (sVec i : L)
  let nL : L := ∑ i : Fin t, (nVec i : L)
  have hbr_sum : ∀ (u : ∀ i : Fin t, Ls i) (i : Fin t) (y : Ls i),
      ⁅∑ j : Fin t, (u j : L), (y : L)⁆ = (⁅u i, y⁆ : L) := fun u i y => by
    rw [sum_lie, Finset.sum_eq_single i]
    · rfl
    · intro j _ hji; exact hcomm j i hji (u j).1 (u j).2 y.1 y.2
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- 1. `ad_L nL` is nilpotent: on each summand `Ls i` it acts as `ad_{Ls i} (nVec i)`!
  have hnil_L : IsNilpotent (LieAlgebra.ad F L nL) := by
    have hfin : ∀ i : Fin t, ∃ k : ℕ, (LieAlgebra.ad F (Ls i) (nVec i)) ^ k = 0 := fun i =>
      TauCeti.LieAlgebra.isNilpotent_ad_nilpotentPart F (x i)
    choose k hk using hfin
    let K := Finset.univ.sup k
    refine ⟨K, ?_⟩
    have hpow_summand : ∀ (m : ℕ) (i : Fin t) (y : Ls i),
        (LieAlgebra.ad F L nL ^ m) (y : L) = (((LieAlgebra.ad F (Ls i) (nVec i)) ^ m) y : L) := by
      intro m i y
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ihm]
        exact hbr_sum nVec i _
    have hzero_on : ∀ z ∈ ⨆ i : Fin t, (Ls i).toSubmodule, (LieAlgebra.ad F L nL ^ K) z = 0 := by
      intro z hz
      induction hz using Submodule.iSup_induction' with
      | mem i w hw =>
        rw [hpow_summand K i ⟨w, hw⟩]
        have hle : k i ≤ K := Finset.le_sup (Finset.mem_univ i)
        have h0 : ((LieAlgebra.ad F (Ls i) (nVec i)) ^ K) ⟨w, hw⟩ = 0 := by
          have : (LieAlgebra.ad F (Ls i) (nVec i)) ^ K = 0 := by
            rw [← Nat.add_sub_of_le hle, pow_add, hk i, zero_mul]
          rw [this]; rfl
        rw [h0]; rfl
      | zero => exact map_zero _
      | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
    ext z; exact hzero_on z (htop ▸ trivial)
  -- 2. `ad_L sL` is semisimple: eigenvectors on each summand `Ls i` are eigenvectors of `ad_L sL`!
  have hss_L : (LieAlgebra.ad F L sL).IsSemisimple := by
    rw [isSemisimple_iff_iSup_eigenspace_eq_top, eq_top_iff]
    intro z _
    have hmem : ∀ z ∈ ⨆ i : Fin t, (Ls i).toSubmodule,
        z ∈ ⨆ μ : F, (LieAlgebra.ad F L sL).eigenspace μ := by
      intro z hz
      induction hz using Submodule.iSup_induction' with
      | mem i w hw =>
        have hss_i := (TauCeti.LieAlgebra.isSemisimple_ad_semisimplePart F (x i)).iSup_eigenspace_eq_top
        have hmap : ∀ u : Ls i, u ∈ ⨆ μ : F, (LieAlgebra.ad F (Ls i) (sVec i)).eigenspace μ →
            (u : L) ∈ ⨆ μ : F, (LieAlgebra.ad F L sL).eigenspace μ := by
          intro u hu
          induction hu using Submodule.iSup_induction' with
          | mem μ y hy =>
            refine le_iSup (fun μ => (LieAlgebra.ad F L sL).eigenspace μ) μ ?_
            rw [Module.End.mem_eigenspace_iff] at hy ⊢
            change ⁅sL, (y : L)⁆ = μ • (y : L)
            rw [hbr_sum sVec i y]
            exact congrArg Subtype.val hy
          | zero => exact Submodule.zero_mem _
          | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
        exact hmap ⟨w, hw⟩ (hss_i ▸ trivial)
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    exact hmem z (htop ▸ trivial)
  -- 3. `[nL, sL] = 0` and `nL + sL = ∑ x i`
  have hns_comm : ⁅nL, sL⁆ = 0 := by
    simp only [nL, sL, sum_lie]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [lie_sum, Finset.sum_eq_single i]
    · have h0 : ⁅nVec i, sVec i⁆ = 0 := TauCeti.LieAlgebra.lie_nilpotentPart_semisimplePart F (x i)
      exact congrArg Subtype.val h0
    · intro j _ hji; exact hcomm i j (Ne.symm hji) (nVec i).1 (nVec i).2 (sVec j).1 (sVec j).2
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_eq : ∑ i : Fin t, (x i : L) = nL + sL := by
    simp only [nL, sL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : nVec i + sVec i = x i := TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart F (x i)
    exact (congrArg Subtype.val h0).symm
  have hpair : (nL, sL) = TauCeti.LieAlgebra.jordanDecomposition F (∑ i : Fin t, (x i : L)) :=
    (TauCeti.LieAlgebra.eq_jordanDecomposition_iff F (∑ i : Fin t, (x i : L)) nL sL).mpr
      ⟨hnil_L, hss_L, hns_comm, hsum_eq⟩
  exact ⟨(congrArg Prod.snd hpair).symm, (congrArg Prod.fst hpair).symm⟩

end Sec5_Exercises

end HumphreysCh2
