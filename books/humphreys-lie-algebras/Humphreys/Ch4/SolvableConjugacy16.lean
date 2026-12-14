/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.ElementaryAutomorphisms16
import Humphreys.Ch4.EngelSubalgebras15
import Mathlib.Algebra.Lie.LieTheorem

/-! # Conjugacy of Cartan subalgebras in solvable Lie algebras (Humphreys §16.2) -/

open scoped Cardinal
open LieAlgebra LieSubalgebra LieModule Module Submodule

noncomputable section

namespace HumphreysCh4

/-! ## §16.2 Conjugacy of CSA's — solvable case (pp. 82–83) -/

section Sec16_2

variable {F : Type*} [Field F]

/-- Every nonzero finite-dimensional solvable Lie algebra possesses a nonzero abelian ideal of
minimal positive dimension (Humphreys p. 83). -/
private lemma exists_minimal_nonzero_abelian_ideal {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsSolvable L] (hpos : 0 < Module.finrank F L) :
    ∃ A : LieIdeal F L, A ≠ ⊥ ∧ IsLieAbelian A ∧
      ∀ I : LieIdeal F L, I ≤ A → I = ⊥ ∨ I = A := by
  classical
  -- Find the last nonzero term of the derived series (which is a nonzero abelian ideal of `L`):
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable (R := F) (L := L)
  have h0ne : LieAlgebra.derivedSeries F L 0 ≠ ⊥ := by
    intro h0
    have htop : (⊤ : LieIdeal F L) = ⊥ := by simpa using h0
    have hsub : Subsingleton L := ⟨fun x y => by
      have hx : x ∈ (⊥ : LieIdeal F L) := htop ▸ LieSubmodule.mem_top x
      have hy : y ∈ (⊥ : LieIdeal F L) := htop ▸ LieSubmodule.mem_top y
      rw [LieSubmodule.mem_bot] at hx hy
      rw [hx, hy]⟩
    have hdim0 : Module.finrank F L = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hex : ∃ n, LieAlgebra.derivedSeries F L n = ⊥ := ⟨k, hk⟩
  let m := Nat.find hex
  have hm0 : LieAlgebra.derivedSeries F L m = ⊥ := Nat.find_spec hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h => h0ne (h ▸ hm0)
  let D : LieIdeal F L := LieAlgebra.derivedSeries F L (m - 1)
  have hD_ne : D ≠ ⊥ := Nat.find_min hex (by omega)
  have hD_ab : IsLieAbelian D := ⟨fun x y => by
    apply Subtype.ext
    have hmem : ⁅x.1, y.1⁆ ∈ LieAlgebra.derivedSeries F L m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      rw [hm_eq, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      exact LieSubmodule.lie_mem_lie x.2 y.2
    rw [hm0, LieSubmodule.mem_bot] at hmem
    exact hmem⟩
  -- Choose a nonzero ideal `A ≤ D` of minimal positive dimension!
  let S : Set ℕ := {d | ∃ A : LieIdeal F L, A ≤ D ∧ A ≠ ⊥ ∧ Module.finrank F A = d}
  have hS_ne : S.Nonempty := ⟨Module.finrank F D, D, le_rfl, hD_ne, rfl⟩
  obtain ⟨A, hAD, hAne, hAdim⟩ := Nat.find_spec hS_ne
  have hAab : IsLieAbelian A := ⟨fun x y => by
    have h := congrArg Subtype.val (hD_ab.trivial ⟨x.1, hAD x.2⟩ ⟨y.1, hAD y.2⟩)
    exact Subtype.ext h⟩
  refine ⟨A, hAne, hAab, fun I hIA => ?_⟩
  by_cases hI0 : I = ⊥
  · exact Or.inl hI0
  · right
    have hmin : Module.finrank F A ≤ Module.finrank F I :=
      hAdim ▸ Nat.find_min' hS_ne ⟨I, hIA.trans hAD, hI0, rfl⟩
    have hle : Module.finrank F I ≤ Module.finrank F A := Submodule.finrank_mono hIA
    exact LieSubmodule.toSubmodule_injective
      (Submodule.eq_of_le_of_finrank_eq hIA (le_antisymm hle hmin))

/-- If `K ≤ L` is a subalgebra and `H ≤ K` is a Cartan subalgebra of `L`, then `H.comap K.incl`
is a Cartan subalgebra of `K`. -/
lemma isCartanSubalgebra_comap_of_le {L : Type*} [LieRing L] [LieAlgebra F L]
    (K H : LieSubalgebra F L) (hHK : H ≤ K) (hH : H.IsCartanSubalgebra) :
    (H.comap K.incl).IsCartanSubalgebra := by
  have heq : H.comap K.incl ≃ₗ⁅F⁆ H :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hHK y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  have hnil : LieRing.IsNilpotent (H.comap K.incl) :=
    heq.nilpotent_iff_equiv_nilpotent.mpr hH.nilpotent
  refine ⟨hnil, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  have hxL : x.1 ∈ H.normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro h hh
    exact (LieSubalgebra.mem_normalizer_iff _ x).mp hx ⟨h, hHK hh⟩ hh
  rwa [hH.self_normalizing] at hxL

/-- In a nilpotent Lie algebra, the only Cartan subalgebra is `⊤`. -/
private lemma eq_top_of_isCartanSubalgebra_of_isNilpotent {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [Infinite F] [LieRing.IsNilpotent L]
    (H : LieSubalgebra F L) (hH : H.IsCartanSubalgebra) : H = ⊤ := by
  have hcard : (Module.finrank F L : Cardinal) ≤ #F :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  obtain ⟨⟨x, rfl⟩, _⟩ := ((theorem_15_3 hcard).1 H).mp hH
  exact top_unique (nilpotentSubalgebra_le_engel (⊤ : LieSubalgebra F L) ⟨x, trivial⟩)

variable [CharZero F] [IsAlgClosed F]

/-- Lie's theorem gives a common eigenline in a minimal nonzero ideal of a solvable
algebra. Minimality forces the ideal to equal that eigenline. -/
private theorem exists_weight_on_minimal_ideal {M : Type*} [LieRing M] [LieAlgebra F M]
    [FiniteDimensional F M] [LieAlgebra.IsSolvable M] (A : LieIdeal F M) (hne : A ≠ ⊥)
    (hmin : ∀ I : LieIdeal F M, I ≤ A → I = ⊥ ∨ I = A) :
    ∃ χ : M →ₗ[F] F, ∀ u, ∀ v ∈ A, ⁅u, v⁆ = χ u • v := by
  have : Nontrivial A := (LieSubmodule.nontrivial_iff_ne_bot F M M).mpr hne
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable F M A
  obtain ⟨⟨v, hv⟩, hvne⟩ := exists_ne (0 : LieModule.weightSpace A χ)
  have heigen (u : M) : ⁅u, (v : M)⁆ = χ u • (v : M) :=
    congrArg Subtype.val ((LieModule.mem_weightSpace χ v).mp hv u)
  let J : LieIdeal F M :=
    { Submodule.span F {(v : M)} with
      lie_mem := fun {u w} hw => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [lie_smul, heigen, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)) }
  have hvJ : (v : M) ∈ J := Submodule.subset_span (Set.mem_singleton _)
  have hJA : J ≤ A := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2)
  have heq : J = A := (hmin J hJA).resolve_left fun h => hvne (Subtype.ext <| Subtype.ext (by
    rwa [h, LieSubmodule.mem_bot] at hvJ))
  refine ⟨χ, fun u w hw => ?_⟩
  have hwJ : w ∈ J := heq.symm ▸ hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwJ
  rw [lie_smul, heigen, smul_comm]

/-- **Theorem 16.2 (Conjugacy of CSA's — solvable case)** (Humphreys §16.2, pp. 82–83):
Let `L` be a finite-dimensional solvable Lie algebra over an algebraically closed field `F` of
characteristic `0`. Any two Cartan subalgebras `H₁, H₂` of `L` are conjugate under `E(L)`. -/
theorem theorem_16_2 {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.IsSolvable L] (H₁ H₂ : LieSubalgebra F L)
    (hH₁ : H₁.IsCartanSubalgebra) (hH₂ : H₂.IsCartanSubalgebra) :
    ∃ σ ∈ elementaryAutGroup F L,
      H₁.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = H₂ := by
  classical
  -- Strong induction on `n = finrank F L` (quantifying over `L` in the same universe):
  suffices ∀ (n : ℕ) (M : Type _) [LieRing M] [LieAlgebra F M] [FiniteDimensional F M]
      [LieAlgebra.IsSolvable M], Module.finrank F M = n →
      ∀ (K₁ K₂ : LieSubalgebra F M), K₁.IsCartanSubalgebra → K₂.IsCartanSubalgebra →
      ∃ σ ∈ elementaryAutGroup F M,
        K₁.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = K₂ from
    this (Module.finrank F L) L rfl H₁ H₂ hH₁ hH₂
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ _ _ hdim K₁ K₂ hK₁ hK₂
    by_cases hnil : LieRing.IsNilpotent M
    · have h1 := eq_top_of_isCartanSubalgebra_of_isNilpotent K₁ hK₁
      have h2 := eq_top_of_isCartanSubalgebra_of_isNilpotent K₂ hK₂
      exact ⟨1, one_mem _, by rw [h1, h2, map_autGroup_one]⟩
    · have hpos : 0 < Module.finrank F M := by
        by_contra h0
        have hdim0 : Module.finrank F M = 0 := by omega
        have : Subsingleton M := Module.finrank_zero_iff.mp hdim0
        have : IsLieAbelian M := ⟨fun _ _ => Subsingleton.elim _ _⟩
        exact hnil inferInstance
      obtain ⟨A, hAne, hAab, hAmin⟩ := exists_minimal_nonzero_abelian_ideal (F := F) (L := M) hpos
      let M' := M ⧸ A
      let φ : M →ₗ⁅F⁆ M' := A.mkQ
      have hφ : Function.Surjective φ := A.surjective_mkQ
      have : LieAlgebra.IsSolvable M' :=
        hφ.lieAlgebra_isSolvable
      have hA_pos : 0 < Module.finrank F A :=
        Module.finrank_pos_iff.mpr ((LieSubmodule.nontrivial_iff_ne_bot F M M).mpr hAne)
      have hM'_lt : Module.finrank F M' < n := by
        have hsum := Submodule.finrank_quotient_add_finrank A.toSubmodule
        change Module.finrank F M' + Module.finrank F A = Module.finrank F M at hsum
        omega
      let K₁' := K₁.map φ
      let K₂' := K₂.map φ
      have hcard : (Module.finrank F M : Cardinal) ≤ #F :=
        Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
      have hK₁' : K₁'.IsCartanSubalgebra := lemma_15_4A hcard φ hφ K₁ hK₁
      have hK₂' : K₂'.IsCartanSubalgebra := lemma_15_4A hcard φ hφ K₂ hK₂
      obtain ⟨σ', hσ', hσ'_eq⟩ := ih (Module.finrank F M') hM'_lt M' rfl K₁' K₂' hK₁' hK₂'
      obtain ⟨σ, hσ, hσφ⟩ := lemma_16_1 hφ hσ'
      let P₁ : LieSubalgebra F M := K₁'.comap φ
      let P₂ : LieSubalgebra F M := K₂'.comap φ
      have hσP : P₁.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = P₂ := by
        ext z
        simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, P₁, P₂, LieSubalgebra.mem_comap]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [hσφ w, ← hσ'_eq]
          exact ⟨φ w, hw, rfl⟩
        · intro hz
          refine ⟨(HumphreysCh1.autGroupToLieEquiv σ).symm z, ?_, LieEquiv.apply_symm_apply _ z⟩
          have h1 : HumphreysCh1.autGroupToLieEquiv σ'
              (φ ((HumphreysCh1.autGroupToLieEquiv σ).symm z)) = φ z := by
            rw [← hσφ, LieEquiv.apply_symm_apply]
          rw [← hσ'_eq] at hz
          rcases hz with ⟨u, hu, hu_eq⟩
          have h2 : φ ((HumphreysCh1.autGroupToLieEquiv σ).symm z) = u :=
            (HumphreysCh1.autGroupToLieEquiv σ').injective (h1.trans hu_eq.symm)
          rwa [h2]
      have hK₁_le_P₁ : K₁ ≤ P₁ := fun x hx => ⟨x, hx, rfl⟩
      have hK₂_le_P₂ : K₂ ≤ P₂ := fun x hx => ⟨x, hx, rfl⟩
      let σK₁ : LieSubalgebra F M := K₁.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom
      have hσK₁_le_P₂ : σK₁ ≤ P₂ := by
        rw [← hσP]
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u, hK₁_le_P₁ hu, rfl⟩
      have hσK₁_CSA : σK₁.IsCartanSubalgebra :=
        lemma_15_4A hcard (HumphreysCh1.autGroupToLieEquiv σ).toLieHom
          (HumphreysCh1.autGroupToLieEquiv σ).surjective K₁ hK₁
      by_cases hP₂_top : P₂ = ⊤
      · -- Case `P₂ = ⊤`: then `P₁ = ⊤` too, so `M = K₂ + A = K₁ + A`!
        have hP₁_top : P₁ = ⊤ := by
          rw [eq_top_iff]
          intro x _
          have hx : HumphreysCh1.autGroupToLieEquiv σ x ∈ P₂ := by rw [hP₂_top]; trivial
          rw [← hσP] at hx
          rcases hx with ⟨y, hy, hyx⟩
          have heq := (HumphreysCh1.autGroupToLieEquiv σ).injective hyx
          exact heq ▸ hy
        have hM_K₁A : ∀ v : M, ∃ y ∈ K₁, ∃ a ∈ A, v = y + a := by
          intro v
          have hv : v ∈ P₁ := by rw [hP₁_top]; trivial
          rcases hv with ⟨y, hy, hyv⟩
          have hsub : v - y ∈ A := by
            rw [← LieIdeal.mkQ_eq_zero, map_sub]
            exact sub_eq_zero.mpr hyv.symm
          exact ⟨y, hy, v - y, hsub, by abel⟩
        have hM_K₂A : ∀ v : M, ∃ y ∈ K₂, ∃ a ∈ A, v = y + a := by
          intro v
          have hv : v ∈ P₂ := by rw [hP₂_top]; trivial
          rcases hv with ⟨y, hy, hyv⟩
          have hsub : v - y ∈ A := by
            rw [← LieIdeal.mkQ_eq_zero, map_sub]
            exact sub_eq_zero.mpr hyv.symm
          exact ⟨y, hy, v - y, hsub, by abel⟩
        -- Express `K₂ = L_0(ad x)` via Theorem 15.3!
        obtain ⟨⟨x, hx_eq⟩, _⟩ := (theorem_15_3 hcard).1 K₂ |>.mp hK₂
        obtain ⟨χ, hχ⟩ := exists_weight_on_minimal_ideal A hAne hAmin
        have hχx : χ x ≠ 0 := by
          intro hzero
          have hAK : ∀ w ∈ A, w ∈ K₂ := by
            intro w hw
            rw [hx_eq, LieSubalgebra.mem_engel_iff]
            refine ⟨1, ?_⟩
            simp [ad_apply, hχ x w hw, hzero]
          have htop : K₂ = ⊤ := by
            apply top_unique
            intro v _
            obtain ⟨k, hk, a, ha, rfl⟩ := hM_K₂A v
            exact K₂.add_mem hk (hAK a ha)
          exact hnil ((LieSubalgebra.topEquiv (R := F) (L := M)).nilpotent_iff_equiv_nilpotent.mp
            (htop ▸ hK₂.nilpotent))
        obtain ⟨y, hyK₁, z, hzA, hxyz⟩ := hM_K₁A x
        let z' : M := (χ x)⁻¹ • z
        have hz'A : z' ∈ A := A.smul_mem _ hzA
        have hxz' : ⁅x, z'⁆ = z := by
          rw [hχ x z' hz'A]
          simp [z', smul_smul, hχx]
        have hz'Strong : IsStronglyAdNilpotent F z' :=
          ⟨x, χ x, hχx, Module.End.eigenspace_le_maxGenEigenspace
            (Module.End.mem_eigenspace_iff.mpr (hχ x z' hz'A))⟩
        -- Since `A` is an abelian ideal, `(ad z') ^ 2 = 0` and `exp(ad z') ∈ E(M)`!
        let : LieAlgebra ℚ M := TauCeti.ratLieAlgebra F M
        have hz'_sq : (ad F M z') ^ 2 = 0 := by
          ext w
          simp only [sq, mul_apply_eq_comp, ad_apply, LinearMap.zero_apply]
          have hwA : ⁅z', w⁆ ∈ A := by rw [← lie_skew]; exact neg_mem (A.lie_mem hz'A)
          exact congrArg Subtype.val (hAab.trivial ⟨z', hz'A⟩ ⟨⁅z', w⁆, hwA⟩)
        have hz'_nil : IsNilpotent (ad F M z') := ⟨2, hz'_sq⟩
        have hexp_mem := expAd_mem_elementaryAutGroup z' hz'Strong
        -- Compute `exp(ad z')(x) = x + [z', x] = x - z = y`!
        let τ : HumphreysCh1.autGroup F M :=
          HumphreysCh1.lieEquivToAutGroup (TauCeti.expAd z' hz'_nil.exists_pow_apply_eq_zero)
        have hτx : HumphreysCh1.autGroupToLieEquiv τ x = y := by
          simp only [τ, autGroupToLieEquiv_lieEquivToAutGroup]
          have hzzx : ⁅z', ⁅z', x⁆⁆ = 0 := by
            have h1 := LinearMap.congr_fun hz'_sq x
            simpa [sq, mul_apply_eq_comp, ad_apply] using h1
          rw [TauCeti.expAd_apply_of_lie_lie_eq_zero hz'_nil.exists_pow_apply_eq_zero hzzx,
            ← lie_skew, hxz', hxyz]
          abel
        -- Therefore `τ(K₂) = τ(engel F x) = engel F y`, which is a CSA containing `K₁`, hence `= K₁`!
        have hτK₂_eq : K₂.map (HumphreysCh1.autGroupToLieEquiv τ).toLieHom =
            LieSubalgebra.engel F y := by
          rw [hx_eq, ← hτx]
          ext w
          simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, LieSubalgebra.mem_engel_iff]
          have hpow : ∀ k (u : M),
              ((ad F M (HumphreysCh1.autGroupToLieEquiv τ x)) ^ k) (HumphreysCh1.autGroupToLieEquiv τ u) =
                HumphreysCh1.autGroupToLieEquiv τ (((ad F M x) ^ k) u) := by
            intro k
            induction k with
            | zero => intro u; rfl
            | succ k ihk =>
              intro u
              rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ihk u]
              exact ((HumphreysCh1.autGroupToLieEquiv τ).map_lie x _).symm
          constructor
          · rintro ⟨u, ⟨k, hk⟩, rfl⟩
            exact ⟨k, by rw [hpow k u, hk, map_zero]⟩
          · rintro ⟨k, hk⟩
            refine ⟨(HumphreysCh1.autGroupToLieEquiv τ).symm w, ⟨k, ?_⟩,
              LieEquiv.apply_symm_apply _ w⟩
            apply (HumphreysCh1.autGroupToLieEquiv τ).injective
            simpa only [LieEquiv.coe_toLieHom, map_zero] using
              (hpow k ((HumphreysCh1.autGroupToLieEquiv τ).symm w)).symm.trans
                (by rwa [LieEquiv.apply_symm_apply])
        have hK₁_le_eng : K₁ ≤ LieSubalgebra.engel F y := by
          have : LieRing.IsNilpotent K₁ := hK₁.nilpotent
          exact nilpotentSubalgebra_le_engel K₁ ⟨y, hyK₁⟩
        have heng_CSA : (LieSubalgebra.engel F y).IsCartanSubalgebra := by
          rw [← hτK₂_eq]
          exact lemma_15_4A hcard _ (HumphreysCh1.autGroupToLieEquiv τ).surjective K₂ hK₂
        have hK₁_eq : K₁ = LieSubalgebra.engel F y := by
          let E := LieSubalgebra.engel F y
          have : LieRing.IsNilpotent E := heng_CSA.nilpotent
          have hcomap := eq_top_of_isCartanSubalgebra_of_isNilpotent (K₁.comap E.incl)
            (isCartanSubalgebra_comap_of_le E K₁ hK₁_le_eng hK₁)
          refine le_antisymm hK₁_le_eng fun w hw => ?_
          have : (⟨w, hw⟩ : E) ∈ K₁.comap E.incl := by rw [hcomap]; trivial
          exact this
        refine ⟨τ⁻¹, inv_mem hexp_mem, ?_⟩
        exact (map_autGroup_inv_eq_iff K₁ K₂ τ).mpr (hK₁_eq.trans hτK₂_eq.symm)
      · -- Case `P₂ < ⊤`: apply IH inside `P₂` and lift `E(P₂)` to `E(M; P₂) ≤ E(M)`!
        have : LieAlgebra.IsSolvable P₂ :=
          (show Function.Injective P₂.incl from Subtype.val_injective).lieAlgebra_isSolvable
        have hP₂_lt : Module.finrank F P₂ < n := by
          rw [← hdim]
          exact Submodule.finrank_lt (fun h => hP₂_top (LieSubalgebra.toSubmodule_injective h))
        let J₁ : LieSubalgebra F P₂ := σK₁.comap P₂.incl
        let J₂ : LieSubalgebra F P₂ := K₂.comap P₂.incl
        have hJ₁ : J₁.IsCartanSubalgebra := isCartanSubalgebra_comap_of_le P₂ σK₁ hσK₁_le_P₂ hσK₁_CSA
        have hJ₂ : J₂.IsCartanSubalgebra := isCartanSubalgebra_comap_of_le P₂ K₂ hK₂_le_P₂ hK₂
        obtain ⟨τ', hτ', hτ'_eq⟩ := ih (Module.finrank F P₂) hP₂_lt P₂ rfl J₁ J₂ hJ₁ hJ₂
        obtain ⟨τ, hτ, hτ_res⟩ := elementaryAutSubgroup_restrict_surjective P₂ hτ'
        refine ⟨τ * σ, mul_mem (elementaryAutSubgroup_le P₂ hτ) hσ, ?_⟩
        rw [map_autGroup_mul]
        ext z
        simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hwP₂ : w ∈ P₂ := hσK₁_le_P₂ hw
          rw [hτ_res ⟨w, hwP₂⟩]
          have hmem : HumphreysCh1.autGroupToLieEquiv τ' ⟨w, hwP₂⟩ ∈ J₂ := by
            rw [← hτ'_eq]
            exact ⟨⟨w, hwP₂⟩, hw, rfl⟩
          exact hmem
        · intro hz
          have hzP₂ : z ∈ P₂ := hK₂_le_P₂ hz
          have hzJ₂ : (⟨z, hzP₂⟩ : P₂) ∈ J₂ := hz
          rw [← hτ'_eq] at hzJ₂
          rcases hzJ₂ with ⟨⟨w, hwP₂⟩, hw, hwz⟩
          refine ⟨w, hw, ?_⟩
          rw [hτ_res ⟨w, hwP₂⟩]
          exact congrArg Subtype.val hwz

end Sec16_2

end HumphreysCh4
