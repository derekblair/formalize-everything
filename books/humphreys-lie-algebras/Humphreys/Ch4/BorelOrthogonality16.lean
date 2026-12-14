/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.StandardBorel16
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Humphreys.Ch4.JordanParts16

/-! # Killing orthogonality and Borel intersections (Humphreys Exercise 16.8) -/

open LieAlgebra LieModule LieSubalgebra Module
noncomputable section
namespace HumphreysCh4
variable {F : Type*} [Field F]

def killingOrth {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (U : Submodule F L) : Submodule F L :=
  (killingForm F L).orthogonal U

lemma mem_killingOrth {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (U : Submodule F L) (x : L) :
    x ∈ killingOrth (F := F) U ↔ ∀ y ∈ U, killingForm F L x y = 0 := by
  simp only [killingOrth, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h y hy
    simpa using ((LieModule.traceForm_isSymm F L L).eq y x).symm.trans (h y hy)
  · intro h y hy
    simpa using ((LieModule.traceForm_isSymm F L L).eq y x).trans (h y hy)

lemma finrank_killingOrth {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.IsKilling F L] (U : Submodule F L) :
    Module.finrank F U + Module.finrank F (killingOrth (F := F) U) = Module.finrank F L := by
  rw [killingOrth, LinearMap.BilinForm.finrank_orthogonal
    (LieAlgebra.IsKilling.killingForm_nondegenerate F L)]
  exact Nat.add_sub_of_le (Submodule.finrank_le U)

lemma killingOrth_killingOrth {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsKilling F L] (U : Submodule F L) :
    killingOrth (F := F) (killingOrth (F := F) U) = U := by
  have hle : U ≤ killingOrth (F := F) (killingOrth (F := F) U) := by
    intro u hu
    rw [mem_killingOrth]
    intro x hx
    have h1 := (mem_killingOrth U x).mp hx u hu
    simpa using ((LieModule.traceForm_isSymm F L L).eq u x).trans h1
  have h1 := finrank_killingOrth (F := F) U
  have h2 := finrank_killingOrth (F := F) (killingOrth (F := F) U)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

lemma killingOrth_sup {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (U V : Submodule F L) :
    killingOrth (F := F) (U ⊔ V) = killingOrth (F := F) U ⊓ killingOrth (F := F) V := by
  ext x
  simp only [mem_killingOrth, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun u hu => h u (Submodule.mem_sup_left hu),
      fun v hv => h v (Submodule.mem_sup_right hv)⟩
  · rintro ⟨hU, hV⟩ z hz
    rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
    rw [map_add, hU u hu, hV v hv, add_zero]

lemma killingOrth_inf {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.IsKilling F L] (U V : Submodule F L) :
    killingOrth (F := F) (U ⊓ V) = killingOrth (F := F) U ⊔ killingOrth (F := F) V := by
  have h := killingOrth_sup (F := F) (killingOrth (F := F) U) (killingOrth (F := F) V)
  rw [killingOrth_killingOrth, killingOrth_killingOrth] at h
  rw [← h, killingOrth_killingOrth]

variable [CharZero F] {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
  [LieAlgebra.IsKilling F L]

/-- The positive nilradical of a standard Borel is its Killing orthogonal, Exercise 16.8(a). -/
theorem positiveNilradical_eq_killingOrth (H : LieSubalgebra F L) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable F H L] (b : (IsKilling.rootSystem H).Base) :
    (TauCeti.positiveNilradical H b).toSubmodule =
      killingOrth (TauCeti.borelSubalgebra H b).toSubmodule := by
  have hle : (TauCeti.positiveNilradical H b).toSubmodule ≤
      killingOrth (TauCeti.borelSubalgebra H b).toSubmodule := by
    intro n hn
    rw [mem_killingOrth]
    intro y hy
    change n ∈ TauCeti.rootSpaceSpan H _ at hn
    rw [TauCeti.rootSpaceSpan_eq_iSup] at hn
    refine LieSubmodule.iSup_induction (motive := fun n => killingForm F L n y = 0) _ hn
      (fun α n hn => ?_) (by simp) (fun _ _ ha hb => by simp [ha,hb])
    rw [TauCeti.borelSubalgebra_toSubmodule] at hy
    obtain ⟨h,hh,m,hm,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    have hcartan := killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero F L H hn
      (toLieSubmodule_le_rootSpace_zero F L H hh) (by simp)
    rw [hcartan, zero_add]
    change m ∈ TauCeti.rootSpaceSpan H _ at hm
    rw [TauCeti.rootSpaceSpan_eq_iSup] at hm
    refine LieSubmodule.iSup_induction (motive := fun m => killingForm F L n m = 0) _ hm
      (fun β m hm => ?_) (by simp) (fun _ _ ha hb => by simp [ha,hb])
    apply killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero F L H hn hm
    intro heq
    apply TauCeti.root_add_ne_zero_of_mem_posRoots_of_mem_posRootCone (IsKilling.rootSystem H) b
      α.2 (TauCeti.root_mem_posRootCone_of_mem_posRoots _ _ β.2)
    ext h
    exact congrFun heq h
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h1 := finrank_killingOrth (F := F) (TauCeti.borelSubalgebra H b).toSubmodule
  have h2 : finrank F (TauCeti.negativeNilradical H b) + finrank F (TauCeti.borelSubalgebra H b)
      = finrank F L := Submodule.finrank_add_eq_of_isCompl (TauCeti.isCompl_negativeNilradical_borelSubalgebra H b)
  have h3 := finrank_negativeNilradical_eq_positiveNilradical H b
  change finrank F (TauCeti.borelSubalgebra H b) + _ = _ at h1
  change finrank F (TauCeti.positiveNilradical H b) = _
  omega

omit [CharZero F] [IsKilling F L] in
private lemma map_mem_killingOrth_iff (e : L ≃ₗ⁅F⁆ L) (B : LieSubalgebra F L) (x : L) :
    e x ∈ killingOrth (B.map e.toLieHom).toSubmodule ↔ x ∈ killingOrth B.toSubmodule := by
  rw [mem_killingOrth, mem_killingOrth]
  constructor
  · intro h y hy
    simpa using h (e y) ⟨y,hy,rfl⟩
  · rintro h _ ⟨y,hy,rfl⟩
    simpa using h y hy

/-- Over a Borel conjugate to a standard Borel, its Killing orthogonal consists exactly of
the elements of the Borel that act nilpotently on the ambient Lie algebra. -/
theorem mem_killingOrth_of_map_eq_standardBorel
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (b : (IsKilling.rootSystem H).Base) {B : LieSubalgebra F L}
    (e : L ≃ₗ⁅F⁆ L) (he : B.map e.toLieHom = TauCeti.borelSubalgebra H b) (x : L) :
    x ∈ killingOrth B.toSubmodule ↔ x ∈ B ∧ IsNilpotent (ad F L x) := by
  rw [← map_mem_killingOrth_iff e B x, he, ← positiveNilradical_eq_killingOrth]
  have hxB : e x ∈ TauCeti.borelSubalgebra H b ↔ x ∈ B := by
    rw [← he]
    constructor
    · rintro ⟨y,hy,hyx⟩
      exact e.injective hyx ▸ hy
    · exact fun h => ⟨x,h,rfl⟩
  have hn : IsNilpotent (ad F L (e x)) ↔ IsNilpotent (ad F L x) := by
    rw [← LieAlgebra.conj_ad_apply e x]
    exact IsNilpotent.map_iff (f := e.toLinearEquiv.conjAlgEquiv F) (e.toLinearEquiv.conjAlgEquiv F).injective
  constructor
  · intro h
    have hB := TauCeti.positiveNilradical_le_borelSubalgebra H b h
    exact ⟨hxB.mp hB, hn.mp ((isNilpotent_ad_iff_mem_positiveNilradical H b hB).mpr h)⟩
  · rintro ⟨hB,hN⟩
    exact (isNilpotent_ad_iff_mem_positiveNilradical H b (hxB.mpr hB)).mp (hn.mpr hN)

omit [CharZero F] in
/-- The linear-algebra step of Exercise 16.8(b). -/
theorem sup_inf_eq_of_killingOrth {B B' : LieSubalgebra F L}
    (hB : ∀ x, x ∈ killingOrth B.toSubmodule ↔ x ∈ B ∧ IsNilpotent (ad F L x))
    (hB' : ∀ x, x ∈ killingOrth B'.toSubmodule ↔ x ∈ B' ∧ IsNilpotent (ad F L x)) :
    B.toSubmodule = killingOrth B.toSubmodule ⊔ (B ⊓ B').toSubmodule := by
  let N := killingOrth B.toSubmodule
  let N' := killingOrth B'.toSubmodule
  have hn : N ≤ B.toSubmodule := fun x hx => ((hB x).mp hx).1
  have hinf : B.toSubmodule ⊓ N' ≤ N := fun x hx => (hB x).mpr ⟨hx.1, ((hB' x).mp hx.2).2⟩
  calc B.toSubmodule = killingOrth (N ⊔ (B.toSubmodule ⊓ N')) := by
         rw [sup_eq_left.mpr hinf, killingOrth_killingOrth]
       _ = B.toSubmodule ⊓ (N ⊔ B'.toSubmodule) := by
         rw [killingOrth_sup, killingOrth_inf, killingOrth_killingOrth, killingOrth_killingOrth]
       _ = N ⊔ (B ⊓ B').toSubmodule := by
         rw [inf_comm, sup_inf_assoc_of_le _ hn, inf_comm]
         rfl

omit [LieAlgebra.IsKilling F L] in
/-- Exercise 16.8(c). The intersection of two Borels contains the Jordan parts of
each of its elements. -/
theorem jordan_parts_mem_borel_inf
    {B B' : LieSubalgebra F L} (hB : IsBorelSubalgebra B) (hB' : IsBorelSubalgebra B')
    {s n : L} (hx : s+n ∈ B ⊓ B') (hs : (ad F L s).IsSemisimple)
    (hn : IsNilpotent (ad F L n)) (hcomm : ⁅s,n⁆ = 0) :
    s ∈ B ⊓ B' ∧ n ∈ B ⊓ B' := by
  have h1 := jordan_parts_mem_self_normalizing B (lemma_16_3A hB) hx.1 hs hn hcomm
  have h2 := jordan_parts_mem_self_normalizing B' (lemma_16_3A hB') hx.2 hs hn hcomm
  exact ⟨⟨h1.1,h2.1⟩,⟨h1.2,h2.2⟩⟩

end HumphreysCh4
