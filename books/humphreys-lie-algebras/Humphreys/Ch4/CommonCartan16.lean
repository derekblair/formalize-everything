/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.BorelOrthogonality16
import Humphreys.Ch4.BorelsContainingCartan16
import Humphreys.Ch4.SolvableConjugacy16
import Mathlib.LinearAlgebra.RootSystem.BaseExists

/-! # A common Cartan for two Borel subalgebras (Humphreys Exercise 16.8) -/

open LieAlgebra LieSubalgebra LieModule Module
noncomputable section
namespace HumphreysCh4
variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- Inside a solvable Lie algebra of linear maps, adding a nilpotent element preserves
invertibility. Lie's theorem supplies the common eigenspace for the induction. -/
private theorem injective_toEnd_add_of_nilpotent {B V : Type*}
    [LieRing B] [LieAlgebra F B] [LieAlgebra.IsSolvable B]
    [AddCommGroup V] [Module F V] [LieRingModule B V] [LieModule F B V] [FiniteDimensional F V]
    (s n : B) (hs : Function.Injective (toEnd F B V s)) (hn : IsNilpotent (toEnd F B V n)) :
    Function.Injective (toEnd F B V (s+n)) := by
  classical
  by_cases hv : Subsingleton V
  · exact Function.injective_of_subsingleton _
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hv
  obtain ⟨χ,hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable F B V
  let U := weightSpace V χ
  let Q := V ⧸ U
  let π := LieSubmodule.Quotient.mk' U
  obtain ⟨v,hv⟩ := exists_ne (0 : U)
  have hχn : χ n = 0 := isNilpotent_iff_eq_zero.mp
    (Module.End.HasEigenvalue.isNilpotent_of_isNilpotent hn
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr
        ((mem_weightSpace χ v.1).mp v.2 n), fun e => hv (Subtype.ext e)⟩))
  have hkill (u : U) : ⁅n, (u : V)⁆ = 0 := by rw [(mem_weightSpace χ _).mp u.2 n, hχn, zero_smul]
  have hsQ : Function.Injective (toEnd F B Q s) := by
    have hsurj := LinearMap.injective_iff_surjective.mp hs
    apply LinearMap.injective_iff_surjective.mpr
    intro q
    obtain ⟨v,rfl⟩ := LieSubmodule.Quotient.surjective_mk' U q
    obtain ⟨u,hu⟩ := hsurj v
    exact ⟨π u, congrArg π hu⟩
  have hnQ : IsNilpotent (toEnd F B Q n) := by
    obtain ⟨k,hk⟩ := hn
    have hpow (m : ℕ) (v : V) : ((toEnd F B Q n)^m) (π v) = π (((toEnd F B V n)^m) v) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]; rfl
    refine ⟨k, LinearMap.ext fun q => ?_⟩
    obtain ⟨u,rfl⟩ := LieSubmodule.Quotient.surjective_mk' U q
    exact (hpow k u).trans (by simp [hk])
  have hQ := injective_toEnd_add_of_nilpotent (V := Q) s n hsQ hnQ
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have huQ : π u = 0 := hQ ((congrArg π hu).trans (π.map_zero.trans (map_zero _).symm))
  have huU : u ∈ U := LieSubmodule.Quotient.mk_eq_zero'.mp huQ
  apply hs
  change ⁅s,u⁆ = _
  change ⁅s+n,u⁆ = 0 at hu
  simpa [add_lie, hkill ⟨u,huU⟩] using hu
termination_by finrank F V
decreasing_by
  have hpos : 0 < finrank F U := finrank_pos_iff.mpr hχ
  have heq := Submodule.finrank_quotient_add_finrank U.toSubmodule
  change finrank F Q + finrank F U = finrank F V at heq
  change finrank F Q < finrank F V
  omega

omit [CharZero F] [IsAlgClosed F] in
/-- If a subalgebra supplements a subspace containing the derived algebra, an element of
the subalgebra acting injectively on that subspace has its Cartan centralizer in the supplement. -/
private lemma exists_cartan_le_supplement {B : Type*} [LieRing B] [LieAlgebra F B]
    [FiniteDimensional F B] (N : Submodule F B) (A : LieSubalgebra F B)
    (hspan : A.toSubmodule ⊔ N = ⊤) (hder : ∀ u v : B, ⁅u,v⁆ ∈ N)
    {x : B} (hx : x ∈ A) (hinj : Set.InjOn (ad F B x) N) :
    ∃ C : LieSubalgebra F B, C.IsCartanSubalgebra ∧ C ≤ A := by
  let D := ad F B x
  let C : LieSubalgebra F B :=
    { D.ker with
      lie_mem' := fun {u v} hu hv => by
        change ⁅x, ⁅u,v⁆⁆ = 0
        change ⁅x,u⁆ = 0 at hu
        change ⁅x,v⁆ = 0 at hv
        rw [leibniz_lie, hu,hv, zero_lie,lie_zero,zero_add] }
  have hC (z : B) : z ∈ C ↔ D z = 0 := Iff.rfl
  have hNC {z : B} (hz : z ∈ N) (hzC : z ∈ C) : z = 0 :=
    hinj hz N.zero_mem ((hC z).mp hzC |>.trans D.map_zero.symm)
  have : IsLieAbelian C := ⟨fun u v => Subtype.ext
    (hNC (hder u v) (C.lie_mem u.2 v.2))⟩
  refine ⟨C, ⟨inferInstance, le_antisymm ?_ C.le_normalizer⟩, ?_⟩
  · intro y hy
    have hxC : x ∈ C := lie_self x
    have hxyC := (LieSubalgebra.mem_normalizer_iff' C y).mp hy x hxC
    exact hNC (hder x y) hxyC
  · intro y hy
    have hyspan : y ∈ A.toSubmodule ⊔ N := hspan.symm ▸ Submodule.mem_top
    obtain ⟨a,ha,n,hn,rfl⟩ := Submodule.mem_sup.mp hyspan
    have hsum : D a + D n = 0 := by simpa [map_add] using (hC _).mp hy
    let U := A.toSubmodule ⊓ N
    have hU (u : B) (hu : u ∈ U) : D u ∈ U := ⟨A.lie_mem hx hu.1, hder _ _⟩
    have hsurj : Function.Surjective (D.restrict hU) := LinearMap.injective_iff_surjective.mp
      (fun u v heq => Subtype.ext (hinj u.2.2 v.2.2 (congrArg Subtype.val heq)))
    have hDn : D n ∈ U := by
      rw [eq_neg_of_add_eq_zero_right hsum]
      exact U.neg_mem ⟨A.lie_mem hx ha, hder _ _⟩
    obtain ⟨u,hu⟩ := hsurj ⟨D n,hDn⟩
    have hun : (u : B) = n := hinj u.2.2 hn (congrArg Subtype.val hu)
    exact A.add_mem ha (hun ▸ u.2.1)

variable {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]

private lemma isCartan_map_incl_of_contains_cartan (B H : LieSubalgebra F L)
    [LieAlgebra.IsSolvable B] (hH : H.IsCartanSubalgebra) (hHB : H ≤ B)
    (C : LieSubalgebra F B) (hC : C.IsCartanSubalgebra) : (C.map B.incl).IsCartanSubalgebra := by
  obtain ⟨τ',hτ',he⟩ := theorem_16_2 (H.comap B.incl) C
    (isCartanSubalgebra_comap_of_le B H hHB hH) hC
  obtain ⟨τ,_,hres⟩ := elementaryAutSubgroup_restrict_surjective B hτ'
  let e := HumphreysCh1.autGroupToLieEquiv τ
  let e' := HumphreysCh1.autGroupToLieEquiv τ'
  have hm : H.map e.toLieHom = C.map B.incl := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      let v : B := ⟨u,hHB hu⟩
      refine ⟨e' v,?_,(hres v).symm⟩
      rw [← he]
      exact ⟨v,hu,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      rw [← he] at hv
      obtain ⟨u,hu,rfl⟩ := hv
      exact ⟨u.1,hu,hres u⟩
  rw [← hm]
  exact (isCartanSubalgebra_map_equiv e H).mp hH

/-- A supplement to the positive nilradical in a standard Borel contains a Cartan
subalgebra of the ambient Lie algebra. -/
theorem exists_cartan_of_sup_positiveNilradical [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (b : (IsKilling.rootSystem H).Base) (A : LieSubalgebra F L)
    (hA : A.toSubmodule ⊔ (TauCeti.positiveNilradical H b).toSubmodule =
      (TauCeti.borelSubalgebra H b).toSubmodule) :
    ∃ T : LieSubalgebra F L, T.IsCartanSubalgebra ∧ T ≤ A := by
  let B := TauCeti.borelSubalgebra H b
  let I := derivedSeries F B 1
  have : IsSolvable B := (isBorelSubalgebra_standard H b).1
  have hI (u : B) : u ∈ I ↔ u.1 ∈ TauCeti.positiveNilradical H b := by
    change u ∈ I ↔ u.1 ∈ (TauCeti.positiveNilradical H b).toSubmodule
    rw [← derivedSeries_borelSubalgebra_eq_positiveNilradical]
    exact ⟨fun hu => ⟨u,hu,rfl⟩, fun ⟨v,hv,he⟩ => (Subtype.ext he : v = u) ▸ hv⟩
  let K := A.comap B.incl
  have hKB : A.toSubmodule ≤ B.toSubmodule := hA ▸ le_sup_left
  have hs : K.toSubmodule ⊔ I.toSubmodule = ⊤ := by
    apply top_unique
    intro u _
    have hu : u.1 ∈ A.toSubmodule ⊔ (TauCeti.positiveNilradical H b).toSubmodule := hA.symm ▸ u.2
    obtain ⟨a,ha,n,hn,he⟩ := Submodule.mem_sup.mp hu
    let a' : B := ⟨a,hKB ha⟩
    let n' : B := ⟨n,TauCeti.positiveNilradical_le_borelSubalgebra H b hn⟩
    exact Submodule.mem_sup.mpr ⟨a',ha,n',(hI n').mpr hn,Subtype.ext he⟩
  have hc : (finrank F L : Cardinal) ≤ Cardinal.mk F :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  obtain ⟨⟨t,ht⟩,_⟩ := ((theorem_15_3 hc).1 H).mp inferInstance
  have htH : t ∈ H := ht.symm ▸ self_mem_engel F t
  let s : B := ⟨t,TauCeti.le_borelSubalgebra H b htH⟩
  have hinj : Function.Injective (toEnd F B I s) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hbr : ⁅t,u.1.1⁆ = 0 := congrArg (fun v : I => v.1.1) hu
    have huH : u.1.1 ∈ H := by
      rw [ht,mem_engel_iff]; exact ⟨1,by simpa using hbr⟩
    exact Subtype.ext (Subtype.ext ((TauCeti.disjoint_cartan_positiveNilradical H b).le_bot
      ⟨huH,(hI u.1).mp u.2⟩))
  have hsm : s ∈ K.toSubmodule ⊔ I.toSubmodule := hs.symm ▸ Submodule.mem_top
  obtain ⟨a,ha,n,hn,he⟩ := Submodule.mem_sup.mp hsm
  have hnI : -n ∈ I := I.neg_mem hn
  have hneg : IsNilpotent (toEnd F B I (-n)) := by
    obtain ⟨m,hm⟩ := (isNilpotent_ad_iff_mem_positiveNilradical H b (-n).2).mpr ((hI _).mp hnI)
    refine ⟨m, LinearMap.ext fun v => Subtype.ext (Subtype.ext ?_)⟩
    change (((((toEnd F B I (-n))^m) v : I) : B) : L) = 0
    rw [LieSubmodule.coe_toEnd_pow]
    change ((((ad F B (-n))^m) v.1 : B) : L) = 0
    rw [LieSubalgebra.coe_ad_pow, hm, LinearMap.zero_apply]
  have hD := injective_toEnd_add_of_nilpotent s (-n) hinj hneg
  have he' : s + -n = a := by rw [← he]; abel
  rw [he'] at hD
  have hIbr (u v : B) : ⁅u,v⁆ ∈ I :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v)
  obtain ⟨C,hC,hCK⟩ := exists_cartan_le_supplement I.toSubmodule K hs hIbr ha
    (fun u hu v hv huv => congrArg Subtype.val (hD (a₁ := ⟨u,hu⟩) (a₂ := ⟨v,hv⟩) (Subtype.ext huv)))
  refine ⟨C.map B.incl, isCartan_map_incl_of_contains_cartan B H inferInstance (TauCeti.le_borelSubalgebra H b) C hC, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact hCK hu

/-- **Exercise 16.8**, assuming the Borel conjugacy theorem (Theorem 16.4).
Any two Borel subalgebras of a semisimple algebra contain a common Cartan. -/
theorem exists_common_cartan_of_borel_conjugacy [LieAlgebra.IsKilling F L]
    (hconj : ∀ B B' : LieSubalgebra F L, IsBorelSubalgebra B → IsBorelSubalgebra B' →
      ∃ e : L ≃ₗ⁅F⁆ L, B.map e.toLieHom = B')
    (B B' : LieSubalgebra F L) (hB : IsBorelSubalgebra B) (hB' : IsBorelSubalgebra B') :
    ∃ T : LieSubalgebra F L, T.IsCartanSubalgebra ∧ T ≤ B ⊓ B' := by
  obtain ⟨t,ht⟩ := LieAlgebra.exists_isCartanSubalgebra_engel F L
  let H := engel F t
  have : H.IsCartanSubalgebra := ht
  obtain ⟨b⟩ := (IsKilling.rootSystem H).nonempty_base
  let S := TauCeti.borelSubalgebra H b
  have hS := isBorelSubalgebra_standard H b
  obtain ⟨e,he⟩ := hconj B S hB hS
  let S' := B'.map e.toLieHom
  have hS' := isBorelSubalgebra_map_equiv e hB'
  obtain ⟨f,hf⟩ := hconj S' S hS' hS
  have hr : S.map (LieEquiv.refl : L ≃ₗ⁅F⁆ L).toLieHom = S := by
    ext z; exact ⟨fun ⟨_,h,rfl⟩ => h, fun h => ⟨z,h,rfl⟩⟩
  have heq := sup_inf_eq_of_killingOrth
    (mem_killingOrth_of_map_eq_standardBorel H b (LieEquiv.refl : L ≃ₗ⁅F⁆ L) hr)
    (mem_killingOrth_of_map_eq_standardBorel H b f hf)
  have hsum : (S ⊓ S').toSubmodule ⊔ (TauCeti.positiveNilradical H b).toSubmodule = S.toSubmodule := by
    rw [positiveNilradical_eq_killingOrth, sup_comm]; exact heq.symm
  obtain ⟨T,hT,hTA⟩ := exists_cartan_of_sup_positiveNilradical H b _ hsum
  refine ⟨T.map e.symm.toLieHom,(isCartanSubalgebra_map_equiv e.symm T).mp hT,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hu := hTA hz
  have hb1 : z ∈ B.map e.toLieHom := he.symm ▸ hu.1
  obtain ⟨u,hu1,huz⟩ := hb1
  obtain ⟨v,hv,hvz⟩ := hu.2
  exact ⟨by simpa [← huz] using hu1, by simpa [← hvz] using hv⟩

/-- Given a common Cartan, every stable supplement to the nilpotent elements in the
intersection of the two Borels is that Cartan. -/
private lemma stable_complement_eq_cartan [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] (b : (IsKilling.rootSystem H).Base)
    (A : LieSubalgebra F L) (hHA : H ≤ A) (hAB : A ≤ TauCeti.borelSubalgebra H b)
    (U : Submodule F L)
    (hsup : U ⊔ (A.toSubmodule ⊓ (TauCeti.positiveNilradical H b).toSubmodule) = A.toSubmodule)
    (hdis : Disjoint U (A.toSubmodule ⊓ (TauCeti.positiveNilradical H b).toSubmodule))
    (hstab : ∀ t ∈ H, ∀ u ∈ U, ⁅t,u⁆ ∈ U) : U = H.toSubmodule := by
  let B := TauCeti.borelSubalgebra H b
  let N := TauCeti.positiveNilradical H b
  have hUA : U ≤ A.toSubmodule := hsup ▸ le_sup_left
  have hUH : U ≤ H.toSubmodule := by
    intro u hu
    rw [← (inferInstance : H.IsCartanSubalgebra).self_normalizing, LieSubalgebra.mem_toSubmodule,
      LieSubalgebra.mem_normalizer_iff']
    intro t ht
    have ht' : t ∈ B := TauCeti.le_borelSubalgebra H b ht
    have hu' : u ∈ B := hAB (hUA hu)
    have htn : ⁅t,u⁆ ∈ N.toSubmodule := by
      rw [← derivedSeries_borelSubalgebra_eq_positiveNilradical]
      exact ⟨⁅(⟨t,ht'⟩ : B), (⟨u,hu'⟩ : B)⁆,
        LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _), rfl⟩
    have hz : ⁅t,u⁆ = 0 := hdis.le_bot ⟨hstab t ht u hu, A.lie_mem (hHA ht) (hUA hu), htn⟩
    exact hz ▸ H.zero_mem
  refine le_antisymm hUH (fun t ht => ?_)
  have hm : t ∈ U ⊔ (A.toSubmodule ⊓ N.toSubmodule) := hsup.symm ▸ hHA ht
  obtain ⟨u,hu,n,hn,rfl⟩ := Submodule.mem_sup.mp hm
  have hnH : n ∈ H := by simpa using H.sub_mem ht (hUH hu)
  have hn0 : n = 0 := (TauCeti.disjoint_cartan_positiveNilradical H b).le_bot ⟨hnH,hn.2⟩
  simpa [hn0] using hu

/-- **Exercise 16.8 (a)–(e)** using only Winter's conjugacy conclusion as input. The
nilpotent elements of each Borel form its Killing orthogonal. Their complements in the
intersection, when stable under the common Cartan, equal that Cartan. -/
theorem exercise_16_8_of_borel_conjugacy [LieAlgebra.IsKilling F L]
    (hconj : ∀ B B' : LieSubalgebra F L, IsBorelSubalgebra B → IsBorelSubalgebra B' →
      ∃ e : L ≃ₗ⁅F⁆ L, B.map e.toLieHom = B')
    (B B' : LieSubalgebra F L) (hB : IsBorelSubalgebra B) (hB' : IsBorelSubalgebra B') :
    let N := killingOrth B.toSubmodule
    let N' := killingOrth B'.toSubmodule
    let A := B ⊓ B'
    (∀ x, x ∈ N ↔ x ∈ B ∧ IsNilpotent (ad F L x)) ∧
    (∀ x, x ∈ N' ↔ x ∈ B' ∧ IsNilpotent (ad F L x)) ∧
    B.toSubmodule = N ⊔ A.toSubmodule ∧
    (∀ s n : L, s+n ∈ A → (ad F L s).IsSemisimple → IsNilpotent (ad F L n) →
      ⁅s,n⁆ = 0 → s ∈ A ∧ n ∈ A) ∧
    ∃ T : LieSubalgebra F L, T.IsCartanSubalgebra ∧ T ≤ A ∧ B.toSubmodule = N ⊔ T.toSubmodule ∧
      ∀ U : Submodule F L, U ⊔ (A.toSubmodule ⊓ N) = A.toSubmodule →
        Disjoint U (A.toSubmodule ⊓ N) → (∀ t ∈ T, ∀ u ∈ U, ⁅t,u⁆ ∈ U) → U = T.toSubmodule := by
  obtain ⟨T,hT,hTA⟩ := exists_common_cartan_of_borel_conjugacy hconj B B' hB hB'
  obtain ⟨b, hb⟩ := isStandardBorel_of_le T B hB (hTA.trans inf_le_left)
  obtain ⟨b', hb'⟩ := isStandardBorel_of_le T B' hB' (hTA.trans inf_le_right)
  have hr (K : LieSubalgebra F L) : K.map (LieEquiv.refl : L ≃ₗ⁅F⁆ L).toLieHom = K := by
    ext z; exact ⟨fun ⟨_,h,rfl⟩ => h, fun h => ⟨z,h,rfl⟩⟩
  have hn := mem_killingOrth_of_map_eq_standardBorel T b LieEquiv.refl ((hr B).trans hb)
  have hn' := mem_killingOrth_of_map_eq_standardBorel T b' LieEquiv.refl ((hr B').trans hb')
  refine ⟨hn,hn',sup_inf_eq_of_killingOrth hn hn',fun _ _ => jordan_parts_mem_borel_inf hB hB',T,hT,hTA,?_,?_⟩
  · rw [hb,← positiveNilradical_eq_killingOrth,TauCeti.borelSubalgebra_toSubmodule,sup_comm]
  · intro U hsup hdis hstab
    have heq : killingOrth B.toSubmodule = (TauCeti.positiveNilradical T b).toSubmodule := by
      rw [hb, positiveNilradical_eq_killingOrth]
    rw [heq] at hsup hdis
    exact stable_complement_eq_cartan T b _ hTA (hb ▸ inf_le_left) U hsup hdis hstab

end HumphreysCh4
