module
public import AtiyahMacdonald.Completions
public import AtiyahMacdonald.Chapter04Symbolic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public section

namespace AtiyahMacdonald.Completions
open AdicCompletion
variable {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
local notation "S" => AdicCompletion I R
local notation "ι" => algebraMap R S
local notation "J" => I.map ι

theorem powerKer (n : ℕ) : ((J ^ n : Ideal S).restrictScalars R) = (eval I R n).ker := by
  rw [← Ideal.map_pow, ← Ideal.smul_top_eq_map, pow_smul_top_eq_ker_eval I.fg_of_isNoetherianRing]

theorem reflectPower (n : ℕ) (x : R) : ι x ∈ J ^ n ↔ x ∈ I ^ n := by
  rw [← Submodule.restrictScalars_mem R, powerKer, LinearMap.mem_ker]
  change (I ^ n • ⊤ : Ideal R).mkQ x = 0 ↔ _
  rw [show (I ^ n • ⊤ : Ideal R) = I ^ n from Ideal.mul_top _, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem densePower (n : ℕ) (y : S) : ∃ x : R, y - ι x ∈ J ^ n := by
  obtain ⟨x, hx⟩ := (I ^ n • ⊤ : Ideal R).mkQ_surjective (eval I R n y)
  refine ⟨x, ?_⟩
  rw [← Submodule.restrictScalars_mem R, powerKer, LinearMap.mem_ker, _root_.map_sub, sub_eq_zero]
  exact hx.symm

theorem proposition10_15 (n : ℕ) :
    Function.Bijective (ofTensorProduct I I) ∧
    Function.Injective (map I (I ^ n).subtype) ∧
    (map I (I ^ n).subtype).range = J ^ n ∧
    (∀ x : R, ι x ∈ J ^ (n+1) ↔ x ∈ I ^ (n+1)) ∧
    (∀ y ∈ J ^ n, ∃ x ∈ I ^ n, y - ι x ∈ J ^ (n+1)) ∧
    J ≤ Ring.jacobson S := by
  have := isAdicComplete_self I I.fg_of_isNoetherianRing
  refine ⟨ofTensorProduct_bijective_of_finite_of_isNoetherian _ _,
    map_injective I (I ^ n).subtype_injective, ?_, reflectPower I _, ?_, IsAdicComplete.le_jacobson _⟩
  · have h := restrictScalars_range_ofPowSMul_eq_ker_eval (M := R) (n := n) I
    rw [← powerKer] at h
    unfold ofPowSMul at h
    rw [show (I ^ n • ⊤ : Ideal R) = I ^ n from Ideal.mul_top _] at h
    exact SetLike.ext fun x => SetLike.ext_iff.mp h x
  · intro y hy
    obtain ⟨x, hx⟩ := densePower I (n+1) y
    refine ⟨x, (reflectPower I n x).mp ?_, hx⟩
    simpa using (J ^ n : Ideal S).sub_mem hy (Ideal.pow_le_pow_right (Nat.le_succ n) hx)

open Chapter04.Exercises in
theorem corollary10_21 (P : Ideal R) [P.IsPrime] :
    sInf {Q : Ideal R | Q.IsPrimary ∧ Q.radical = P} =
      RingHom.ker (algebraMap R (Localization.AtPrime P)) := by
  let f := algebraMap R (Localization.AtPrime P)
  have hm : (P.map f).IsMaximal := IsLocalization.AtPrime.isMaximal_map _ _
  ext x
  constructor
  · intro hx
    change f x = 0
    apply Ideal.mem_bot.mp
    rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (P.map f) hm.ne_top, Ideal.mem_iInf]
    intro n
    by_cases hn : n = 0
    · simp [hn]
    rw [← Ideal.map_pow]
    exact (sInf_le (show sat P.primeCompl (P ^ n) ∈ _ from symbolicPrimary P hn) :
      sInf {Q : Ideal R | Q.IsPrimary ∧ Q.radical = P} ≤ _) hx
  · intro hx
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) x).mp hx
    apply Ideal.mem_sInf.mpr
    rintro Q ⟨hq, he⟩
    exact ((Ideal.isPrimary_iff.mp hq).2 (show x * s.val ∈ Q by rw [mul_comm, hs]; exact Q.zero_mem)).resolve_right
      (by rw [he]; exact s.property)

theorem exercise10_7 : Module.FaithfullyFlat R S ↔ I ≤ Ring.jacobson R := by
  have := isAdicComplete_self I I.fg_of_isNoetherianRing
  constructor
  · intro h
    rw [← Ideal.jacobson_bot]
    apply le_sInf
    rintro m ⟨_, hm⟩
    have hn := h.submodule_ne_top hm
    rw [Ideal.smul_top_eq_map] at hn
    obtain ⟨q, hq, hle⟩ := (m.map ι).exists_le_maximal (fun e => hn (by rw [e]; rfl))
    have e := hm.eq_of_le (Ideal.comap_ne_top _ hq.ne_top) (Ideal.map_le_iff_le_comap.mp hle)
    rw [e]
    exact Ideal.map_le_iff_le_comap.mp ((IsAdicComplete.le_jacobson J).trans
      (Ring.jacobson_le_of_isMaximal q))
  · intro h
    refine ⟨fun m hm => ?_⟩
    have hm' := isMaximal_map_of_le I m (h.trans (Ring.jacobson_le_of_isMaximal m))
      I.fg_of_isNoetherianRing
    rw [Ideal.smul_top_eq_map]
    exact fun e => hm'.ne_top (SetLike.ext fun x => SetLike.ext_iff.mp e x)

omit [IsNoetherianRing R] in
theorem exercise10_6 : I ≤ Ring.jacobson R ↔
    ∀ m : Ideal R, m.IsMaximal → @IsClosed R I.adicTopology (m : Set R) := by
  let := I.adicTopology
  constructor
  · intro h m hm
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨z, hz, ⟨w, hw, rfl⟩⟩ := (mem_closure_iff_nhds_basis (I.hasBasis_nhds_adic x)).mp hx 1 trivial
    rw [pow_one] at hw
    simpa using m.sub_mem hz (h.trans (Ring.jacobson_le_of_isMaximal m) hw)
  · intro h
    rw [← Ideal.jacobson_bot]
    apply le_sInf
    rintro m ⟨_, hm⟩
    by_contra hn
    have ht : I ⊔ m = ⊤ := by
      by_contra e
      exact hn ((hm.eq_of_le e le_sup_right) ▸ (show I ≤ I ⊔ m from le_sup_left))
    apply hm.ne_top
    apply top_unique
    intro x _
    apply (h m hm).closure_subset
    apply (mem_closure_iff_nhds_basis (I.hasBasis_nhds_adic x)).mpr
    intro n _
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp
      (show x ∈ I ^ n ⊔ m by rw [Ideal.pow_sup_eq_top ht]; exact Submodule.mem_top)
    exact ⟨z, hz, ⟨-y, (I ^ n : Ideal R).neg_mem hy, by rw [← he, add_comm y, add_neg_cancel_right]⟩⟩

end AtiyahMacdonald.Completions
