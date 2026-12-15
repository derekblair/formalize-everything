module

public import Mathlib.RingTheory.FractionalIdeal.Inverse
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Tactic.TFAE

public section

namespace AtiyahMacdonald.Chapter09

open scoped nonZeroDivisors

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

omit [IsDomain A] [IsFractionRing A K] in
/-- Realize the extension inside the same field, restricting scalars back to A. -/
def localize (p : Ideal A) [p.IsPrime] (M : Submodule A K) : Submodule A K where
  carrier := {x | ∃ s : p.primeCompl, s.val • x ∈ M}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s * t, ?_⟩
    rw [smul_add, Submonoid.coe_mul]
    apply M.add_mem
    · rw [mul_comm, mul_smul]; exact M.smul_mem _ hs
    · rw [mul_smul]; exact M.smul_mem _ ht
  smul_mem' := by
    rintro a x ⟨s, hs⟩
    exact ⟨s, by rw [smul_comm]; exact M.smul_mem a hs⟩

variable (p : Ideal A) [p.IsPrime] (M N : Submodule A K)

omit [IsDomain A] [IsFractionRing A K] in
private theorem intoLocal : M ≤ localize p M :=
  fun _ hx ↦ ⟨1, by simpa using hx⟩

omit [IsDomain A] [IsFractionRing A K] in
private theorem localMul : localize p M * localize p N ≤ localize p (M * N) := by
  apply Submodule.mul_le.mpr
  rintro x ⟨s, hs⟩ y ⟨t, ht⟩
  refine ⟨s * t, ?_⟩
  rw [Submonoid.coe_mul, mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
  exact Submodule.mul_mem_mul hs ht

omit [IsDomain A] [IsFractionRing A K] in
/-- The local unit ideal acts on every extended module. -/
private theorem stable : localize p (1 : Submodule A K) * localize p M ≤ localize p M := by
  simpa using localMul p (1 : Submodule A K) M

/-- The inverse is represented by an extended submodule. A product equal to
the local ring automatically bounds its factors by principal fractions. -/
def locallyInvertible (p : Ideal A) [p.IsPrime] (M : Submodule A K) : Prop :=
  ∃ N : Submodule A K, localize p M * localize p N = localize p 1

omit [IsDomain A] [IsFractionRing A K] in
private theorem clear (y : K) (fg : M.FG)
    (h : ∀ x ∈ M, y * x ∈ localize p (1 : Submodule A K)) :
    ∃ s : p.primeCompl, ∀ x ∈ M, (s.val • y) * x ∈ (1 : Submodule A K) := by
  induction M, fg using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨s, hs⟩ := h x (Submodule.mem_span_singleton_self x)
    refine ⟨s, fun z hz ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ _ hs
  | sup U V _ _ hu hv =>
    obtain ⟨s, hs⟩ := hu fun x hx ↦ h x (Submodule.mem_sup_left hx)
    obtain ⟨t, ht⟩ := hv fun x hx ↦ h x (Submodule.mem_sup_right hx)
    refine ⟨s * t, fun x hx ↦ ?_⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    rw [mul_add, Submonoid.coe_mul]
    apply Submodule.add_mem
    · rw [mul_comm s.val, mul_smul, smul_mul_assoc]
      exact Submodule.smul_mem _ _ (hs u hu)
    · rw [mul_smul, smul_mul_assoc]
      exact Submodule.smul_mem _ _ (ht v hv)

variable (I : FractionalIdeal A⁰ K)

omit [IsDomain A] [IsFractionRing A K] in
private theorem extendUnit (h : IsUnit I) : locallyInvertible p (I : Submodule A K) := by
  obtain ⟨J, he⟩ := isUnit_iff_exists_inv.mp h
  have eq : (I : Submodule A K) * (J : Submodule A K) = 1 := by
    rw [← FractionalIdeal.coe_mul, he, FractionalIdeal.coe_one]
  refine ⟨J, le_antisymm (by simpa only [eq] using localMul p (I : Submodule A K) J) ?_⟩
  have hl : (1 : Submodule A K) ≤ localize p I * localize p J := by
    rw [← eq]
    exact Submodule.mul_le.mpr fun _ hx _ hy ↦
      Submodule.mul_mem_mul (intoLocal p _ hx) (intoLocal p _ hy)
  calc
    localize p (1 : Submodule A K) = localize p 1 * 1 := (mul_one _).symm
    _ ≤ localize p 1 * (localize p I * localize p J) :=
      Submodule.mul_le.mpr fun _ hx _ hy ↦ Submodule.mul_mem_mul hx (hl hy)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact Submodule.mul_le.mpr fun _ hx _ hy ↦ Submodule.mul_mem_mul (stable p _ hx) hy

private theorem localInverse (fg : (I : Submodule A K).FG)
    (h : locallyInvertible p (I : Submodule A K)) :
    (1 : K) ∈ localize p ((I * I⁻¹ : FractionalIdeal A⁰ K) : Submodule A K) := by
  obtain ⟨N, he⟩ := h
  have one : (1 : K) ∈ localize p I * localize p N :=
    he.symm ▸ intoLocal p _ (Submodule.one_le.mp le_rfl)
  have hi : I ≠ 0 := by
    rintro rfl
    have hz : localize p (⊥ : Submodule A K) = ⊥ := by
      apply bot_unique
      rintro x ⟨s, hs⟩
      exact (smul_eq_zero.mp hs).resolve_left (p.primeCompl_le_nonZeroDivisors s.prop
        |> nonZeroDivisors.ne_zero)
    simp [FractionalIdeal.coe_zero, hz] at one
  have hn : localize p N ≤ localize p (I⁻¹ : FractionalIdeal A⁰ K) := by
    intro y hy
    obtain ⟨s, hs⟩ := clear p (I : Submodule A K) y fg fun x hx ↦ by
      rw [← he, mul_comm y x]
      exact Submodule.mul_mem_mul (intoLocal p _ hx) hy
    exact ⟨s, (FractionalIdeal.mem_inv_iff hi).mpr fun x hx ↦ by
      rw [← FractionalIdeal.coe_one (S := A⁰)] at hs
      exact hs x hx⟩
  rw [FractionalIdeal.coe_mul]
  apply localMul p
  have sub : localize p I * localize p N ≤ localize p I * localize p (I⁻¹ : FractionalIdeal A⁰ K) :=
    Submodule.mul_le.mpr fun _ hx _ hy ↦ Submodule.mul_mem_mul hx (hn hy)
  exact sub one

/-- 9.6 -/
theorem invertibilityCriteria : List.TFAE [IsUnit I,
    (I : Submodule A K).FG ∧ ∀ p : Ideal A, ∀ _ : p.IsPrime,
      locallyInvertible p (I : Submodule A K),
    (I : Submodule A K).FG ∧ ∀ p : Ideal A, ∀ _ : p.IsMaximal,
      locallyInvertible p (I : Submodule A K)] := by
  tfae_have 1 → 2 := fun h ↦ ⟨I.fg_of_isUnit h, fun p _ ↦ extendUnit p I h⟩
  tfae_have 2 → 3 := fun h ↦ ⟨h.1, fun p hp ↦ h.2 p hp.isPrime⟩
  tfae_have 3 → 1
  | ⟨fg, h⟩ => by
    apply (FractionalIdeal.mul_inv_cancel_iff_isUnit K).mp
    apply le_antisymm
    · by_cases hi : I = 0
      · simp [hi]
      apply FractionalIdeal.mul_le.mpr
      intro x hx y hy
      rw [mul_comm]
      exact (FractionalIdeal.mem_inv_iff hi).mp hy x hx
    apply FractionalIdeal.one_le.mpr
    let J : Ideal A := (I * I⁻¹ : FractionalIdeal A⁰ K).val.comap
      (LinearMap.toSpanSingleton A K 1)
    suffices J = ⊤ by
      have hj : (1 : A) • (1 : K) ∈ (I * I⁻¹ : FractionalIdeal A⁰ K) :=
        J.eq_top_iff_one.mp this
      simpa using hj
    by_contra hn
    obtain ⟨p, hp, hle⟩ := J.exists_le_maximal hn
    obtain ⟨s, hs⟩ := localInverse p I fg (h p hp)
    exact s.prop (hle hs)
  tfae_finish

end AtiyahMacdonald.Chapter09
