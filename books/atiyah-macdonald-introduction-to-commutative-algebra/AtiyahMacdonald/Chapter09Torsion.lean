module

public import AtiyahMacdonald.Chapter09
public import Mathlib.Algebra.Module.DedekindDomain
public import Mathlib.Algebra.Module.PID
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.Finiteness

/-!
# Exercise 9.6 · Finitely generated torsion modules over a Dedekind domain

Let `p ≠ 0` be prime. Elements outside `p` are units modulo every `pᵐ`, so
`A/pᵐ ≅ A_p/mᵐ` and a module killed by `pᵉ` equals its localization at `p`.
Over the discrete valuation ring `A_p` the structure theorem for principal
ideal domains applies. Together with Mathlib's decomposition into primary
components this gives existence. For uniqueness, `ℓ((A/pᵏ) ⊗ M)` equals
`Σ min(k, nᵢ)` over the summands `A/pᵢ^nᵢ` with `pᵢ = p`. These numbers
determine the multiset of pairs `(pᵢ, nᵢ)`.
-/

@[expose] public section

namespace AtiyahMacdonald.Chapter09.Exercises

open IsLocalRing TensorProduct

universe u

variable {A : Type u} [CommRing A] [IsDedekindDomain A]

/-- The multiset `s` of pairs `(pᵢ, nᵢ)` describes an isomorphism `M ≅ ⊕ᵢ A/pᵢ^nᵢ`, written
as a finite product, where every `pᵢ` is a nonzero prime and every `nᵢ` is nonzero. Without
`nᵢ ≠ 0` uniqueness fails, since `A/p⁰ = 0` could be added freely. -/
def PrimePowerDecomposition (M : Type*) [AddCommGroup M] [Module A M]
    (s : Multiset (Ideal A × ℕ)) : Prop :=
  ∃ (k : ℕ) (f : Fin k → Ideal A × ℕ), (∀ i, (f i).1 ≠ ⊥ ∧ (f i).1.IsPrime ∧ (f i).2 ≠ 0) ∧
    Finset.univ.val.map f = s ∧ Nonempty (M ≃ₗ[A] Π i, A ⧸ (f i).1 ^ (f i).2)

omit [IsDedekindDomain A] in
theorem PrimePowerDecomposition.congr {M M' : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] {s : Multiset (Ideal A × ℕ)}
    (h : PrimePowerDecomposition M s) (e : M ≃ₗ[A] M') : PrimePowerDecomposition M' s := by
  obtain ⟨k, f, hf, hs, ⟨g⟩⟩ := h
  exact ⟨k, f, hf, hs, ⟨e.symm ≪≫ₗ g⟩⟩

namespace Decomp

section Local

variable {p : Ideal A} [p.IsPrime] (hp : p ≠ ⊥)

local notation "Aₚ" => Localization.AtPrime p

omit [IsDedekindDomain A] in
theorem map_pow_eq (m : ℕ) : (p ^ m).map (algebraMap A Aₚ) = maximalIdeal Aₚ ^ m := by
  rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal]

include hp

/-- An element outside `p` is a unit modulo every power of `p`. -/
theorem exists_mul_sub_one_mem {s : A} (hs : s ∉ p) (m : ℕ) : ∃ t, s * t - 1 ∈ p ^ m := by
  obtain ⟨y, c, hc, hyc⟩ := (Ideal.IsPrime.isMaximal ‹_› hp).exists_inv hs
  refine ⟨y * ∑ j ∈ Finset.range m, c ^ j, ?_⟩
  have : s * (y * ∑ j ∈ Finset.range m, c ^ j) - 1 = -c ^ m := by
    rw [← mul_assoc, mul_comm s y, eq_sub_of_add_eq hyc, mul_comm, geom_sum_mul_neg]
    ring
  rw [this]
  exact neg_mem (Ideal.pow_mem_pow hc m)

/-- `A → A_p/mᵐ` is onto. -/
theorem quot_surjective (m : ℕ) :
    Function.Surjective (algebraMap A (Aₚ ⧸ maximalIdeal Aₚ ^ m)) := by
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
  obtain ⟨t, ht⟩ := exists_mul_sub_one_mem hp s.2 m
  refine ⟨a * t, ?_⟩
  rw [IsScalarTower.algebraMap_apply A Aₚ, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  have key : IsLocalization.mk' Aₚ (a * (s * t - 1)) s =
      algebraMap A Aₚ (a * t) - IsLocalization.mk' Aₚ a s := by
    rw [IsLocalization.mk'_eq_iff_eq_mul, sub_mul, IsLocalization.mk'_spec, ← map_mul, ← map_sub]
    congr 1
    ring
  rw [← key, IsLocalization.mk'_eq_mul_mk'_one, ← map_pow_eq]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ ht))

/-- The kernel of `A → A_p/mᵐ` is `pᵐ`. -/
theorem quot_ker (m : ℕ) : RingHom.ker (algebraMap A (Aₚ ⧸ maximalIdeal Aₚ ^ m)) = p ^ m := by
  rw [IsScalarTower.algebraMap_eq A Aₚ, Ideal.Quotient.algebraMap_eq, ← RingHom.comap_ker,
    Ideal.mk_ker, ← map_pow_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Ideal.map_top]
  have hmax : p.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hp
  refine IsLocalization.under_map_of_isPrimary_disjoint p.primeCompl Aₚ ?_ ?_
  · refine Ideal.isPrimary_of_isMaximal_radical ?_
    rwa [Ideal.radical_pow p hm.ne', hmax.isPrime.radical]
  · exact Set.disjoint_left.mpr fun _ hx hm' ↦ hx (Ideal.pow_le_self hm.ne' hm')

/-- `A/pᵐ ≅ A_p/mᵐ`. -/
noncomputable def quotPowEquiv (m : ℕ) : (A ⧸ p ^ m) ≃ₐ[A] (Aₚ ⧸ maximalIdeal Aₚ ^ m) :=
  (Ideal.quotientEquivAlgOfEq A (quot_ker hp m).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A _) (quot_surjective hp m))

/-- `ℓ(A/pᵐ) = m`. -/
theorem length_quot_pow (m : ℕ) : Module.length A (A ⧸ p ^ m) = m := by
  have : IsDiscreteValuationRing Aₚ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp Aₚ
  rw [(quotPowEquiv hp m).toLinearEquiv.length_eq,
    Module.length_eq_of_surjective (quot_surjective hp m),
    ← Module.length_eq_of_surjective (S := Aₚ) Ideal.Quotient.mk_surjective,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

/-- Elements outside `p` act invertibly on a module killed by `pᵉ`. -/
theorem isUnit_algebraMap_end {N : Type*} [AddCommGroup N] [Module A N] {e : ℕ}
    (hN : Module.IsTorsionBySet A N (p ^ e : Ideal A)) (s : p.primeCompl) :
    IsUnit (algebraMap A (Module.End A N) s) := by
  obtain ⟨t, ht⟩ := exists_mul_sub_one_mem hp s.2 e
  have h : algebraMap A (Module.End A N) (s * t) = 1 := by
    ext x
    have : (s * t - 1 : A) • x = 0 := hN (a := ⟨_, ht⟩)
    rw [sub_smul, one_smul, sub_eq_zero] at this
    rw [Module.algebraMap_end_apply, one_apply_eq_self]
    exact this
  refine ⟨⟨_, algebraMap A (Module.End A N) t, ?_, ?_⟩, rfl⟩
  · rw [← map_mul, h]
  · rw [← map_mul, mul_comm, h]

/-- A finite module killed by `pᵉ` is a product of modules `A/pⁿ`. -/
theorem exists_equiv_pi_of_torsionBy {N : Type*} [AddCommGroup N] [Module A N] [Module.Finite A N]
    {e : ℕ} (hN : Module.IsTorsionBySet A N (p ^ e : Ideal A)) :
    ∃ (ι : Type u) (_ : Fintype ι) (n : ι → ℕ), Nonempty (N ≃ₗ[A] Π i, A ⧸ p ^ n i) := by
  have : IsDiscreteValuationRing Aₚ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp Aₚ
  have : IsLocalizedModule p.primeCompl (LinearMap.id : N →ₗ[A] N) :=
    { map_units := isUnit_algebraMap_end hp hN
      surj m := ⟨(m, 1), one_smul _ _⟩
      exists_of_eq h := ⟨1, congrArg _ h⟩ }
  let L := LocalizedModule p.primeCompl N
  have eL : L ≃ₗ[A] N := IsLocalizedModule.iso p.primeCompl LinearMap.id
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (pow_ne_zero e hp)
  have hL : Module.IsTorsion Aₚ L := by
    intro y
    refine ⟨⟨algebraMap A Aₚ a, mem_nonZeroDivisors_of_ne_zero ?_⟩, ?_⟩
    · exact (map_ne_zero_iff _ (IsLocalization.injective Aₚ p.primeCompl_le_nonZeroDivisors)).mpr
        ha0
    · change algebraMap A Aₚ a • y = 0
      rw [algebraMap_smul]
      apply eL.injective
      rw [map_smul, map_zero]
      exact hN (a := ⟨a, ha⟩)
  obtain ⟨ι, _, q, hq, n, ⟨f⟩⟩ := Module.equiv_directSum_of_isTorsion hL
  refine ⟨ι, inferInstance, n, ⟨eL.symm ≪≫ₗ
    ((f ≪≫ₗ DirectSum.linearEquivFunOnFintype Aₚ ι _).restrictScalars A) ≪≫ₗ
    LinearEquiv.piCongrRight fun i ↦ ?_⟩⟩
  have hspan : (Aₚ ∙ q i ^ n i) = maximalIdeal Aₚ ^ n i := by
    rw [(hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  exact (Submodule.quotEquivOfEq _ _ hspan).restrictScalars A ≪≫ₗ
    (quotPowEquiv hp (n i)).symm.toLinearEquiv

end Local

section Existence

variable {M : Type*} [AddCommGroup M] [Module A M]

omit [IsDedekindDomain A] in
/-- Decompositions of finitely many modules combine into one of their product. -/
theorem exists_pi {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, AddCommGroup (N i)]
    [∀ i, Module A (N i)] (h : ∀ i, ∃ s : Multiset (Ideal A × ℕ), PrimePowerDecomposition (N i) s) :
    ∃ s : Multiset (Ideal A × ℕ), PrimePowerDecomposition (Π i, N i) s := by
  choose s k f hf _ e using h
  let σ := Fintype.equivFin (Σ i, Fin (k i))
  refine ⟨_, _, fun y ↦ f (σ.symm y).1 (σ.symm y).2, fun y ↦ hf _ _, rfl, ⟨?_⟩⟩
  exact LinearEquiv.piCongrRight (fun i ↦ (e i).some) ≪≫ₗ
    (LinearEquiv.piCurry A fun i j ↦ A ⧸ (f i j).1 ^ (f i j).2).symm ≪≫ₗ
    (LinearEquiv.piCongrLeft A (fun x : Σ i, Fin (k i) ↦ A ⧸ (f x.1 x.2).1 ^ (f x.1 x.2).2)
      σ.symm).symm

omit [IsDedekindDomain A] in
theorem exists_quot {p : Ideal A} (hp : p ≠ ⊥) [p.IsPrime] (n : ℕ) :
    ∃ s : Multiset (Ideal A × ℕ), PrimePowerDecomposition (A ⧸ p ^ n) s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (A ⧸ p ^ 0) := Submodule.Quotient.subsingleton_iff.mpr (by simp)
    exact ⟨_, 0, fun i ↦ i.elim0, fun i ↦ i.elim0, rfl, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  · exact ⟨_, 1, fun _ ↦ (p, n), fun _ ↦ ⟨hp, ‹_›, hn.ne'⟩, rfl,
      ⟨(LinearEquiv.funUnique (Fin 1) A (A ⧸ p ^ n)).symm⟩⟩

theorem exists_of_torsionBy {p : Ideal A} (hp : p ≠ ⊥) [p.IsPrime] [Module.Finite A M] {e : ℕ}
    (hM : Module.IsTorsionBySet A M (p ^ e : Ideal A)) :
    ∃ s : Multiset (Ideal A × ℕ), PrimePowerDecomposition M s := by
  obtain ⟨ι, _, n, ⟨f⟩⟩ := exists_equiv_pi_of_torsionBy hp hM
  obtain ⟨s, hs⟩ := exists_pi fun i ↦ exists_quot hp (n i)
  exact ⟨s, hs.congr f.symm⟩

theorem exists_decomposition [Module.Finite A M] (hM : Module.IsTorsion A M) :
    ∃ s : Multiset (Ideal A × ℕ), PrimePowerDecomposition M s := by
  classical
  obtain ⟨P, _, hP, e, h⟩ := Submodule.exists_isInternal_prime_power_torsion hM
  let N := fun p : P ↦ Submodule.torsionBySet A M (p ^ e p : Ideal A)
  have hN (p : P) : ∃ s : Multiset (Ideal A × ℕ), PrimePowerDecomposition (N p) s := by
    have : (p : Ideal A).IsPrime := Ideal.isPrime_of_prime (hP p p.2)
    exact exists_of_torsionBy (hP p p.2).ne_zero (Submodule.torsionBySet_isTorsionBySet _)
  obtain ⟨s, hs⟩ := exists_pi hN
  exact ⟨s, hs.congr ((DirectSum.linearEquivFunOnFintype A P fun p ↦ N p).symm ≪≫ₗ
    LinearEquiv.ofBijective (DirectSum.coeLinearMap N) h)⟩

end Existence

section Counting

variable {α : Type*} [DecidableEq α]

/-- `Σ min(n, m)` over the pairs `(a, n)` of `s`. -/
def minSum (s : Multiset (α × ℕ)) (a : α) (m : ℕ) : ℕ :=
  (s.map fun x ↦ if x.1 = a then min x.2 m else 0).sum

/-- The number of pairs `(a, n)` of `s` with `m ≤ n`. -/
def upperCount (s : Multiset (α × ℕ)) (a : α) (m : ℕ) : ℕ :=
  s.countP fun x ↦ x.1 = a ∧ m ≤ x.2

theorem minSum_succ (s : Multiset (α × ℕ)) (a : α) (m : ℕ) :
    minSum s a (m + 1) = minSum s a m + upperCount s a (m + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp [minSum, upperCount]
  | cons x s ih =>
    obtain ⟨b, n⟩ := x
    simp only [minSum, upperCount, Multiset.map_cons, Multiset.sum_cons,
      Multiset.countP_cons] at ih ⊢
    rw [ih]
    by_cases hb : b = a
    · simp only [hb, true_and, ite_true, min_def]
      split_ifs <;> omega
    · simp [hb]

theorem upperCount_eq (s : Multiset (α × ℕ)) (a : α) (m : ℕ) :
    upperCount s a m = s.count (a, m) + upperCount s a (m + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp [upperCount]
  | cons x s ih =>
    obtain ⟨b, n⟩ := x
    simp only [upperCount, Multiset.countP_cons, Multiset.count_cons] at ih ⊢
    rw [ih]
    by_cases hb : b = a
    · simp only [hb, true_and, Prod.mk.injEq]
      split_ifs <;> omega
    · simp [hb, Ne.symm hb]

theorem minSum_eq_zero {s : Multiset (α × ℕ)} {a : α} (h : ∀ x ∈ s, x.1 ≠ a) (m : ℕ) :
    minSum s a m = 0 :=
  Multiset.sum_eq_zero fun _ hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    simp [h x hx]

/-- The numbers `Σ min(n, m)` determine a multiset of pairs with nonzero second entries. -/
theorem eq_of_minSum {s t : Multiset (α × ℕ)} (hs : ∀ x ∈ s, x.2 ≠ 0) (ht : ∀ x ∈ t, x.2 ≠ 0)
    (h : ∀ a m, minSum s a m = minSum t a m) : s = t := by
  ext ⟨a, m⟩
  rcases m with _ | m
  · rw [Multiset.count_eq_zero.mpr fun hx ↦ hs _ hx rfl,
      Multiset.count_eq_zero.mpr fun hx ↦ ht _ hx rfl]
  have := minSum_succ s a m
  have := minSum_succ s a (m + 1)
  have := upperCount_eq s a (m + 1)
  have := minSum_succ t a m
  have := minSum_succ t a (m + 1)
  have := upperCount_eq t a (m + 1)
  have := h a m
  have := h a (m + 1)
  have := h a (m + 1 + 1)
  omega

end Counting

section Invariant

/-- The invariant `ℓ((A/pᵐ) ⊗ M)`. -/
noncomputable def tau (p : Ideal A) (m : ℕ) (M : Type*) [AddCommGroup M] [Module A M] : ℕ∞ :=
  Module.length A ((A ⧸ p ^ m) ⊗[A] M)

variable {p : Ideal A} {m : ℕ}

omit [IsDedekindDomain A] in
theorem tau_congr {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (e : M ≃ₗ[A] M') : tau p m M = tau p m M' :=
  (e.lTensor (A ⧸ p ^ m)).length_eq

omit [IsDedekindDomain A] in
theorem tau_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → Type*) [∀ i, AddCommGroup (N i)]
    [∀ i, Module A (N i)] : tau p m (Π i, N i) = ∑ i, tau p m (N i) := by
  rw [tau, (TensorProduct.piRight A A (A ⧸ p ^ m) N).length_eq, Module.length_pi_of_fintype]
  rfl

theorem tau_quot (hp : p ≠ ⊥) [p.IsPrime] {q : Ideal A} (hq : q ≠ ⊥) [q.IsPrime] (n : ℕ) :
    tau p m (A ⧸ q ^ n) = if q = p then ((min n m : ℕ) : ℕ∞) else 0 := by
  have hmap : (p ^ m • ⊤ : Submodule A (A ⧸ q ^ n)) = Submodule.map (q ^ n).mkQ (p ^ m) := by
    rw [← Submodule.range_mkQ (q ^ n), LinearMap.range_eq_map, ← Submodule.map_smul'',
      Ideal.smul_eq_mul, Ideal.mul_top]
  rw [tau, (TensorProduct.quotTensorEquivQuotSMul (A ⧸ q ^ n) (p ^ m) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hmap ≪≫ₗ
    Submodule.quotientQuotientEquivQuotientSup _ _).length_eq]
  split_ifs with h
  · subst h
    rcases le_total n m with h | h
    · rw [sup_eq_left.mpr (Ideal.pow_le_pow_right h), min_eq_left h, length_quot_pow hq]
    · rw [sup_eq_right.mpr (Ideal.pow_le_pow_right h), min_eq_right h, length_quot_pow hq]
  · have : q ^ n ⊔ p ^ m = ⊤ := Ideal.pow_sup_pow_eq_top
      ((Ideal.IsPrime.isMaximal ‹_› hq).coprime_of_ne (Ideal.IsPrime.isMaximal ‹_› hp) h)
    rw [this]
    exact Module.length_eq_zero_iff.mpr (Submodule.Quotient.subsingleton_iff.mpr rfl)

theorem tau_eq_minSum (hp : p ≠ ⊥) [p.IsPrime] {k : ℕ} (f : Fin k → Ideal A × ℕ)
    (hf : ∀ i, (f i).1 ≠ ⊥ ∧ (f i).1.IsPrime ∧ (f i).2 ≠ 0) :
    tau p m (Π i, A ⧸ (f i).1 ^ (f i).2) = minSum (Finset.univ.val.map f) p m := by
  classical
  rw [tau_pi, minSum, Multiset.map_map, ← Finset.sum_eq_multiset_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := (hf i).2.1
  rw [tau_quot hp (hf i).1, Function.comp_apply]
  split_ifs <;> simp

end Invariant

end Decomp

open Decomp in
/-- Two decompositions of one module list the same pairs `(pᵢ, nᵢ)`. -/
theorem PrimePowerDecomposition.unique {M : Type*} [AddCommGroup M] [Module A M]
    {s t : Multiset (Ideal A × ℕ)} (hs : PrimePowerDecomposition M s)
    (ht : PrimePowerDecomposition M t) : s = t := by
  classical
  obtain ⟨k, f, hf, rfl, ⟨e⟩⟩ := hs
  obtain ⟨k', f', hf', rfl, ⟨e'⟩⟩ := ht
  have mem {k : ℕ} {f : Fin k → Ideal A × ℕ} {x : Ideal A × ℕ} (hx : x ∈ Finset.univ.val.map f) :
      ∃ i, f i = x := by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact ⟨i, rfl⟩
  refine eq_of_minSum (fun x hx ↦ ?_) (fun x hx ↦ ?_) fun a m ↦ ?_
  · obtain ⟨i, rfl⟩ := mem hx
    exact (hf i).2.2
  · obtain ⟨i, rfl⟩ := mem hx
    exact (hf' i).2.2
  by_cases ha : a ≠ ⊥ ∧ a.IsPrime
  · have := ha.2
    have h := (tau_congr (p := a) (m := m) e).symm.trans (tau_congr e')
    rwa [tau_eq_minSum ha.1 f hf, tau_eq_minSum ha.1 f' hf', Nat.cast_inj] at h
  · have h {k : ℕ} {f : Fin k → Ideal A × ℕ}
        (hf : ∀ i, (f i).1 ≠ ⊥ ∧ (f i).1.IsPrime ∧ (f i).2 ≠ 0) :
        ∀ x ∈ Finset.univ.val.map f, x.1 ≠ a := by
      intro x hx hxa
      obtain ⟨i, rfl⟩ := mem hx
      exact ha (hxa ▸ ⟨(hf i).1, (hf i).2.1⟩)
    rw [minSum_eq_zero (h hf), minSum_eq_zero (h hf')]

/-- Exercise 6. A finitely generated torsion module over a Dedekind domain is isomorphic to a
finite direct sum of modules `A/pᵢ^nᵢ`, with `pᵢ` nonzero primes and `nᵢ ≥ 1`, and the pairs
`(pᵢ, nᵢ)` are unique up to order. -/
theorem torsionDecomposition (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hM : Module.IsTorsion A M) :
    ∃! s : Multiset (Ideal A × ℕ), PrimePowerDecomposition M s := by
  obtain ⟨s, hs⟩ := Decomp.exists_decomposition hM
  exact ⟨s, hs, fun t ht ↦ ht.unique hs⟩

end AtiyahMacdonald.Chapter09.Exercises
