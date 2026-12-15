module

public import AtiyahMacdonald.Chapter04Exercises

public section

namespace AtiyahMacdonald.Chapter04.Exercises

open Ideal Submodule IsLocalization

variable {A : Type*} [CommRing A] {P : Ideal A}

/-- D(A) in Exercise 9, also called the weakly associated primes of A. -/
def weakPrimes (A : Type*) [CommRing A] : Set (Ideal A) :=
  {P | ∃ a : A, P ∈ ((⊥ : Ideal A).colon {a}).minimalPrimes}

private theorem witnessPrime {a : A} (ha : a ≠ 0) :
    ∃ P : Ideal A, P ∈ ((⊥ : Ideal A).colon {a}).minimalPrimes := by
  have h : (⊥ : Ideal A).colon {a} ≠ ⊤ := by
    intro e
    have h1 : (1 : A) ∈ (⊥ : Ideal A).colon {a} := by rw [e]; trivial
    exact ha (by simpa using mem_colon_singleton.mp h1)
  obtain ⟨⟨P, hp⟩⟩ := Ideal.nonempty_minimalPrimes h
  exact ⟨P, hp⟩

theorem exercise09zero (x : A) :
    (∃ a ≠ 0, x * a = 0) ↔ ∃ P ∈ weakPrimes A, x ∈ P := by
  constructor
  · rintro ⟨a, ha, e⟩
    obtain ⟨P, hp⟩ := witnessPrime ha
    exact ⟨P, ⟨a, hp⟩, hp.1.2 (mem_colon_singleton.mpr e)⟩
  · rintro ⟨P, ⟨a, hp⟩, hx⟩
    obtain ⟨y, hy, hxy⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hp hx
    exact ⟨y * a, fun e ↦ hy (mem_colon_singleton.mpr e),
      by rw [← mul_assoc]; exact mem_colon_singleton.mp hxy⟩

variable (S : Submonoid A)
local notation "L" => Localization S
local notation "ι" => algebraMap A L

private theorem annFraction (a : A) (s : S) :
    (⊥ : Ideal L).colon {mk' L a s} = ((⊥ : Ideal A).colon {a}).map ι := by
  ext z
  obtain ⟨b, t, rfl⟩ := exists_mk'_eq S z
  rw [mem_colon_singleton, smul_eq_mul, Submodule.mem_bot, ← mk'_mul, mk'_eq_zero_iff,
    mk'_mem_iff, algebraMap_mem_map_algebraMap_iff S]
  simp only [mem_colon_singleton, smul_eq_mul, Submodule.mem_bot, mul_assoc, Subtype.exists, exists_prop]

theorem exercise09local :
    weakPrimes L = Ideal.comap ι ⁻¹' weakPrimes A := by
  ext J
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨a, s, rfl⟩ := exists_mk'_eq S z
    rw [annFraction, minimalPrimes_map S] at hz
    exact ⟨a, hz⟩
  · rintro ⟨a, ha⟩
    refine ⟨mk' L a (1 : S), ?_⟩
    rw [annFraction, minimalPrimes_map S]
    exact ha

theorem exercise09associated {t : Finset (Ideal A)}
    (h : (⊥ : Ideal A).IsMinimalPrimaryDecomposition t) :
    weakPrimes A = (⊥ : Ideal A).associatedPrimes := by
  ext P
  constructor
  · rintro ⟨a, hp⟩
    have le := hp.1.2
    rw [← h.inf_eq, colon_finsetInf] at le
    obtain ⟨J, hj, hle⟩ := hp.1.1.inf_le'.mp le
    have ha : a ∉ J := by
      intro ha
      exact hp.1.1.ne_top (top_unique (((primaryColon (h.primary hj) a).1 ha).symm.le.trans hle))
    have er := ((primaryColon (h.primary hj) a).2.1 ha).2
    have eq : P = Ideal.radical J := by
      rw [← er]
      refine le_antisymm (hp.2 ⟨Ideal.isPrime_radical
        ((primaryColon (h.primary hj) a).2.1 ha).1, ?_⟩
        (hp.1.1.radical_le_iff.mpr hle)) (hp.1.1.radical_le_iff.mpr hle)
      exact fun x hx ↦ Ideal.le_radical (mem_colon_singleton.mpr
        (show x • a ∈ J by rw [show x • a = 0 from mem_colon_singleton.mp hx]; exact J.zero_mem))
    rw [← firstUniqueness h, eq]
    exact Set.mem_image_of_mem _ hj
  · rintro ⟨hp, a, rfl⟩
    exact ⟨a, ⟨hp, Ideal.le_radical⟩, fun J hj _ ↦ hj.1.radical_le_iff.mpr hj.2⟩

section Kernels

variable (P : Ideal A) [hp : P.IsPrime]

noncomputable abbrev primeKernel :=
  RingHom.ker (algebraMap A (Localization.AtPrime P))

theorem mem_primeKernel {x : A} :
    x ∈ primeKernel P ↔ ∃ s ∉ P, s * x = 0 := by
  have e : primeKernel P = sat P.primeCompl ⊥ := by
    unfold sat
    rw [Ideal.map_bot]
    rfl
  rw [e, mem_sat]
  rfl

theorem exercise10i : primeKernel P ≤ P := by
  intro x hx
  obtain ⟨s, hs, he⟩ := (mem_primeKernel P).mp hx
  exact (hp.mem_or_mem (show s * x ∈ P by rw [he]; exact P.zero_mem)).resolve_left hs

theorem exercise10ii : (primeKernel P).radical = P ↔ P ∈ _root_.minimalPrimes A := by
  constructor
  · intro e
    refine ⟨⟨hp, bot_le⟩, fun J hj hle ↦ ?_⟩
    apply e.ge.trans
    apply hj.1.radical_le_iff.mpr
    intro x hx
    obtain ⟨s, hs, he⟩ := (mem_primeKernel P).mp hx
    exact (hj.1.mem_or_mem (show s * x ∈ J by rw [he]; exact J.zero_mem)).resolve_left
      fun h ↦ hs (hle h)
  · intro h
    let f := algebraMap A (Localization.AtPrime P)
    change (Ideal.comap f ⊥).radical = P
    rw [← Ideal.comap_radical, ← Ideal.map_bot (f := f),
      IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes _ P ⊥ h]
    exact under_map_of_isPrime_disjoint P.primeCompl _ hp
      (Set.disjoint_left.mpr fun _ hs hx ↦ hs hx)

theorem exercise10iii (Q : Ideal A) [Q.IsPrime] (h : Q ≤ P) :
    primeKernel P ≤ primeKernel Q := by
  intro x hx
  obtain ⟨s, hs, he⟩ := (mem_primeKernel P).mp hx
  exact (mem_primeKernel Q).mpr ⟨s, fun hq ↦ hs (h hq), he⟩

theorem exercise11least (hm : P ∈ _root_.minimalPrimes A) :
    IsLeast {J : Ideal A | J.IsPrimary ∧ J.radical = P} (primeKernel P) := by
  have er := (exercise10ii P).mpr hm
  have prim : (⊥ : Ideal (Localization.AtPrime P)).IsPrimary := by
    have h := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
      (Localization.AtPrime P) P ⊥ hm
    rw [Ideal.map_bot] at h
    exact maximalRadical (h.symm ▸ IsLocalization.AtPrime.isMaximal_map P _)
  refine ⟨⟨prim.comap _, er⟩, ?_⟩
  rintro J ⟨hj, ej⟩ x hx
  obtain ⟨s, hs, he⟩ := (mem_primeKernel P).mp hx
  exact ((Ideal.isPrimary_iff.mp hj).2 (show x * s ∈ J by rw [mul_comm, he]; exact J.zero_mem)).resolve_right
    fun h ↦ hs (ej ▸ h)

end Kernels

/-- Intersection indexed by the indicated primes, allowing an empty spectrum. -/
noncomputable def kernelIntersection (D : Set (Ideal A)) :=
  ⨅ (P : Ideal A) (_ : P ∈ D) (h : P.IsPrime), @primeKernel A _ P h

theorem exercise10iv : kernelIntersection (weakPrimes A) = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ha
  by_contra hn
  obtain ⟨P, hp⟩ := witnessPrime (show a ≠ 0 from hn)
  simp only [kernelIntersection, Ideal.mem_iInf] at ha
  have := hp.1.1
  obtain ⟨s, hs, e⟩ := (mem_primeKernel P).mp (ha P ⟨a, hp⟩ this)
  exact hs (hp.1.2 (mem_colon_singleton.mpr e))

theorem exercise11nil : kernelIntersection (_root_.minimalPrimes A) ≤ nilradical A := by
  rw [nilradical, ← Ideal.sInf_minimalPrimes]
  apply le_sInf
  intro P hp
  have := hp.1.1
  intro x hx
  simp only [kernelIntersection, Ideal.mem_iInf] at hx
  exact exercise10i P (hx P hp this)

/-- If the intersection vanishes, every associated prime is minimal even
without a decomposition. For the reverse implication use 9 and 10(iv). -/
theorem exercise11iff {t : Finset (Ideal A)}
    (h : (⊥ : Ideal A).IsMinimalPrimaryDecomposition t) :
    kernelIntersection (_root_.minimalPrimes A) = ⊥ ↔
      (⊥ : Ideal A).associatedPrimes ⊆ _root_.minimalPrimes A := by
  constructor
  · rintro e P ⟨hp, a, rfl⟩
    have ha : a ∉ kernelIntersection (_root_.minimalPrimes A) := by
      rw [e, Ideal.mem_bot]
      rintro rfl
      exact hp.ne_top (Ideal.radical_eq_top.mpr (top_unique fun x _ ↦
        mem_colon_singleton.mpr (by simp)))
    simp only [kernelIntersection, Ideal.mem_iInf] at ha
    push Not at ha
    obtain ⟨Q, hq, hQ, hn⟩ := ha
    have le : ((⊥ : Ideal A).colon {a}).radical ≤ Q :=
      hQ.radical_le_iff.mpr fun s hs ↦ by_contra fun h ↦
        hn ((mem_primeKernel Q).mpr ⟨s, h, mem_colon_singleton.mp hs⟩)
    exact (le_antisymm le (hq.2 ⟨hp, bot_le⟩ le)).symm ▸ hq
  · intro sub
    rw [← exercise09associated h] at sub
    apply eq_bot_iff.mpr
    exact le_trans (show kernelIntersection (_root_.minimalPrimes A) ≤ kernelIntersection (weakPrimes A)
      from fun x hx ↦ by
        simp only [kernelIntersection, Ideal.mem_iInf] at hx ⊢
        exact fun P hp ↦ hx P (sub hp)) exercise10iv.le

end AtiyahMacdonald.Chapter04.Exercises
