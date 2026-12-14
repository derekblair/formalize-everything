import Humphreys.Ch6.Characters
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-! # Exercise 23.2. Invariants of two reflections

In eigenvectors x,y of the rotation, the reflection interchanges
x and y. The rotation average kills all mixed monomials except those
whose exponents agree modulo m. -/
namespace HumphreysCh6
open Finset Algebra
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  (s r : A →ₐ[K] A) {m : ℕ} {ζ : K} {x y : A}

private theorem powersum (B : Subalgebra K A) (hp : x*y ∈ B) (hq : x^m+y^m ∈ B)
    (d : ℕ) : x^(m*d)+y^(m*d) ∈ B := by
  rw [pow_mul,pow_mul]
  have h : x^m * y^m ∈ B := mul_pow x y m ▸ B.pow_mem hp m
  induction d using Nat.twoStepInduction with
  | zero => simpa using B.add_mem B.one_mem B.one_mem
  | one => simpa
  | more n ih jh =>
    convert B.sub_mem (B.mul_mem hq jh) (B.mul_mem h ih) using 1
    simp only [pow_succ]; ring

private def average (m : ℕ) : A →ₗ[K] A :=
  ∑ i ∈ range m, ((r^i).toLinearMap + (s.comp (r^i)).toLinearMap)

private theorem average_eigen {z : A} {a : K} (he : r z = a • z) :
    average s r m z = (∑ i ∈ range m, a^i) • (z + s z) := by
  have hp (i : ℕ) : (r^i) z = a^i • z := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ']
      change r ((r^i) z) = _
      rw [ih,map_smul,he,smul_smul,pow_succ]
  rw [average,LinearMap.sum_apply,Finset.sum_smul]
  apply sum_congr rfl
  intro i _
  change (r^i) z + s ((r^i) z) = _
  rw [hp,map_smul,smul_add]

private theorem average_multiple (B : Subalgebra K A) (hp : x*y ∈ B) (hq : x^m+y^m ∈ B)
    (hζ : IsPrimitiveRoot ζ m) (hs : s x = y) (ht : s y = x)
    (hr : r x = ζ • x) (hxy : r (x*y) = x*y) (i n : ℕ) :
    average s r m ((x*y)^i * x^n) ∈ B := by
  rw [average_eigen s r (a := ζ^n) (by rw [map_mul,map_pow,map_pow,hxy,hr,smul_pow,mul_smul_comm])]
  by_cases h : m ∣ n
  · obtain ⟨d,rfl⟩ := h
    rw [map_mul,map_pow,map_mul,hs,ht,mul_comm y x,map_pow,hs,← mul_add]
    exact B.smul_mem (B.mul_mem (B.pow_mem hp i) (powersum B hp hq d)) _
  · have he : ∑ j ∈ range m, (ζ^n)^j = 0 := by
      apply (mul_eq_zero.mp (show (∑ j ∈ range m, (ζ^n)^j) * (ζ^n-1) = 0 from by
        rw [geom_sum_mul, ← pow_mul, mul_comm n, pow_mul,hζ.pow_eq_one,one_pow,sub_self])).resolve_right
      exact sub_ne_zero.mpr ((hζ.pow_eq_one_iff_dvd _).not.mpr h)
    rw [he,zero_smul]; exact B.zero_mem

theorem rotation_generators [CharZero K] (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m)
    (hs : s x = y) (ht : s y = x) (hx : r x = ζ • x) (hy : r y = ζ⁻¹ • y)
    (z : A) (hz : z ∈ Algebra.adjoin K ({x,y} : Set A)) :
    (s z = z ∧ r z = z) ↔ z ∈ Algebra.adjoin K ({x*y, x^m+y^m} : Set A) := by
  let B := Algebra.adjoin K ({x*y, x^m+y^m} : Set A)
  have hxy : r (x*y) = x*y := by
    rw [map_mul,hx,hy,smul_mul_assoc,mul_smul_comm,smul_smul,
      mul_inv_cancel₀ (hζ.ne_zero hm.ne'),one_smul]
  constructor
  · rintro ⟨h1,h2⟩
    have hp : x*y ∈ B := subset_adjoin (by simp)
    have hq : x^m+y^m ∈ B := subset_adjoin (by simp)
    let good := fun a : A => ∀ i j : ℕ, average s r m (a * x^i * y^j) ∈ B
    have base : good 1 := by
      intro i j
      rw [one_mul]
      rcases le_total i j with h | h
      · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
        rw [pow_add,← mul_assoc,← mul_pow,mul_comm x y]
        exact average_multiple s r B (mul_comm x y ▸ hp) (add_comm (x^m) (y^m) ▸ hq)
          hζ.inv ht hs hy (by rwa [mul_comm y x]) i n
      · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
        rw [pow_add,mul_right_comm,← mul_pow]
        exact average_multiple s r B hp hq hζ hs ht hx hxy j n
    have all : ∀ a, good a → good (a*z) := by
      clear h1 h2
      induction hz using Algebra.adjoin_induction with
      | mem w hw =>
        rcases hw with rfl | hw
        · intro a ha i j
          convert ha (i+1) j using 2
          ring
        · obtain rfl := Set.mem_singleton_iff.mp hw
          intro a ha i j
          convert ha i (j+1) using 2
          ring
      | algebraMap c =>
        intro a ha i j
        rw [mul_comm a,← Algebra.smul_def,smul_mul_assoc,smul_mul_assoc,map_smul]
        exact B.smul_mem (ha i j) c
      | add u v _ _ hu hv =>
        intro a ha i j
        rw [mul_add,add_mul,add_mul,map_add]
        exact B.add_mem (hu a ha i j) (hv a ha i j)
      | mul u v _ _ hu hv =>
        intro a ha
        rw [← mul_assoc]; exact hv _ (hu a ha)
    have hav : average s r m z ∈ B := by simpa using all 1 base 0 0
    rw [average_eigen s r (a := 1) (by simpa),h1] at hav
    simp only [one_pow, sum_const,card_range,nsmul_eq_mul,mul_one,← two_smul K,smul_smul] at hav
    have hn : (m : K) * 2 ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (by norm_num)
    simpa only [inv_smul_smul₀ hn] using B.smul_mem hav ((m : K)*2)⁻¹
  · intro h
    clear hz
    induction h using Algebra.adjoin_induction with
    | mem u hu =>
      rcases hu with rfl | hu
      · exact ⟨by rw [map_mul,hs,ht,mul_comm],hxy⟩
      obtain rfl := Set.mem_singleton_iff.mp hu
      exact ⟨by rw [map_add,map_pow,map_pow,hs,ht,add_comm],
        by rw [map_add,map_pow,map_pow,hx,hy,smul_pow,smul_pow,hζ.pow_eq_one,
          hζ.inv.pow_eq_one,one_smul,one_smul]⟩
    | algebraMap c => exact ⟨s.commutes c,r.commutes c⟩
    | add u v _ _ hu hv => simp [hu.1,hu.2,hv.1,hv.2]
    | mul u v _ _ hu hv => simp [hu.1,hu.2,hv.1,hv.2]
end HumphreysCh6
