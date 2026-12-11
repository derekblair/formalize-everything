import Mathlib
import Marcus.Hard.PureCubic.ClassNumber
import Marcus.Hard.PureCubic.Integers
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind

/-!
# The splitting law in pure cubic fields (Marcus, Chapter 3, Exercise 26)

Let `K = ℚ(α)`, `α³ = m = hk²` with `h, k` squarefree, coprime and `hk > 1` (`X20`). For a
prime `p`, `Aux.hard_purecubic_split.splitType K p` is the multiset of pairs `(e, f)`
(ramification index, residue degree) of the primes of `𝓞 K` above `p`.

* `Marcus.X20.two_mod_three`: `p ≡ 2 (mod 3)`, `p ∤ m`: `p = P₁P₂`, `f = 1, 2`.
* `Marcus.X20.one_mod_three_cube`: `p ≡ 1 (mod 3)`, `p ∤ m`, `m` a cube mod `p`:
  `p = P₁P₂P₃`.
* `Marcus.X20.one_mod_three_not_cube`: `p ≡ 1 (mod 3)`, `m` not a cube mod `p`: `p` is inert.
* `Marcus.X20.dvd`: `p ∣ m` (including `p = 3`): `p = P³`.
* `Marcus.X20.three`: `3 ∤ m`: `3 = P₁²P₂` if `m ≡ ±1 (mod 9)`, `3 = P³` otherwise.

Method: Kummer–Dedekind (TauCeti) for `α` (index `k` or `3k`, by `X15`) or `α²/k` (index
prime to `k`) gives the residue degrees, and `X15.disc` decides ramification
(`p ∤ disc K` iff `p` is unramified). The factorization of `X³ - m` modulo `p ∤ 3m` uses
that cubing is bijective for `p ≡ 2 (mod 3)` and a primitive cube root of unity for
`p ≡ 1 (mod 3)`. For `p = 3`, `m ≡ ±1 (mod 9)`, where no generator is used, `P^(e-1)` divides
the different, whose norm is `|disc K| = 3h²k²`; with `∑ e f = 3` this leaves only `P₁²P₂`.
-/

open Polynomial NumberField Module Ideal

namespace Marcus

namespace Aux.hard_purecubic_split

/-! ### Splitting types -/

variable (K : Type*) [Field K] [NumberField K]

/-- The splitting type of `p` in `K`: the multiset of pairs `(e, f)` (ramification index,
residue degree) over the primes of `𝓞 K` above `p`. -/
noncomputable def splitType (p : ℕ) [Fact p.Prime] : Multiset (ℕ × ℕ) :=
  (Finset.univ : Finset ((span {(p : ℤ)}).primesOver (𝓞 K))).val.map
    fun Q => (Q.1.ramificationIdx ℤ, Q.1.inertiaDeg ℤ)

variable {K}

section
variable (p : ℕ) [hp : Fact p.Prime]

theorem span_ne_bot : span {(p : ℤ)} ≠ ⊥ := by
  rw [Ne, span_singleton_eq_bot]; exact_mod_cast hp.out.ne_zero

theorem isMaximal_span : (span {(p : ℤ)}).IsMaximal :=
  ((span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hp.out)).isMaximal (span_ne_bot p)

theorem sum_splitType :
    ((splitType K p).map fun x => x.1 * x.2).sum = finrank ℚ K := by
  have : (span {(p : ℤ)}).IsPrime := (isMaximal_span p).isPrime
  have := sum_ramification_inertia_eq_finrank (span {(p : ℤ)}) (𝓞 K)
  rw [RingOfIntegers.rank] at this
  rw [← this, splitType, Multiset.map_map]
  rfl

theorem map_snd_splitType :
    (splitType K p).map Prod.snd = (Finset.univ : Finset ((span {(p : ℤ)}).primesOver (𝓞 K))).val.map
      fun Q => Q.1.inertiaDeg ℤ := by
  rw [splitType, Multiset.map_map]; rfl

theorem pos_of_mem_splitType {x : ℕ × ℕ} (hx : x ∈ splitType K p) : 1 ≤ x.1 ∧ 1 ≤ x.2 := by
  obtain ⟨Q, -, rfl⟩ := Multiset.mem_map.1 hx
  have : (span {(p : ℤ)}).IsMaximal := isMaximal_span p
  have := Q.2.1
  have := Q.2.2
  exact ⟨ramificationIdx_pos_of_isDedekindDomain' (p := span {(p : ℤ)}) Q.1 (span_ne_bot p),
    inertiaDeg_pos ..⟩

/-- `P^{e-1}` divides the different, so `p^{f(e-1)} ∣ disc K`. -/
theorem pow_dvd_discr {x : ℕ × ℕ} (hx : x ∈ splitType K p) :
    p ^ (x.2 * (x.1 - 1)) ∣ (discr K).natAbs := by
  obtain ⟨Q, -, rfl⟩ := Multiset.mem_map.1 hx
  have : (span {(p : ℤ)}).IsMaximal := isMaximal_span p
  have := Q.2.1
  have := Q.2.2
  have hmap : (span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [Ne, map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))]
    exact span_ne_bot p
  have hle := le_pow_ramificationIdx' (R := ℤ) (S := 𝓞 K) (p := span {(p : ℤ)}) (P := Q.1)
  rw [ramificationIdx'_eq_ramificationIdx' (span {(p : ℤ)}) Q.1 hmap] at hle
  have hd := pow_sub_one_dvd_differentIdeal (A := ℤ) (B := 𝓞 K) (p := span {(p : ℤ)}) Q.1 _
    (span_ne_bot p) (dvd_iff_le.2 hle)
  have := map_dvd absNorm hd
  rw [map_pow, ← natAbs_pow_inertiaDeg (p : ℤ) Q.1, absNorm_differentIdeal K (𝓞 K)] at this
  simpa [← pow_mul] using this

theorem fst_eq_one_of_not_dvd (hd : ¬ (p : ℤ) ∣ discr K) {x : ℕ × ℕ} (hx : x ∈ splitType K p) :
    x.1 = 1 := by
  obtain ⟨Q, -, rfl⟩ := Multiset.mem_map.1 hx
  have := Q.2.1
  exact (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.1
    ((not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.1 hp.out)).1 hd))
    Q.1 Q.2.2

theorem exists_fst_ne_one (hd : (p : ℤ) ∣ discr K) : ∃ x ∈ splitType K p, x.1 ≠ 1 := by
  by_contra! H
  apply (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.1 hp.out)).2 _ hd
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P _ hP
  exact H _ (Multiset.mem_map.2 ⟨⟨P, ⟨inferInstance, hP⟩⟩, Finset.mem_univ _, rfl⟩)

end

/-! ### Combinatorics of splitting types of degree three -/

theorem eq_unramified {S : Multiset (ℕ × ℕ)} (h : ∀ x ∈ S, x.1 = 1) :
    S = (S.map Prod.snd).map fun d => (1, d) := by
  rw [Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id S]
  exact Multiset.map_congr rfl fun x hx => Prod.ext (by simp [h x hx]) rfl

theorem eq_total {S : Multiset (ℕ × ℕ)} (hs : (S.map fun x => x.1 * x.2).sum = 3)
    (hf : S.map Prod.snd = {1}) : S = {(3, 1)} := by
  obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 (by simpa using congrArg Multiset.card hf)
  simp only [Multiset.map_singleton, Multiset.sum_singleton, Multiset.singleton_inj] at hs hf ⊢
  rw [hf, mul_one] at hs
  exact Prod.ext hs hf

theorem eq_two_one {S : Multiset (ℕ × ℕ)} (hs : (S.map fun x => x.1 * x.2).sum = 3)
    (hpos : ∀ x ∈ S, 1 ≤ x.1 ∧ 1 ≤ x.2) (hle : ∀ x ∈ S, x.2 * (x.1 - 1) ≤ 1)
    (hram : ∃ x ∈ S, x.1 ≠ 1) : S = {(2, 1), (1, 1)} := by
  obtain ⟨x, hx, hx1⟩ := hram
  have hx2 : x = (2, 1) := by
    have := hpos x hx; have := hle x hx
    obtain ⟨a, b⟩ := x
    simp only at *
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
    rw [show c + 2 - 1 = c + 1 by omega] at *
    have hc : c = 0 := by nlinarith
    have hb : b = 1 := by nlinarith
    subst hc hb
    rfl
  subst hx2
  obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem hx
  simp only [Multiset.map_cons, Multiset.sum_cons] at hs
  rcases Multiset.empty_or_exists_mem S' with h0 | ⟨y, hy⟩
  · subst h0; simp at hs
  obtain ⟨S'', rfl⟩ := Multiset.exists_cons_of_mem hy
  simp only [Multiset.map_cons, Multiset.sum_cons] at hs
  have hy1 := hpos y (by simp)
  have := Nat.mul_le_mul hy1.1 hy1.2
  have hyy : y.1 * y.2 = 1 := by omega
  have hS'' : S'' = 0 := by
    rcases Multiset.empty_or_exists_mem S'' with h0 | ⟨z, hz⟩
    · exact h0
    obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hz
    have hz1 := hpos z (by simp)
    have := Nat.mul_le_mul hz1.1 hz1.2
    simp only [Multiset.map_cons, Multiset.sum_cons] at hs
    omega
  subst hS''
  obtain ⟨h1, h2⟩ := mul_eq_one.1 hyy
  have : y = (1, 1) := Prod.ext h1 h2
  subst this
  rfl

/-! ### `X³ - m` modulo `p` -/

section ZModP

variable {p : ℕ} [hp : Fact p.Prime]

theorem map_X_pow_three_sub (m : ℤ) :
    (X ^ 3 - C m : ℤ[X]).map (Int.castRingHom (ZMod p)) = X ^ 3 - C (m : ZMod p) := by
  simp

theorem three_ne_zero_of_ne (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h
  have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 this)

/-- For `p ≡ 2 (mod 3)`, `x ↦ x³` is inverted by `y ↦ y^((2p-1)/3)`. -/
theorem cube_pow_inv (hp3 : p % 3 = 2) (x : ZMod p) : (x ^ 3) ^ ((2 * p - 1) / 3) = x := by
  have hd : 3 * ((2 * p - 1) / 3) = 2 * (p - 1) + 1 := by omega
  rw [← pow_mul, hd]
  by_cases hx : x = 0
  · subst hx; simp
  · rw [pow_succ, pow_mul', ZMod.pow_card_sub_one_eq_one hx]; simp

theorem irreducible_of_no_root {f : (ZMod p)[X]} (h2 : 2 ≤ f.natDegree) (h3 : f.natDegree ≤ 3)
    (h : ∀ x, f.eval x ≠ 0) : Irreducible f := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at h2
  exact (irreducible_iff_roots_eq_zero_of_degree_le_three h2 h3).2
    (Multiset.eq_zero_of_forall_notMem fun x hx => h x ((mem_roots hf0).1 hx))

theorem squarefree_reduction (hp3 : p ≠ 3) {m : ℤ} (hm : (m : ZMod p) ≠ 0) :
    Squarefree ((X ^ 3 - C m : ℤ[X]).map (Int.castRingHom (ZMod p))) := by
  rw [map_X_pow_three_sub]
  exact (separable_X_pow_sub_C _ (by exact_mod_cast three_ne_zero_of_ne hp3) hm).squarefree

/-- `p ≡ 2 (mod 3)`, `p ∤ m`: `X³ - m ≡ (linear)(irreducible quadratic)`. -/
theorem factorDegrees_two_mod_three (hp3 : p % 3 = 2) {m : ℤ} (hm : (m : ZMod p) ≠ 0) :
    (X ^ 3 - C m : ℤ[X]).factorDegrees p = {1, 2} := by
  set a : ZMod p := (m : ZMod p)
  set r : ZMod p := a ^ ((2 * p - 1) / 3)
  have hr : r ^ 3 = a := by rw [← pow_mul, mul_comm, pow_mul, cube_pow_inv hp3]
  have hinj : ∀ x : ZMod p, x ^ 3 = a → x = r := fun x hx => by
    rw [← cube_pow_inv hp3 x, hx]
  have hr0 : r ≠ 0 := by rintro h; rw [h] at hr; exact hm (by rw [← hr]; ring)
  set q : (ZMod p)[X] := X ^ 2 + C r * X + C (r ^ 2)
  have hq2 : q.natDegree = 2 := by simp only [q]; compute_degree!
  have hqi : Irreducible q := irreducible_of_no_root (by omega) (by omega) fun x hx => by
    simp only [q, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hx
    have hx3 : x ^ 3 = a := by rw [← hr]; linear_combination (x - r) * hx
    have := hinj x hx3
    subst this
    have : (3 : ZMod p) * r ^ 2 = 0 := by linear_combination hx
    rcases mul_eq_zero.1 this with h | h
    · exact three_ne_zero_of_ne (by omega) h
    · exact hr0 (pow_eq_zero_iff two_ne_zero |>.1 h)
  rw [factorDegrees_eq_map_natDegree_of_map_eq_prod (s := {X - C r, q})]
  · simp [hq2]
  · intro f hf
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact irreducible_X_sub_C r
    · exact hqi
  · rw [map_X_pow_three_sub, Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
    change X ^ 3 - C a = _
    rw [← hr]
    simp only [q, map_pow]
    ring

/-- `p ≡ 1 (mod 3)` and `m ≡ r³ ≢ 0`: `X³ - m` splits into three linear factors. -/
theorem factorDegrees_split (hp3 : p % 3 = 1) {m : ℤ} {r : ZMod p} (hr : r ^ 3 = m) :
    (X ^ 3 - C m : ℤ[X]).factorDegrees p = {1, 1, 1} := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 (G := (ZMod p)ˣ)
    (by rw [ZMod.card_units]; omega)
  set ζ : ZMod p := ((u : (ZMod p)ˣ) : ZMod p)
  have hζ3 : ζ ^ 3 = 1 := by
    simp only [ζ]; rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have hζ1 : ζ ≠ 1 := by
    intro h
    have : u = 1 := Units.ext h
    rw [this, orderOf_one] at hu
    norm_num at hu
  have hζ : ζ ^ 2 + ζ + 1 = 0 := by
    have : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hζ1)
  rw [factorDegrees_eq_map_natDegree_of_map_eq_prod (s := {X - C r, X - C (ζ * r), X - C (ζ ^ 2 * r)})]
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      natDegree_X_sub_C]
  · intro f hf
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> exact irreducible_X_sub_C _
  · rw [map_X_pow_three_sub, ← hr]
    simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, map_pow,
      map_mul]
    have hA : C ζ ^ 2 + C ζ + 1 = (0 : (ZMod p)[X]) := by
      rw [← C_pow, ← C_add, ← C_1, ← C_add, hζ, C_0]
    have hB : C ζ ^ 3 = (1 : (ZMod p)[X]) := by rw [← C_pow, hζ3, C_1]
    linear_combination (C r * X ^ 2 - C r ^ 2 * X) * hA + (C r ^ 3 - C r ^ 2 * X) * hB

/-- If `m` is not a cube modulo `p`, `X³ - m` stays irreducible. -/
theorem factorDegrees_not_cube {m : ℤ} (h : ¬ ∃ r : ZMod p, r ^ 3 = m) :
    (X ^ 3 - C m : ℤ[X]).factorDegrees p = {3} := by
  have hdeg : (X ^ 3 - C (m : ZMod p)).natDegree = 3 := by compute_degree!
  rw [factorDegrees_eq_singleton_of_irreducible, map_X_pow_three_sub, hdeg]
  rw [map_X_pow_three_sub]
  refine irreducible_of_no_root (by omega) (by omega) fun x hx => h ⟨x, ?_⟩
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hx
  exact sub_eq_zero.1 hx

end ZModP

/-! ### Kummer–Dedekind -/

section KD

variable {K : Type*} [Field K] [NumberField K]

theorem map_inertiaDeg_eq_factorDegrees (θ : 𝓞 K) {m : ℤ} (hmin : minpoly ℤ θ = X ^ 3 - C m)
    {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ RingOfIntegers.exponent θ) (hp3 : p ≠ 3)
    (hm : (m : ZMod p) ≠ 0) :
    (splitType K p).map Prod.snd = (X ^ 3 - C m : ℤ[X]).factorDegrees p := by
  rw [map_snd_splitType, RingOfIntegers.map_inertiaDeg_primesOver_eq_factorDegrees θ hp
    (by rw [hmin]; exact squarefree_reduction hp3 hm), hmin]

theorem map_inertiaDeg_eq_one (θ : 𝓞 K) {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) {a : ZMod p}
    (hred : (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) = (X - C a) ^ 3) :
    (splitType K p).map Prod.snd = {1} := by
  rw [map_snd_splitType, RingOfIntegers.map_inertiaDeg_primesOver_eq_map_natDegree_monicFactorsMod
    θ hp, RingOfIntegers.monicFactorsMod, hred, UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_X_sub_C a)]
  simp

end KD

/-! ### The field `ℚ(∛m)` -/

section Field

open Aux.hard_purecubic_int TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The two generators `α`, `α²/k` as integral primitive elements, with their minimal
polynomials and their index facts. -/
theorem generators {h k : ℕ} (hh : Squarefree h) (hk : Squarefree k) (hhk : h.Coprime k)
    (h1 : 1 < h * k) {α : K} (hα : α ^ 3 = h * k ^ 2) (hgen : Algebra.adjoin ℚ {α} = ⊤) :
    finrank ℚ K = 3 ∧
    (∃ t : IntegralPrimitiveElement K, minpoly ℤ t.1 = X ^ 3 - C ((h * k ^ 2 : ℕ) : ℤ) ∧
      t.index.Coprime h ∧ ∀ q, q.Prime → q ∣ t.index → q = 3 ∨ q ∣ k) ∧
    (∃ t : IntegralPrimitiveElement K, minpoly ℤ t.1 = X ^ 3 - C ((k * h ^ 2 : ℕ) : ℤ) ∧
      t.index.Coprime k) := by
  have hh0 : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  obtain ⟨e1, -, hgen'⟩ := second_root hh0 hk0 hα hgen
  obtain ⟨θ, hθα, -, hmin, -, hfin⟩ := setup' (m := ((h * k ^ 2 : ℕ) : ℤ))
    (irreducible_X_pow_three_sub_hk hh hk hhk h1) (by push_cast; exact hα) hgen
  obtain ⟨θ', hθ'α, -, hmin', -, -⟩ := setup' (m := ((k * h ^ 2 : ℕ) : ℤ))
    (irreducible_X_pow_three_sub_hk hk hh hhk.symm (by rwa [mul_comm])) (by push_cast; rw [e1]; ring)
    hgen'
  let t : IntegralPrimitiveElement K := ⟨θ, hθα ▸ hgen⟩
  let t' : IntegralPrimitiveElement K := ⟨θ', hθ'α ▸ hgen'⟩
  exact ⟨hfin, ⟨t, hmin, index_facts t hh hhk hmin⟩,
    ⟨t', hmin', (index_facts t' hk hhk.symm hmin').1⟩⟩

theorem not_dvd_exponent (t : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime]
    (h : ¬ p ∣ t.index) : ¬ p ∣ RingOfIntegers.exponent t.1 :=
  (IntegralPrimitiveElement.dvd_index_iff_dvd_exponent t).not.1 h

theorem not_dvd_of_coprime {i n p : ℕ} [hp : Fact p.Prime] (hc : i.Coprime n) (hpn : p ∣ n) :
    ¬ p ∣ i := fun hpi => hp.out.not_dvd_one (hc ▸ Nat.dvd_gcd hpi hpn)

theorem natAbs_discr {h k : ℕ} {D : ℤ}
    (hD : D = if h * k ^ 2 % 9 = 1 ∨ h * k ^ 2 % 9 = 8 then -3 * (h : ℤ) ^ 2 * k ^ 2
      else -27 * (h : ℤ) ^ 2 * k ^ 2) : D.natAbs ∣ 27 * (h * k) ^ 2 := by
  split_ifs at hD <;> subst hD
  · exact ⟨9, by simp [Int.natAbs_mul, Int.natAbs_pow]; ring⟩
  · exact ⟨1, by simp [Int.natAbs_mul, Int.natAbs_pow]; ring⟩

theorem cube_reduction_three (a : ZMod 3) : (X ^ 3 - C a : (ZMod 3)[X]) = (X - C a) ^ 3 := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    exact_mod_cast (show ((3 : ℕ) : (ZMod 3)[X]) = 0 by
      rw [← map_natCast C, ZMod.natCast_self, C_0])
  have hpow : C a ^ 3 = C a := by rw [← C_pow, ZMod.pow_card]
  linear_combination (C a * X ^ 2 - C a ^ 2 * X) * h3 + hpow

end Field

end Aux.hard_purecubic_split

open Aux.hard_purecubic_split

section X20

variable {K : Type*} [Field K] [NumberField K] {h k : ℕ} (hh : Squarefree h) (hk : Squarefree k)
  (hhk : h.Coprime k) (h1 : 1 < h * k) {α : K} (hα : α ^ 3 = h * k ^ 2)
  (hgen : Algebra.adjoin ℚ {α} = ⊤)

include hh hk hhk h1 hα hgen

/-- The splitting type of a prime `p ∤ 3m` in terms of `X³ - m (mod p)`; `p` is unramified. -/
private theorem unramified_aux (p : ℕ) [hp : Fact p.Prime] (hp3 : p ≠ 3) (hpm : ¬ p ∣ h * k) :
    splitType K p = ((X ^ 3 - C ((h * k ^ 2 : ℕ) : ℤ) : ℤ[X]).factorDegrees p).map
      fun d => (1, d) := by
  obtain ⟨-, ⟨t, hmin, -, hP⟩, -⟩ := generators hh hk hhk h1 hα hgen
  have hD := X15.disc hh hk hhk h1 hα hgen
  have hpk : ¬ p ∣ k := fun h' => hpm (h'.trans (dvd_mul_left k h))
  have hdisc : ¬ (p : ℤ) ∣ discr K := by
    intro hd
    have := Int.natAbs_dvd_natAbs.2 hd
    rw [Int.natAbs_natCast] at this
    rcases (Nat.Prime.dvd_mul hp.out).1 (this.trans (natAbs_discr hD)) with h' | h'
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1
        (hp.out.dvd_of_dvd_pow (n := 3) h'))
    · exact hpm (hp.out.dvd_of_dvd_pow h')
  have hm : (((h * k ^ 2 : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    intro h'
    rcases (Nat.Prime.dvd_mul hp.out).1 h' with h' | h'
    · exact hpm (h'.trans (dvd_mul_right h k))
    · exact hpk (hp.out.dvd_of_dvd_pow h')
  have hind : ¬ p ∣ t.index := fun h' => by
    rcases hP p hp.out h' with h'' | h''
    · exact hp3 h''
    · exact hpk h''
  rw [eq_unramified (fun x hx => fst_eq_one_of_not_dvd p hdisc hx),
    map_inertiaDeg_eq_factorDegrees t.1 hmin (not_dvd_exponent t hind) hp3 hm]

/-- **`X20`** — Marcus, Chapter 3, Exercise 26 (p. 60), primes `p ≡ 2 (mod 3)`, `p ∤ m`:
`p = P₁P₂` with residue degrees `1` and `2`. Here `K = ℚ(α)`, `α³ = m = hk²` with `h, k`
squarefree, coprime, `hk > 1`; `splitType K p` lists the pairs `(e, f)` of the primes above `p`. -/
theorem X20.two_mod_three (p : ℕ) [Fact p.Prime] (hp3 : p % 3 = 2) (hpm : ¬ p ∣ h * k) :
    splitType K p = {(1, 1), (1, 2)} := by
  rw [unramified_aux hh hk hhk h1 hα hgen p (by omega) hpm, factorDegrees_two_mod_three hp3]
  · rfl
  · rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    intro h'
    rcases (Nat.Prime.dvd_mul Fact.out).1 h' with h' | h'
    · exact hpm (h'.trans (dvd_mul_right h k))
    · exact hpm ((Nat.Prime.dvd_of_dvd_pow Fact.out h').trans (dvd_mul_left k h))

/-- **`X20`** — Marcus, Chapter 3, Exercise 26 (p. 60), primes `p ≡ 1 (mod 3)`, `p ∤ m`, `m` a
cube mod `p`: `p` splits completely. -/
theorem X20.one_mod_three_cube (p : ℕ) [Fact p.Prime] (hp3 : p % 3 = 1) (hpm : ¬ p ∣ h * k)
    (hc : ∃ r : ZMod p, r ^ 3 = h * k ^ 2) :
    splitType K p = {(1, 1), (1, 1), (1, 1)} := by
  obtain ⟨r, hr⟩ := hc
  rw [unramified_aux hh hk hhk h1 hα hgen p (by omega) hpm,
    factorDegrees_split hp3 (r := r) (by push_cast; exact hr)]
  rfl

/-- **`X20`** — Marcus, Chapter 3, Exercise 26 (p. 60), primes `p ≡ 1 (mod 3)` such that `m` is
not a cube mod `p`: `p` is inert. -/
theorem X20.one_mod_three_not_cube (p : ℕ) [Fact p.Prime] (hp3 : p % 3 = 1)
    (hc : ¬ ∃ r : ZMod p, r ^ 3 = h * k ^ 2) :
    splitType K p = {(1, 3)} := by
  have hpm : ¬ p ∣ h * k := by
    intro h'
    refine hc ⟨0, ?_⟩
    obtain ⟨c, hc⟩ := h'
    have : ((h * k ^ 2 : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact ⟨c * k, by rw [sq, ← mul_assoc, hc]; ring⟩
    push_cast at this
    rw [this]; ring
  rw [unramified_aux hh hk hhk h1 hα hgen p (by omega) hpm,
    factorDegrees_not_cube (by push_cast; exact hc)]
  rfl

/-- **`X20`** — Marcus, Chapter 3, Exercise 26 (p. 60), primes dividing `m`: `p = P³`
(including `p = 3` when `3 ∣ m`). -/
theorem X20.dvd (p : ℕ) [hp : Fact p.Prime] (hpm : p ∣ h * k) : splitType K p = {(3, 1)} := by
  obtain ⟨hfin, ⟨t, hmin, Ci, -⟩, ⟨t', hmin', Cj⟩⟩ := generators hh hk hhk h1 hα hgen
  refine eq_total (by rw [sum_splitType, hfin]) ?_
  rcases (Nat.Prime.dvd_mul hp.out).1 hpm with hph | hpk
  · refine map_inertiaDeg_eq_one t.1 (not_dvd_exponent t (not_dvd_of_coprime Ci hph)) (a := 0) ?_
    rw [hmin, map_X_pow_three_sub, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).2 (hph.trans (dvd_mul_right _ _))]
    simp
  · refine map_inertiaDeg_eq_one t'.1 (not_dvd_exponent t' (not_dvd_of_coprime Cj hpk)) (a := 0) ?_
    rw [hmin', map_X_pow_three_sub, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).2 (hpk.trans (dvd_mul_right _ _))]
    simp

/-- **`X20`** — Marcus, Chapter 3, Exercise 26 (p. 60), the prime `3` when `3 ∤ m`:
`3 = P₁²P₂` if `m ≡ ±1 (mod 9)`, and `3 = P³` otherwise. -/
theorem X20.three (h3 : ¬ 3 ∣ h * k) :
    splitType K 3 = if h * k ^ 2 % 9 = 1 ∨ h * k ^ 2 % 9 = 8 then {(2, 1), (1, 1)}
      else {(3, 1)} := by
  obtain ⟨hfin, ⟨t, hmin, -, -⟩, -⟩ := generators hh hk hhk h1 hα hgen
  have hD := X15.disc hh hk hhk h1 hα hgen
  have h3m : ¬ 3 ∣ h * k ^ 2 := by
    intro h'
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h' with h' | h'
    · exact h3 (h'.trans (dvd_mul_right h k))
    · exact h3 ((Nat.prime_three.dvd_of_dvd_pow h').trans (dvd_mul_left k h))
  have hsum : ((splitType K 3).map fun x => x.1 * x.2).sum = 3 := by rw [sum_splitType, hfin]
  split_ifs with hm9
  · simp only [hm9, ↓reduceIte] at hD
    have hdisc : (discr K).natAbs = 3 * (h * k) ^ 2 := by
      rw [hD]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
    refine eq_two_one hsum (fun x hx => pos_of_mem_splitType 3 hx) (fun x hx => ?_)
      (exists_fst_ne_one 3 (by rw [hD]; exact ⟨-(h : ℤ) ^ 2 * k ^ 2, by push_cast; ring⟩))
    by_contra hlt
    have h9 : 3 ^ 2 ∣ (discr K).natAbs :=
      (pow_dvd_pow 3 (by omega)).trans (pow_dvd_discr 3 hx)
    rw [hdisc, pow_two, Nat.mul_dvd_mul_iff_left (by norm_num)] at h9
    exact h3 (Nat.prime_three.dvd_of_dvd_pow h9)
  · have hind : ¬ 3 ∣ t.index := by
      rwa [Aux.hard_purecubic_int.three_dvd_index_iff t hmin,
        Aux.hard_purecubic_int.nine_dvd_iff _ h3m]
    refine eq_total hsum (map_inertiaDeg_eq_one t.1 (not_dvd_exponent t hind)
      (a := (((h * k ^ 2 : ℕ) : ℤ) : ZMod 3)) ?_)
    rw [hmin, map_X_pow_three_sub, cube_reduction_three]

end X20

end Marcus
