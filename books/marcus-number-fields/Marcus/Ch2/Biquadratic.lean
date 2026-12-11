import Mathlib
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant

/-!
# Biquadratic fields (Marcus, Exercises 2.29–2.30 and 2.42)

A biquadratic field is modelled as a number field `E` with `s² = m`, `t² = n`, `[E : ℚ] = 4` and
`ℚ(s, t) = E`. With `g = gcd(m, n)` and `k = mn / g²`, the three quadratic subfields are
`ℚ(√m)`, `ℚ(√n)`, `ℚ(√k)`, `√k = st / g`. Candidate integral bases are written as rational
changes of coordinates of `1, s, t, st` (trace form `diag(4, 4m, 4n, 4mn)`); maximality comes from
the index formula `disc = [𝓞 E : Λ]² · d_E` and the divisibilities `d_F² ∣ d_E` for the quadratic
subfields `F`.

* `X16`: cases `m ≡ n ≡ 1`, `m ≡ 1 ≢ n`, `m ≡ n ≡ 3`, `m ≡ 3, n ≡ 2 (mod 4)`; together with
  the symmetry `m ↔ n` and the relabelling `(m, n) ↦ (k, m)` these cover every biquadratic field.
  In the last case (none of `m, n, k ≡ 1`) maximality at `2` comes from the `2`-Eisenstein
  generator `(√n + √k)/2 - 1`.
* `X13`: Ex. 2.29 (coprime `m, n`) and Ex. 2.30 (`ℚ(√7, √10)` is not monogenic).
-/

open Module Polynomial NumberField

namespace Marcus

namespace Aux.ch2_biquad

variable {E : Type*} [Field E] [NumberField E] {m n : ℤ} {s t : E}

/-- The family `1, s, t, st`. -/
def b0 (s t : E) : Fin 4 → E := ![1, s, t, s * t]

private theorem smul_mem_span (c : ℚ) (i : Fin 4) :
    c • b0 s t i ∈ Submodule.span ℚ (Set.range (b0 s t)) :=
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem b0_mul (hs : s ^ 2 = m) (ht : t ^ 2 = n) (i j : Fin 4) :
    ∃ (c : ℚ) (k : Fin 4), b0 s t i * b0 s t j = c • b0 s t k := by
  have hs' : s * s = (m : ℚ) • (1 : E) := by rw [← sq, hs]; simp
  have ht' : t * t = (n : ℚ) • (1 : E) := by rw [← sq, ht]; simp
  have hst : s * t * (s * t) = ((m * n : ℤ) : ℚ) • (1 : E) := by
    rw [show s * t * (s * t) = (s * s) * (t * t) by ring, hs', ht', smul_mul_smul_comm, one_mul]
    push_cast; rfl
  fin_cases i <;> fin_cases j
  · exact ⟨1, 0, by simp [b0]⟩
  · exact ⟨1, 1, by simp [b0]⟩
  · exact ⟨1, 2, by simp [b0]⟩
  · exact ⟨1, 3, by simp [b0]⟩
  · exact ⟨1, 1, by simp [b0]⟩
  · exact ⟨m, 0, by simp [b0, hs']⟩
  · exact ⟨1, 3, by simp [b0]⟩
  · exact ⟨m, 2, by
      change s * (s * t) = (m : ℚ) • t; rw [← mul_assoc, hs', smul_mul_assoc, one_mul]⟩
  · exact ⟨1, 2, by simp [b0]⟩
  · exact ⟨1, 3, by simp [b0, mul_comm]⟩
  · exact ⟨n, 0, by simp [b0, ht']⟩
  · exact ⟨n, 1, by
      change t * (s * t) = (n : ℚ) • s; rw [mul_left_comm, ht', mul_smul_comm, mul_one]⟩
  · exact ⟨1, 3, by simp [b0]⟩
  · exact ⟨m, 2, by
      change s * t * s = (m : ℚ) • t; rw [mul_right_comm, hs', smul_mul_assoc, one_mul]⟩
  · exact ⟨n, 1, by
      change s * t * t = (n : ℚ) • s; rw [mul_assoc, ht', mul_smul_comm, mul_one]⟩
  · exact ⟨((m * n : ℤ) : ℚ), 0, by simpa [b0] using hst⟩

theorem span_b0 (hs : s ^ 2 = m) (ht : t ^ 2 = n)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) :
    Submodule.span ℚ (Set.range (b0 s t)) = ⊤ := by
  set S := Submodule.span ℚ (Set.range (b0 s t)) with hS
  have hmul : S * S ≤ S := by
    rw [hS, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    obtain ⟨c, k, h⟩ := b0_mul hs ht i j
    show b0 s t i * b0 s t j ∈ S
    rw [h]; exact smul_mem_span c k
  have h1 : (1 : E) ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have hsS : s ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have htS : t ∈ S := Submodule.subset_span ⟨2, rfl⟩
  have hadj : Algebra.adjoin ℚ {s, t} = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x _ ↦ (Algebra.IsIntegral.isIntegral (R := ℚ) x).isAlgebraic), hgen]
    rfl
  rw [eq_top_iff]
  rintro x -
  have hx : x ∈ Algebra.adjoin ℚ {s, t} := hadj ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact hsS
    · exact htS
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem r h1
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | mul x y _ _ hx hy => exact hmul (Submodule.mul_mem_mul hx hy)

/-- The `ℚ`-basis `1, s, t, st` of a biquadratic field `E = ℚ(s, t)`. -/
noncomputable def basis0 (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) : Basis (Fin 4) ℚ E :=
  basisOfTopLeSpanOfCardEqFinrank (b0 s t) (span_b0 hs ht hgen).ge (by simp [hE])

theorem coe_basis0 (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) : ⇑(basis0 hs ht hE hgen) = b0 s t := by
  simp [basis0]

theorem b0_notMem_range (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) {i : Fin 4} (hi : i ≠ 0) :
    b0 s t i ∉ (algebraMap ℚ E).range := by
  have hli := (basis0 hs ht hE hgen).linearIndependent
  rw [coe_basis0] at hli
  have h := hli.notMem_span_image (s := {0}) (x := i) (by simpa using hi)
  rintro ⟨q, hq⟩
  apply h
  rw [Set.image_singleton, ← hq, Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [b0]))

theorem minpoly_of_sq {x : E} {c : ℚ} (hx : x ^ 2 = algebraMap ℚ E c)
    (hnot : x ∉ (algebraMap ℚ E).range) : minpoly ℚ x = X ^ 2 - C c := by
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hmon : (X ^ 2 - C c : ℚ[X]).Monic := monic_X_pow_sub_C c two_ne_zero
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon
    (minpoly.dvd ℚ x (by rw [map_sub, map_pow, aeval_X, aeval_C, hx, sub_self])) ?_).symm
  rw [natDegree_X_pow_sub_C]
  exact (minpoly.two_le_natDegree_iff hint).2 hnot

/-- A non-rational element whose square is rational has trace zero. -/
theorem trace_eq_zero_of_sq {x : E} {c : ℚ} (hx : x ^ 2 = algebraMap ℚ E c)
    (hnot : x ∉ (algebraMap ℚ E).range) : Algebra.trace ℚ E x = 0 := by
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, minpoly_of_sq hx hnot]
  simp [nextCoeff]

/-- For number fields `K ⊆ L`, `d_K ^ [L : K]` divides `d_L`. -/
theorem discr_pow_dvd (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : discr K ^ finrank K L ∣ discr L := by
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  rw [← Int.natAbs_dvd_natAbs, h, Int.natAbs_pow]
  exact Dvd.intro_left _ rfl

/-- A quadratic subfield `ℚ(x)`, `x² = d` squarefree, of a quartic field `E` gives
`D(d)² ∣ d_E`, where `D(d)` is the discriminant of `ℚ(√d)`. -/
theorem fundDisc_sq_dvd (hE : finrank ℚ E = 4) {x : E} {d : ℤ} (hx : x ^ 2 = d)
    (hd : Squarefree d) (hnot : x ∉ (algebraMap ℚ E).range) :
    TauCeti.Multiquadratic.fundamentalDiscriminant d ^ 2 ∣ discr E := by
  have hx' : x ^ 2 = algebraMap ℤ E d := by rw [hx]; simp
  have hxq : x ^ 2 = algebraMap ℚ E (d : ℚ) := by rw [hx]; simp
  have hnsq : ¬ IsSquare ((d : ℤ) : ℚ) := by
    rintro ⟨q, hq⟩
    apply hnot
    have h0 : (x - algebraMap ℚ E q) * (x + algebraMap ℚ E q) = 0 := by
      have : (x - algebraMap ℚ E q) * (x + algebraMap ℚ E q) = x ^ 2 - algebraMap ℚ E (q * q) := by
        rw [map_mul]; ring
      rw [this, hxq, hq, sub_self]
    rcases mul_eq_zero.1 h0 with h | h
    · exact ⟨q, (sub_eq_zero.1 h).symm⟩
    · exact ⟨-q, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩
  have hdisc := TauCeti.Multiquadratic.discr_adjoin_singleton_eq_fundamentalDiscriminant hd hx' hnsq
  have hxint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have h2 : finrank ℚ (IntermediateField.adjoin ℚ {x}) = 2 := by
    rw [IntermediateField.adjoin.finrank hxint, minpoly_of_sq hxq hnot, natDegree_X_pow_sub_C]
  have hKE : finrank (IntermediateField.adjoin ℚ {x}) E = 2 := by
    have := Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ {x}) E
    rw [h2, hE] at this; omega
  have hdvd := discr_pow_dvd (IntermediateField.adjoin ℚ {x}) E
  rw [hKE] at hdvd
  convert hdvd using 2
  exact hdisc.symm

section Traces

variable (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
  (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤)
include hs ht hE hgen

theorem trace_b0 (k : Fin 4) : Algebra.trace ℚ E (b0 s t k) = if k = 0 then 4 else 0 := by
  have hs2 : s ^ 2 = algebraMap ℚ E (m : ℚ) := by rw [hs]; simp
  have ht2 : t ^ 2 = algebraMap ℚ E (n : ℚ) := by rw [ht]; simp
  have hst2 : (s * t) ^ 2 = algebraMap ℚ E ((m * n : ℤ) : ℚ) := by
    rw [mul_pow, hs, ht]; simp
  fin_cases k
  · simp only [b0, Fin.zero_eta, Matrix.cons_val_zero, ite_true]
    rw [← map_one (algebraMap ℚ E), Algebra.trace_algebraMap, hE]; norm_num
  · exact (trace_eq_zero_of_sq hs2 (b0_notMem_range hs ht hE hgen (i := 1) (by decide))).trans
      (by simp)
  · exact (trace_eq_zero_of_sq ht2 (b0_notMem_range hs ht hE hgen (i := 2) (by decide))).trans
      (by simp)
  · exact (trace_eq_zero_of_sq hst2 (b0_notMem_range hs ht hE hgen (i := 3) (by decide))).trans
      (by simp)

/-- The trace form on `1, s, t, st` is `diag(4, 4m, 4n, 4mn)`. -/
theorem traceMatrix_b0 :
    Algebra.traceMatrix ℚ (b0 s t) =
      Matrix.diagonal ![4, 4 * (m : ℚ), 4 * (n : ℚ), 4 * ((m * n : ℤ) : ℚ)] := by
  have tr := trace_b0 hs ht hE hgen
  have tr1 : Algebra.trace ℚ E 1 = 4 := by simpa [b0] using tr 0
  have trs : Algebra.trace ℚ E s = 0 := by simpa [b0] using tr 1
  have trt : Algebra.trace ℚ E t = 0 := by simpa [b0] using tr 2
  have trst : Algebra.trace ℚ E (s * t) = 0 := by simpa [b0] using tr 3
  have hs' : s * s = algebraMap ℚ E (m : ℚ) := by rw [← sq, hs]; simp
  have ht' : t * t = algebraMap ℚ E (n : ℚ) := by rw [← sq, ht]; simp
  have hsc : ∀ (q : ℚ) (x : E), Algebra.trace ℚ E (algebraMap ℚ E q * x) =
      q * Algebra.trace ℚ E x := fun q x ↦ by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b0, Matrix.diagonal,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one] <;> norm_num
  all_goals first
    | (simp [trs, trt, trst, tr1])
    | (rw [hs', ← mul_one (algebraMap ℚ E _), hsc, tr1]; ring)
    | (rw [ht', ← mul_one (algebraMap ℚ E _), hsc, tr1]; ring)
    | (rw [← mul_assoc, hs', hsc, trt]; ring)
    | (rw [mul_comm, trst])
    | (rw [mul_left_comm, ht', mul_comm, hsc, trs]; ring)
    | (rw [mul_right_comm, hs', hsc, trt]; ring)
    | (rw [mul_assoc, ht', mul_comm, hsc, trs]; ring)
    | (rw [show s * t * (s * t) = (s * s) * (t * t) by ring, hs', ht', ← map_mul,
        ← mul_one (algebraMap ℚ E _), hsc, tr1]; ring)

theorem discr_b0 : Algebra.discr ℚ (b0 s t) = 256 * (m : ℚ) ^ 2 * (n : ℚ) ^ 2 := by
  rw [Algebra.discr_def, traceMatrix_b0 hs ht hE hgen, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val]
  push_cast; ring

end Traces

section Lattice

/-- An algebraic integer of `E` as an element of `𝓞 E`. -/
def ofInt (x : E) (hx : IsIntegral ℤ x) : 𝓞 E := ⟨x, hx⟩

omit [NumberField E] in
@[simp] theorem algebraMap_ofInt (x : E) (hx : IsIntegral ℤ x) :
    algebraMap (𝓞 E) E (ofInt x hx) = x := rfl

/-- The `ℤ`-span inside `𝓞 E` of a family of algebraic integers. -/
noncomputable def lattice {ι : Type*} (v : ι → E) (hv : ∀ i, IsIntegral ℤ (v i)) :
    Submodule ℤ (𝓞 E) :=
  Submodule.span ℤ (Set.range fun i ↦ ofInt (v i) (hv i))

/-- The index formula: `disc(v) = [𝓞 E : ℤ v]² · d_E` for a `ℚ`-basis `v` of algebraic integers. -/
theorem discr_eq_cardQuot_sq_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Basis ι ℚ E)
    (hv : ∀ i, IsIntegral ℤ (v i)) :
    Algebra.discr ℚ (v : ι → E) = ((lattice v hv).cardQuot : ℚ) ^ 2 * (discr E : ℚ) := by
  have hli : LinearIndependent ℤ fun i ↦ ofInt (v i) (hv i) :=
    .of_comp (IsScalarTower.toAlgHom ℤ (𝓞 E) E).toLinearMap
      (v.linearIndependent.restrict_scalars' ℤ)
  have h := Submodule.discr_eq_cardQuot_sq_mul_discr (lattice v hv) (Basis.span hli)
    (by rw [RingOfIntegers.rank, finrank_eq_card_basis v])
  convert h using 3 with i
  erw [Basis.span_apply hli i]; rfl

omit [NumberField E] in
theorem nsmul_cardQuot_mem {ι : Type*} (v : ι → E) (hv : ∀ i, IsIntegral ℤ (v i)) (x : 𝓞 E) :
    (lattice v hv).cardQuot • x ∈ lattice v hv :=
  (lattice v hv).toAddSubgroup.nsmul_index_mem x

end Lattice

section Integrality

omit [NumberField E] in
theorem isIntegral_of_sq {x : E} {c : ℤ} (hx : x ^ 2 = c) : IsIntegral ℤ x :=
  IsIntegral.of_pow two_pos (by rw [hx, ← eq_intCast (algebraMap ℤ E)]; exact isIntegral_algebraMap)

omit [NumberField E] in
theorem isIntegral_b0 (hs : s ^ 2 = m) (ht : t ^ 2 = n) (i : Fin 4) : IsIntegral ℤ (b0 s t i) := by
  have h1 := isIntegral_of_sq hs
  have h2 := isIntegral_of_sq ht
  fin_cases i
  · exact isIntegral_one
  · exact h1
  · exact h2
  · exact h1.mul h2

end Integrality

theorem three_dvd_cube_sub (a : ℤ) : 3 ∣ a ^ 3 - a := by
  have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rw [Int.dvd_iff_emod_eq_zero]
  rcases h with h | h | h <;> simp [Int.sub_emod, pow_succ, Int.mul_emod, h]

/-- In `ℤ[√7, √10]`, every element `x` satisfies `x³ ≡ x (mod 3)`. -/
theorem cube_sub_mem_of_sq {R : Type*} [CommRing R] {S T : R} (hS : S ^ 2 = 7) (hT : T ^ 2 = 10)
    (a b c d : ℤ) :
    ∃ Q : R, (a + b * S + c * T + d * (S * T) : R) ^ 3 - (a + b * S + c * T + d * (S * T)) =
      3 * Q := by
  obtain ⟨ka, hka⟩ := three_dvd_cube_sub a
  obtain ⟨kb, hkb⟩ := three_dvd_cube_sub b
  obtain ⟨kc, hkc⟩ := three_dvd_cube_sub c
  obtain ⟨kd, hkd⟩ := three_dvd_cube_sub d
  have hka' : ((a : R)) ^ 3 - a = 3 * ka := by
    have := congrArg (Int.cast : ℤ → R) hka; push_cast at this; exact this
  have hkb' : ((b : R)) ^ 3 - b = 3 * kb := by
    have := congrArg (Int.cast : ℤ → R) hkb; push_cast at this; exact this
  have hkc' : ((c : R)) ^ 3 - c = 3 * kc := by
    have := congrArg (Int.cast : ℤ → R) hkc; push_cast at this; exact this
  have hkd' : ((d : R)) ^ 3 - d = 3 * kd := by
    have := congrArg (Int.cast : ℤ → R) hkd; push_cast at this; exact this
  set A : R := (a : R)
  set B : R := b * S
  set C : R := c * T
  set D : R := d * (S * T)
  refine ⟨A ^ 2 * (B + C + D) + B ^ 2 * (A + C + D) + C ^ 2 * (A + B + D) +
      D ^ 2 * (A + B + C) + 2 * (A * B * C + A * B * D + A * C * D + B * C * D) +
      ka + (2 * (b : R) ^ 3 + kb) * S + (3 * (c : R) ^ 3 + kc) * T +
      (23 * (d : R) ^ 3 + kd) * (S * T), ?_⟩
  simp only [A, B, C, D]
  linear_combination ((b : R) ^ 3 * S + (d : R) ^ 3 * S * T * T ^ 2) * hS +
    ((c : R) ^ 3 * T + 7 * (d : R) ^ 3 * S * T) * hT + hka' + S * hkb' + T * hkc' +
    (S * T) * hkd'

/-- In `E = ℚ(√7, √10)`, every algebraic integer `α` has `α³ ≡ α (mod 3)`. -/
theorem cube_sub_mem_sqrt7_sqrt10 {s t : E} (hs : s ^ 2 = 7) (ht : t ^ 2 = 10)
    (hE : finrank ℚ E = 4) (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) (α : 𝓞 E) :
    (3 : 𝓞 E) ∣ α ^ 3 - α := by
  have hs' : s ^ 2 = ((7 : ℤ) : E) := by rw [hs]; norm_num
  have ht' : t ^ 2 = ((10 : ℤ) : E) := by rw [ht]; norm_num
  set v := basis0 hs' ht' hE hgen with hvdef
  have hv : ∀ i, IsIntegral ℤ (v i) := by
    rw [hvdef, coe_basis0]; exact isIntegral_b0 hs' ht'
  -- the index of `ℤ[s, t]` in `𝓞 E` is prime to `3`
  have hdisc := discr_eq_cardQuot_sq_mul v hv
  have hdb : Algebra.discr ℚ (v : Fin 4 → E) = 256 * ((7 : ℤ) : ℚ) ^ 2 * ((10 : ℤ) : ℚ) ^ 2 := by
    rw [hvdef, coe_basis0, discr_b0 hs' ht' hE hgen]
  rw [hdb] at hdisc
  set c := (lattice v hv).cardQuot
  have hZ : (256 * 7 ^ 2 * 10 ^ 2 : ℤ) = (c : ℤ) ^ 2 * discr E := by exact_mod_cast hdisc
  have hc3 : ¬ (3 : ℤ) ∣ c := by
    rintro ⟨k, hk⟩
    have : (3 : ℤ) ∣ 256 * 7 ^ 2 * 10 ^ 2 := ⟨3 * k ^ 2 * discr E, by rw [hZ, hk]; ring⟩
    norm_num at this
  -- elements of `ℤ[s, t]` satisfy `x³ ≡ x (mod 3)`
  let S : 𝓞 E := ofInt s (isIntegral_of_sq hs')
  let T : 𝓞 E := ofInt t (isIntegral_of_sq ht')
  have hS : S ^ 2 = 7 := (FaithfulSMul.algebraMap_injective (𝓞 E) E) (by
    rw [map_pow, algebraMap_ofInt, hs]; exact (map_ofNat _ 7).symm)
  have hT : T ^ 2 = 10 := (FaithfulSMul.algebraMap_injective (𝓞 E) E) (by
    rw [map_pow, algebraMap_ofInt, ht]; exact (map_ofNat _ 10).symm)
  have hlat : ∀ x ∈ lattice v hv, (3 : 𝓞 E) ∣ x ^ 3 - x := by
    intro x hx
    obtain ⟨f, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℤ |>.1 hx
    have hb : ∀ i, ofInt (v i) (hv i) = ![1, S, T, S * T] i := by
      intro i
      apply (FaithfulSMul.algebraMap_injective (𝓞 E) E)
      rw [algebraMap_ofInt]
      rw [hvdef, coe_basis0]
      fin_cases i <;> rfl
    simp only [hb, Fin.sum_univ_four, zsmul_eq_mul]
    obtain ⟨Q, hQ⟩ := cube_sub_mem_of_sq hS hT (f 0) (f 1) (f 2) (f 3)
    refine ⟨Q, ?_⟩
    simpa [Matrix.cons_val] using hQ
  obtain ⟨Q, hQ⟩ := hlat _ (nsmul_cardQuot_mem v hv α)
  obtain ⟨kc, hkc⟩ := three_dvd_cube_sub (c : ℤ)
  obtain ⟨u, w, huw⟩ := (Int.prime_three.coprime_iff_not_dvd.2 hc3)
  have hkc' : ((c : 𝓞 E)) ^ 3 - c = 3 * kc := by
    have := congrArg (Int.cast : ℤ → 𝓞 E) hkc; push_cast at this; exact this
  have huw' : (u : 𝓞 E) * 3 + w * c = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 E) huw; push_cast at this; exact this
  rw [nsmul_eq_mul] at hQ
  refine ⟨u * (α ^ 3 - α) + w * Q - w * kc * α ^ 3, ?_⟩
  linear_combination (-(α ^ 3 - α)) * huw' + w * hQ - w * α ^ 3 * hkc'

/-- In `E = ℚ(√7, √10)`, `3` divides the index `(𝓞 E : ℤ[α])` for every `α ∈ 𝓞 E` (the index is
`0` when `ℤ[α]` has infinite index). -/
theorem three_dvd_index_sqrt7_sqrt10 {s t : E} (hs : s ^ 2 = 7) (ht : t ^ 2 = 10)
    (hE : finrank ℚ E = 4) (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) (α : 𝓞 E) :
    3 ∣ (Subalgebra.toSubmodule (Algebra.adjoin ℤ {α})).toAddSubgroup.index := by
  set A := Algebra.adjoin ℤ {α}
  set idx := (Subalgebra.toSubmodule A).toAddSubgroup.index
  by_contra h3
  have h3' : ¬ (3 : ℤ) ∣ (idx : ℤ) := by exact_mod_cast h3
  have hidx : ∀ β : 𝓞 E, (idx : 𝓞 E) * β ∈ A := fun β ↦ by
    have := (Subalgebra.toSubmodule A).toAddSubgroup.nsmul_index_mem β
    rwa [nsmul_eq_mul] at this
  have hidx0 : idx ≠ 0 := by rintro h; exact h3 (h ▸ dvd_zero 3)
  -- `α³ - α ∈ 3 ℤ[α]`
  obtain ⟨r, hr⟩ := cube_sub_mem_sqrt7_sqrt10 hs ht hE hgen α
  obtain ⟨u, w, huw⟩ := Int.prime_three.coprime_iff_not_dvd.2 h3'
  have hαA : α ∈ A := Algebra.subset_adjoin rfl
  have hrA : r ∈ A := by
    have huw' : (u : 𝓞 E) * 3 + w * idx = 1 := by
      have := congrArg (Int.cast : ℤ → 𝓞 E) huw; push_cast at this; exact this
    have : r = u * (α ^ 3 - α) + w * ((idx : 𝓞 E) * r) := by
      linear_combination (-r) * huw' - u * hr
    rw [this]
    refine A.add_mem (A.mul_mem (A.algebraMap_mem u) (A.sub_mem (A.pow_mem hαA 3) hαA))
      (A.mul_mem (A.algebraMap_mem w) (hidx r))
  have hrA' : r ∈ (aeval α : ℤ[X] →ₐ[ℤ] 𝓞 E).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact hrA
  obtain ⟨p, hp⟩ := hrA'
  -- `α` is a root of `X³ - X - 3p`
  have hroot : aeval α (X ^ 3 - X - C 3 * p) = 0 := by
    simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C]
    rw [show (aeval α) p = r from hp, hr]; simp
  have hint : IsIntegral ℤ α := Algebra.IsIntegral.isIntegral α
  have hdvd := minpoly.isIntegrallyClosed_dvd hint hroot
  have hdvd3 := Polynomial.map_dvd (Int.castRingHom (ZMod 3)) hdvd
  have hq : (X ^ 3 - X - C 3 * p : ℤ[X]).map (Int.castRingHom (ZMod 3)) = X ^ 3 - X := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    rw [show (Int.castRingHom (ZMod 3)) 3 = 0 by decide]; simp
  rw [hq] at hdvd3
  have hne : (X ^ 3 - X : (ZMod 3)[X]) ≠ 0 := by
    intro h
    have := congrArg (fun q ↦ q.coeff 3) h
    simp [coeff_X] at this
  have hdeg := natDegree_le_of_dvd hdvd3 hne
  rw [(minpoly.monic hint).natDegree_map] at hdeg
  have hdeg3 : (X ^ 3 - X : (ZMod 3)[X]).natDegree ≤ 3 :=
    (natDegree_sub_le _ _).trans (by simp)
  -- but `α` has degree `4`
  set a : E := algebraMap (𝓞 E) E α
  have haA : ∀ β ∈ A, algebraMap (𝓞 E) E β ∈ IntermediateField.adjoin ℚ {a} := by
    intro β hβ
    induction hβ using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact IntermediateField.mem_adjoin_simple_self ℚ a
    | algebraMap z => rw [eq_intCast (algebraMap ℤ (𝓞 E)), map_intCast]; exact intCast_mem _ z
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hidxE : (idx : E) ≠ 0 := by exact_mod_cast hidx0
  have hmem : ∀ x : E, IsIntegral ℤ x → x ∈ IntermediateField.adjoin ℚ {a} := by
    intro x hx
    have h := haA _ (hidx (ofInt x hx))
    rw [map_mul, map_natCast, algebraMap_ofInt] at h
    have : x = (idx : E)⁻¹ * ((idx : E) * x) := by field_simp
    rw [this]
    exact mul_mem (inv_mem (natCast_mem _ idx)) h
  have htop : IntermediateField.adjoin ℚ {a} = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact hmem _ (isIntegral_of_sq (c := 7) (by rw [hs]; norm_num))
    · exact hmem _ (isIntegral_of_sq (c := 10) (by rw [ht]; norm_num))
  have haint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have h4 : (minpoly ℤ α).natDegree = 4 := by
    rw [← RingOfIntegers.minpoly_coe, ← (minpoly.monic (RingOfIntegers.isIntegral_coe α)).natDegree_map
      (algebraMap ℤ ℚ), ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe α),
      ← IntermediateField.adjoin.finrank haint, htop, IntermediateField.finrank_top', hE]
  omega

theorem sq_ne_zero_of_notMem {x : E} {c : ℤ} (hx : x ^ 2 = c) (hnot : x ∉ (algebraMap ℚ E).range) :
    (c : ℚ) ≠ 0 := by
  intro hc
  apply hnot
  refine ⟨0, ?_⟩
  have : x ^ 2 = 0 := by rw [hx, Int.cast_eq_zero.1 hc, Int.cast_zero]
  rw [map_zero, (pow_eq_zero_iff two_ne_zero).1 this]

section Maximality

/-- A `ℚ`-basis from a nonsingular change of coordinates of `1, s, t, st`. -/
noncomputable def basisOfMatrix (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) (P : Matrix (Fin 4) (Fin 4) ℚ)
    (hP : P.det ≠ 0) : Basis (Fin 4) ℚ E :=
  basisOfLinearIndependentOfCardEqFinrank
    (by_contra fun h ↦ by
      have h0 := Algebra.discr_zero_of_not_linearIndependent ℚ h
      rw [Algebra.discr_of_matrix_vecMul, discr_b0 hs ht hE hgen] at h0
      have hm0 : (m : ℚ) ≠ 0 := sq_ne_zero_of_notMem hs (b0_notMem_range hs ht hE hgen (i := 1) (by decide))
      have hn0 : (n : ℚ) ≠ 0 := sq_ne_zero_of_notMem ht (b0_notMem_range hs ht hE hgen (i := 2) (by decide))
      simp [hP, hm0, hn0] at h0 :
        LinearIndependent ℚ (Matrix.vecMul (b0 s t) (P.map (algebraMap ℚ E))))
    (by simp [hE])

theorem coe_basisOfMatrix (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) (P : Matrix (Fin 4) (Fin 4) ℚ)
    (hP : P.det ≠ 0) :
    ⇑(basisOfMatrix hs ht hE hgen P hP) = Matrix.vecMul (b0 s t) (P.map (algebraMap ℚ E)) := by
  simp [basisOfMatrix]

/-- If `disc(v) = Δ` and `Δ ∣ d_E`, then `v` is an integral basis and `d_E = Δ`. -/
theorem lattice_eq_top_of_dvd {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Basis ι ℚ E)
    (hv : ∀ i, IsIntegral ℤ (v i)) {Δ : ℤ} (hΔ : Algebra.discr ℚ (v : ι → E) = Δ)
    (hdvd : Δ ∣ discr E) : lattice v hv = ⊤ ∧ discr E = Δ := by
  have h := discr_eq_cardQuot_sq_mul v hv
  rw [hΔ] at h
  have hZ : Δ = ((lattice v hv).cardQuot : ℤ) ^ 2 * discr E := by exact_mod_cast h
  obtain ⟨j, hj⟩ := hdvd
  have hD : discr E ≠ 0 := discr_ne_zero E
  have hΔ0 : Δ ≠ 0 := by rintro rfl; simp at hj; exact hD hj
  have h1 : ((lattice v hv).cardQuot : ℤ) ^ 2 * j = 1 := by
    apply mul_left_cancel₀ hΔ0
    calc Δ * (((lattice v hv).cardQuot : ℤ) ^ 2 * j)
        = ((lattice v hv).cardQuot : ℤ) ^ 2 * (Δ * j) := by ring
      _ = Δ := by rw [← hj, ← hZ]
      _ = Δ * 1 := (mul_one _).symm
  have hc : ((lattice v hv).cardQuot : ℤ) ^ 2 = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h1
  have hc1 : (lattice v hv).cardQuot = 1 := by
    have : ((lattice v hv).cardQuot : ℤ) = 1 := by nlinarith [sq_nonneg ((lattice v hv).cardQuot : ℤ)]
    exact_mod_cast this
  refine ⟨Submodule.cardQuot_eq_one_iff.1 hc1, ?_⟩
  rw [hZ, hc1]; simp

/-- Packaged form: an explicit family `f` with `f = (1, s, t, st) · P`, integral entries, and
`det(P)² · 256 m² n² = Δ ∣ d_E` lifts to a `ℤ`-basis of `𝓞 E`, and `d_E = Δ`. -/
theorem exists_integralBasis (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) (P : Matrix (Fin 4) (Fin 4) ℚ)
    (hP : P.det ≠ 0) (f : Fin 4 → E)
    (hf : Matrix.vecMul (b0 s t) (P.map (algebraMap ℚ E)) = f)
    (hfi : ∀ j, IsIntegral ℤ (f j)) {Δ : ℤ}
    (hΔ : P.det ^ 2 * (256 * (m : ℚ) ^ 2 * (n : ℚ) ^ 2) = Δ) (hdvd : Δ ∣ discr E) :
    (∃ w : Fin 4 → 𝓞 E, (∀ j, algebraMap (𝓞 E) E (w j) = f j) ∧
      Submodule.span ℤ (Set.range w) = ⊤) ∧ discr E = Δ := by
  have hv : ∀ j, IsIntegral ℤ (basisOfMatrix hs ht hE hgen P hP j) := by
    rw [coe_basisOfMatrix, hf]; exact hfi
  obtain ⟨h1, h2⟩ := lattice_eq_top_of_dvd (basisOfMatrix hs ht hE hgen P hP) hv (Δ := Δ)
    (by rw [coe_basisOfMatrix, Algebra.discr_of_matrix_vecMul, discr_b0 hs ht hE hgen, hΔ]) hdvd
  refine ⟨⟨fun j ↦ ofInt _ (hv j), fun j ↦ ?_, h1⟩, h2⟩
  rw [algebraMap_ofInt, coe_basisOfMatrix, hf]

end Maximality

section Arith

/-- The arithmetic of a pair of squarefree integers: `m = g a`, `n = g b` with `g = gcd(m, n)`,
and `g, a, b` pairwise coprime, `k = a b`. -/
theorem arith (hm : Squarefree m) (hn : Squarefree n) {k : ℤ}
    (hk : m * n = (Int.gcd m n : ℤ) ^ 2 * k) :
    ∃ g a b : ℤ, 0 < g ∧ g = Int.gcd m n ∧ m = g * a ∧ n = g * b ∧ k = a * b ∧
      IsCoprime g a ∧ IsCoprime g b ∧ IsCoprime a b := by
  have hm0 : m ≠ 0 := by rintro rfl; exact not_squarefree_zero hm
  have hg : 0 < Int.gcd m n := Int.gcd_pos_of_ne_zero_left n hm0
  set g : ℤ := ((Int.gcd m n : ℕ) : ℤ) with hgdef
  have hg0 : 0 < g := by rw [hgdef]; exact_mod_cast hg
  obtain ⟨a, ha⟩ := Int.gcd_dvd_left (a := m) (b := n)
  obtain ⟨b, hb⟩ := Int.gcd_dvd_right (a := m) (b := n)
  rw [← hgdef] at ha hb
  have hab : k = a * b := by
    have : g ^ 2 * k = g ^ 2 * (a * b) := by rw [← hk, ha, hb]; ring
    exact mul_left_cancel₀ (by positivity) this
  have hcop : IsCoprime a b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := Int.gcd_div_gcd_div_gcd (i := m) (j := n) hg
    rwa [Int.ediv_eq_of_eq_mul_right hg0.ne' ha, Int.ediv_eq_of_eq_mul_right hg0.ne' hb] at this
  have hga : IsCoprime g a := (squarefree_mul_iff.1 (ha ▸ hm)).1.isCoprime
  have hgb : IsCoprime g b := (squarefree_mul_iff.1 (hb ▸ hn)).1.isCoprime
  exact ⟨g, a, b, hg0, rfl, ha, hb, hab, hga, hgb, hcop⟩

end Arith

section ThirdRoot

variable (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
  (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤)
include hs ht hE hgen

/-- The third square root `u = st / g`, with `u² = a b`, is irrational. -/
theorem third_sq {g a b : ℤ} (hg0 : 0 < g) (hma : m = g * a) (hnb : n = g * b) :
    (s * t / (g : E)) ^ 2 = ((a * b : ℤ) : E) ∧
      s * t / (g : E) ∉ (algebraMap ℚ E).range := by
  have hgE : (g : E) ≠ 0 := by exact_mod_cast hg0.ne'
  refine ⟨?_, ?_⟩
  · rw [div_pow, mul_pow, hs, ht, hma, hnb]; push_cast; field_simp
  · rintro ⟨q, hq⟩
    apply b0_notMem_range hs ht hE hgen (i := 3) (by decide)
    refine ⟨q * g, ?_⟩
    rw [map_mul, hq, map_intCast]
    simp only [b0]
    field_simp
    rfl

end ThirdRoot


/-- `((t + u) / 2)² = (t² + 2 t u + u²) / 4` with `t u = b s`: the half-sum `(√n + √k)/2`. -/
theorem halfSum_sq {g a b : ℤ} (hg0 : 0 < g) (hnb : n = g * b) (ht : t ^ 2 = n)
    (hu : (s * t / (g : E)) ^ 2 = ((a * b : ℤ) : E)) :
    ((t + s * t / (g : E)) / 2) ^ 2 = ((g * b + a * b : ℤ) : E) / 4 + (b : E) / 2 * s := by
  have hgE : (g : E) ≠ 0 := by exact_mod_cast hg0.ne'
  have htu : t * (s * t / (g : E)) = b * s := by
    rw [show t * (s * t / (g : E)) = s * t ^ 2 / g by ring, ht, hnb]; push_cast; field_simp
  have : ((t + s * t / (g : E)) / 2) ^ 2 =
      (t ^ 2 + 2 * (t * (s * t / (g : E))) + (s * t / (g : E)) ^ 2) / 4 := by ring
  rw [this, ht, htu, hu, hnb]; push_cast; ring

omit [NumberField E] in
theorem intCast_isIntegral (c : ℤ) : IsIntegral ℤ (c : E) := by
  rw [← eq_intCast (algebraMap ℤ E)]; exact isIntegral_algebraMap

omit [NumberField E] in
/-- Membership in `lattice v hv` is membership of the image in the `ℤ`-span of `v` inside `E`. -/
theorem mem_lattice_iff {ι : Type*} (v : ι → E) (hv : ∀ i, IsIntegral ℤ (v i)) (y : 𝓞 E) :
    y ∈ lattice v hv ↔ algebraMap (𝓞 E) E y ∈ Submodule.span ℤ (Set.range v) := by
  let φ : 𝓞 E →ₗ[ℤ] E := (IsScalarTower.toAlgHom ℤ (𝓞 E) E).toLinearMap
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective (𝓞 E) E
  have hmap : (lattice v hv).map φ = Submodule.span ℤ (Set.range v) := by
    rw [lattice, Submodule.map_span, ← Set.range_comp]; rfl
  rw [← hmap]
  constructor
  · intro h; exact Submodule.mem_map_of_mem h
  · rintro ⟨y', hy', heq⟩
    rwa [hφ heq] at hy'

/-- If the index formula reads `c² d_E = 4 Δ` and `Δ ∣ d_E`, then `c ∈ {1, 2}`. -/
theorem cardQuot_le_two {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Basis ι ℚ E)
    (hv : ∀ i, IsIntegral ℤ (v i)) {Δ : ℤ} (hΔ : Algebra.discr ℚ (v : ι → E) = 4 * Δ)
    (hdvd : Δ ∣ discr E) : (lattice v hv).cardQuot = 1 ∨ (lattice v hv).cardQuot = 2 := by
  have h := discr_eq_cardQuot_sq_mul v hv
  rw [hΔ] at h
  have hZ : 4 * Δ = ((lattice v hv).cardQuot : ℤ) ^ 2 * discr E := by exact_mod_cast h
  obtain ⟨j, hj⟩ := hdvd
  have hD : discr E ≠ 0 := discr_ne_zero E
  have hΔ0 : Δ ≠ 0 := by rintro rfl; simp at hj; exact hD hj
  set c : ℤ := ((lattice v hv).cardQuot : ℤ) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have h4 : c ^ 2 * j = 4 := by
    apply mul_left_cancel₀ hΔ0
    calc Δ * (c ^ 2 * j) = c ^ 2 * (Δ * j) := by ring
      _ = 4 * Δ := by rw [← hj, ← hZ]
      _ = Δ * 4 := by ring
  have hj0 : 0 < j := by
    rcases lt_trichotomy j 0 with hj' | hj' | hj'
    · nlinarith [sq_nonneg c]
    · rw [hj'] at h4; simp at h4
    · exact hj'
  have hc2 : c ≤ 2 := by nlinarith
  have hc1 : 1 ≤ c := by
    by_contra h'; have : c = 0 := by omega
    rw [this] at h4; simp at h4
  rcases (show c = 1 ∨ c = 2 by omega) with h | h
  · left; rw [hcdef] at h; exact_mod_cast h
  · right; rw [hcdef] at h; exact_mod_cast h

omit [NumberField E] in
/-- `θ = y - 1` is a root of the shifted quartic when `y² = 2Bq + B s` and `s² = m`. -/
theorem eis_root {y s : E} {B q m c2 c1 c0 : ℤ} (hy : y * y = 2 * B * q + (B : E) * s)
    (hs : s ^ 2 = m) (h2 : c2 = 6 - 4 * B * q) (h1 : c1 = 4 - 8 * B * q)
    (h0 : c0 = (1 - 2 * B * q) ^ 2 - B ^ 2 * m) :
    aeval (y - 1) (X ^ 4 + C 4 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 : ℤ[X]) = 0 := by
  simp only [map_add, map_mul, map_pow, aeval_X, Polynomial.aeval_C, map_ofNat]
  rw [h2, h1, h0]
  simp only [algebraMap_int_eq, eq_intCast]
  push_cast
  linear_combination (y * y - 2 * B * q + B * s) * hy + (B : E) ^ 2 * hs

section CaseA

variable (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
  (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤)
include hs ht hE hgen

/-- The `2`-adic heart of the case `m ≡ 3`, `n ≡ 2 (mod 4)`. Write `m = g (4q - g)`,
`n = 2 g B` with `g`, `B` odd, and `w = (√n + √k)/2`. Then `θ = w - 1` is `2`-Eisenstein, and
every algebraic integer `x` with `2x ∈ Λ = ℤ⟨1, √m, √n, w⟩` already lies in `Λ`. -/
theorem caseA_mem {g q B : ℤ} (hg0 : 0 < g) (hgo : Odd g) (hBo : Odd B)
    (hma : m = g * (4 * q - g)) (hnb : n = g * (2 * B))
    (h2 : ∀ x : E, IsIntegral ℤ x → (2 : ℤ) • x ∈
      Submodule.span ℤ (Set.range ![1, s, t, (t + s * t / (g : E)) / 2]))
    (x : E) (hx : IsIntegral ℤ x) :
    x ∈ Submodule.span ℤ (Set.range ![1, s, t, (t + s * t / (g : E)) / 2]) := by
  set w : E := (t + s * t / (g : E)) / 2 with hwdef
  set Λ := Submodule.span ℤ (Set.range ![1, s, t, w]) with hΛ
  have hgE : (g : E) ≠ 0 := by exact_mod_cast hg0.ne'
  have m1 : (1 : E) ∈ Λ := Submodule.subset_span ⟨0, rfl⟩
  have ms : s ∈ Λ := Submodule.subset_span ⟨1, rfl⟩
  have mt : t ∈ Λ := Submodule.subset_span ⟨2, rfl⟩
  have mw : w ∈ Λ := Submodule.subset_span ⟨3, rfl⟩
  have hs' : s ^ 2 = (g : E) * (4 * q - g) := by rw [hs, hma]; push_cast; ring
  have ht' : t ^ 2 = (g : E) * (2 * B) := by rw [ht, hnb]; push_cast; ring
  -- multiplication table by `w`
  have hW2 : w * w = (2 * B * q : ℤ) + (B : E) * s := by
    rw [hwdef]; field_simp; push_cast
    linear_combination ((g : E) ^ 2 + 2 * g * s + s ^ 2) * ht' + 2 * B * g * hs'
  have hW2' : w * w = 2 * B * q + (B : E) * s := by rw [hW2]; push_cast; ring
  have hWS : s * w = (g : E) * w + ((2 * q - g : ℤ) : E) * t := by
    rw [hwdef]; field_simp; push_cast
    linear_combination t * hs'
  have hWT : t * w = ((g * B : ℤ) : E) + (B : E) * s := by
    rw [hwdef]; field_simp; push_cast
    linear_combination ((g : E) + s) * ht'
  have zm : ∀ (c : ℤ) {y : E}, y ∈ Λ → (c : E) * y ∈ Λ := fun c y hy ↦ by
    rw [← zsmul_eq_mul]; exact Λ.smul_mem c hy
  have hmulw : ∀ y ∈ Λ, y * w ∈ Λ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · show 1 * w ∈ Λ; rw [one_mul]; exact mw
      · show s * w ∈ Λ; rw [hWS]; exact Λ.add_mem (zm g mw) (zm _ mt)
      · show t * w ∈ Λ; rw [hWT]
        exact Λ.add_mem (by simpa using zm (g * B) m1) (zm B ms)
      · show w * w ∈ Λ; rw [hW2]
        exact Λ.add_mem (by simpa using zm (2 * B * q) m1) (zm B ms)
    | zero => rw [zero_mul]; exact Λ.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact Λ.add_mem hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact Λ.smul_mem c hx
  set θ : E := w - 1 with hθdef
  set A := Algebra.adjoin ℤ ({θ} : Set E) with hAdef
  have hθΛ : ∀ p : ℤ[X], aeval θ p ∈ Λ := by
    intro p
    induction p using Polynomial.induction_on with
    | C c => simpa using zm c m1
    | add p r hp hr => rw [map_add]; exact Λ.add_mem hp hr
    | monomial j c h =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, hθdef, mul_sub, mul_one]
      exact Λ.sub_mem (hmulw _ h) h
  have hAΛ : ∀ y ∈ A, y ∈ Λ := by
    intro y hy
    rw [hAdef, Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨p, rfl⟩ := hy
    exact hθΛ p
  have hθA : θ ∈ A := Algebra.subset_adjoin rfl
  have hwA : w ∈ A := by
    have : w = θ + 1 := by rw [hθdef]; ring
    rw [this]; exact A.add_mem hθA A.one_mem
  set D : ℤ := B * (2 * q - g) with hDdef
  have hΛA : ∀ y ∈ Λ, (D : E) * y ∈ A := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · show (D : E) * 1 ∈ A; rw [mul_one]; exact intCast_mem A D
      · show (D : E) * s ∈ A
        have : (D : E) * s = ((2 * q - g : ℤ) : E) * (w * w - ((2 * B * q : ℤ) : E)) := by
          rw [hW2, hDdef]; push_cast; ring
        rw [this]
        exact A.mul_mem (intCast_mem A _) (A.sub_mem (A.mul_mem hwA hwA) (intCast_mem A _))
      · show (D : E) * t ∈ A
        have : (D : E) * t = (w * w - ((2 * B * q : ℤ) : E)) * w - ((g * B : ℤ) : E) * w := by
          rw [hDdef]; push_cast at hWS hW2 ⊢
          linear_combination (-(B : E)) * hWS - w * hW2
        rw [this]
        exact A.sub_mem (A.mul_mem (A.sub_mem (A.mul_mem hwA hwA) (intCast_mem A _)) hwA)
          (A.mul_mem (intCast_mem A _) hwA)
      · show (D : E) * w ∈ A; exact A.mul_mem (intCast_mem A D) hwA
    | zero => rw [mul_zero]; exact A.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact A.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact A.smul_mem hx c
  -- integrality and generation
  have hsint : IsIntegral ℤ s := isIntegral_of_sq hs
  have hwint : IsIntegral ℤ w := by
    refine IsIntegral.of_pow two_pos ?_
    rw [sq, hW2]
    exact (intCast_isIntegral _).add ((intCast_isIntegral B).mul hsint)
  have hθint : IsIntegral ℤ θ := hwint.sub isIntegral_one
  have hθq : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  have hBE : (B : E) ≠ 0 := by
    have : B ≠ 0 := by rintro rfl; simp at hBo
    exact_mod_cast this
  have hrE : ((2 * q - g : ℤ) : E) ≠ 0 := by
    have : 2 * q - g ≠ 0 := by
      intro h; obtain ⟨g', hg'⟩ := hgo; omega
    exact_mod_cast this
  have hF : IntermediateField.adjoin ℚ {θ} = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    set F := IntermediateField.adjoin ℚ {θ}
    have hwF : w ∈ F := by
      have : w = θ + 1 := by rw [hθdef]; ring
      rw [this]; exact add_mem (IntermediateField.mem_adjoin_simple_self ℚ θ) (one_mem F)
    have hsF : s ∈ F := by
      have : s = (w * w - ((2 * B * q : ℤ) : E)) / (B : E) := by
        rw [hW2]; field_simp; ring
      rw [this]
      exact div_mem (sub_mem (mul_mem hwF hwF) (intCast_mem F _)) (intCast_mem F B)
    have htF : t ∈ F := by
      have : t = (s * w - (g : E) * w) / ((2 * q - g : ℤ) : E) := by
        rw [hWS]; field_simp; ring
      rw [this]
      exact div_mem (sub_mem (mul_mem hsF hwF) (mul_mem (intCast_mem F g) hwF)) (intCast_mem F _)
    rintro x (rfl | rfl)
    · exact hsF
    · exact htF
  have hθtop : Algebra.adjoin ℚ {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθq.isAlgebraic, hF]; rfl
  let PB := PowerBasis.ofAdjoinEqTop hθq hθtop
  -- the Eisenstein polynomial
  obtain ⟨c2, hc2⟩ : ∃ c, c = 6 - 4 * B * q := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c, c = 4 - 8 * B * q := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c, c = (1 - 2 * B * q) ^ 2 - B ^ 2 * m := ⟨_, rfl⟩
  set f1 : ℤ[X] := X ^ 4 + C 4 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 with hf1def
  have hroot : aeval θ f1 = 0 := by
    rw [hθdef, hf1def]; exact eis_root hW2' hs hc2 hc1 hc0
  have hdim : (minpoly ℚ θ).natDegree = 4 := by
    rw [← PowerBasis.ofAdjoinEqTop_dim hθq hθtop, ← PowerBasis.finrank, hE]
  have hdegZ : (minpoly ℤ θ).natDegree = 4 := by
    rw [← hdim, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθint,
      (minpoly.monic hθint).natDegree_map]
  have hf1mon : f1.Monic := by rw [hf1def]; monicity!
  have hf1deg : f1.natDegree ≤ 4 := by rw [hf1def]; compute_degree!
  have hmin : minpoly ℤ θ = f1 := (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hθint) hf1mon
    (minpoly.isIntegrallyClosed_dvd hθint hroot) (by rw [hdegZ]; exact hf1deg)).symm
  have hf1nd : f1.natDegree = 4 := hmin ▸ hdegZ
  have hDodd : Odd D := by
    obtain ⟨g', hg'⟩ := hgo
    exact Int.odd_mul.2 ⟨hBo, ⟨q - g' - 1, by rw [hg']; ring⟩⟩
  obtain ⟨B', hB'⟩ := hBo
  obtain ⟨g', hg'⟩ := hgo
  have hc0K : c0 = 2 + 4 * (-B * q + B ^ 2 * q ^ 2 - B ^ 2 * g * q +
      (2 * B' * g' + B' + g') ^ 2 + (2 * B' * g' + B' + g')) := by
    rw [hc0, hma, hB', hg']; ring
  have hei : (minpoly ℤ PB.gen).IsEisensteinAt (Submodule.span ℤ {(2 : ℤ)}) := by
    show (minpoly ℤ θ).IsEisensteinAt _
    rw [hmin]
    refine ⟨?_, ?_, ?_⟩
    · rw [hf1mon.leadingCoeff]
      show (1 : ℤ) ∉ Ideal.span {2}
      rw [Ideal.mem_span_singleton]; norm_num
    · intro j hj
      rw [hf1nd] at hj
      show _ ∈ Ideal.span {2}
      rw [Ideal.mem_span_singleton]
      interval_cases j <;>
        simp only [hf1def, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num
      · rw [hc0K]; exact ⟨1 + 2 * (-B * q + B ^ 2 * q ^ 2 - B ^ 2 * g * q +
          (2 * B' * g' + B' + g') ^ 2 + (2 * B' * g' + B' + g')), by ring⟩
      · rw [hc1]; exact ⟨2 - 4 * B * q, by ring⟩
      · rw [hc2]; exact ⟨3 - 2 * B * q, by ring⟩
    · show _ ∉ Ideal.span {2} ^ 2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp only [hf1def, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
      rw [hc0K]; omega
  have hD2 : (2 : ℤ) • ((D : E) * x) ∈ A := by rw [← mul_smul_comm]; exact hΛA _ (h2 x hx)
  have hDxint : IsIntegral ℤ ((D : E) * x) := (intCast_isIntegral D).mul hx
  have hDx : (D : E) * x ∈ A :=
    mem_adjoin_of_smul_prime_smul_of_minpoly_isEisensteinAt (B := PB) Int.prime_two hθint hDxint
      hD2 hei
  have hDxΛ := hAΛ _ hDx
  obtain ⟨u, v, huv⟩ := Int.isCoprime_two_right.2 hDodd
  have huvE : (u : E) * D + v * 2 = 1 := by
    have := congrArg (Int.cast : ℤ → E) huv; push_cast at this; exact this
  have hxe : x = (u : E) * ((D : E) * x) + (v : E) * ((2 : ℤ) • x) := by
    rw [zsmul_eq_mul]; push_cast; linear_combination (-x) * huvE
  rw [hxe]
  exact Λ.add_mem (zm u hDxΛ) (zm v (h2 x hx))
end CaseA

theorem mod_four_cases (x : ℤ) : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega

end Aux.ch2_biquad

variable {E : Type*} [Field E] [NumberField E] {m n : ℤ} {s t : E}

open Aux.ch2_biquad in
/-- **`X16`** — Marcus, Ex. 2.42 (pp. 36–37), case `m ≡ n ≡ 1 (mod 4)`.
Let `E = ℚ(√m, √n)` be biquadratic (`m, n` squarefree, `[E : ℚ] = 4`), `g = gcd(m, n)` and
`k = mn / g²` (the third squarefree radicand). If `m ≡ n ≡ 1 (mod 4)`, then
`1, (1+√m)/2, (1+√n)/2, (1+√m)/2 · (1+√k)/2` (with `√k = √m √n / g`) is an integral basis of
`𝓞 E`, and `d_E = m n k`. -/
theorem X16.integralBasis_one_one (hm : Squarefree m) (hn : Squarefree n) {k : ℤ}
    (hk : m * n = (Int.gcd m n : ℤ) ^ 2 * k) (hm4 : m % 4 = 1) (hn4 : n % 4 = 1)
    (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) :
    (∃ w : Fin 4 → 𝓞 E, (∀ j, algebraMap (𝓞 E) E (w j) =
        ![1, (1 + s) / 2, (1 + t) / 2,
          (1 + s) / 2 * ((1 + s * t / ((Int.gcd m n : ℤ) : E)) / 2)] j) ∧
      Submodule.span ℤ (Set.range w) = ⊤) ∧ NumberField.discr E = m * n * k := by
  obtain ⟨g, a, b, hg0, hgd, hma, hnb, hkab, hga, hgb, hab⟩ := arith hm hn hk
  have hgE' : (((Int.gcd m n : ℕ) : ℤ) : E) = (g : E) := by rw [hgd]
  rw [hgE']
  obtain ⟨hu, hunot⟩ := third_sq hs ht hE hgen hg0 hma hnb
  have hgE : (g : E) ≠ 0 := by exact_mod_cast hg0.ne'
  have hgQ : (g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hk4 : (a * b) % 4 = 1 := by
    have h1 := Int.mul_emod g a 4
    have h2 := Int.mul_emod g b 4
    have h3 := Int.mul_emod a b 4
    rw [← hma] at h1; rw [← hnb] at h2
    rcases mod_four_cases g with hg | hg | hg | hg <;>
    rcases mod_four_cases a with ha | ha | ha | ha <;>
    rcases mod_four_cases b with hb | hb | hb | hb <;>
    simp only [hg, ha, hb] at h1 h2 h3 <;> omega
  set P : Matrix (Fin 4) (Fin 4) ℚ :=
    !![1, 1/2, 1/2, 1/4; 0, 1/2, 0, 1/4; 0, 0, 1/2, (a : ℚ) / 4; 0, 0, 0, 1 / (4 * g)] with hPdef
  have hdet : P.det = 1 / (16 * g) := by
    rw [hPdef, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero]
    field_simp
    ring
  have hP : P.det ≠ 0 := by rw [hdet]; positivity
  have hs' : s ^ 2 = algebraMap ℤ E m := by rw [hs]; simp
  have ht' : t ^ 2 = algebraMap ℤ E n := by rw [ht]; simp
  have hu' : (s * t / g) ^ 2 = algebraMap ℤ E (a * b) := by rw [hu]; simp
  have i1 := TauCeti.isIntegral_one_add_div_two_of_sq_eq hs' hm4
  have i2 := TauCeti.isIntegral_one_add_div_two_of_sq_eq ht' hn4
  have i3 := TauCeti.isIntegral_one_add_div_two_of_sq_eq hu' hk4
  refine exists_integralBasis hs ht hE hgen P hP _ ?_ ?_ (Δ := m * n * k) ?_ ?_
  · funext j
    fin_cases j <;>
      simp [hPdef, Matrix.vecMul, dotProduct, Fin.sum_univ_four, b0]
    all_goals field_simp
    have hsga : s ^ 2 = (g : E) * a := by rw [hs, hma]; push_cast; ring
    linear_combination (-4 * t) * hsga
  · intro j
    fin_cases j
    · exact isIntegral_one
    · exact i1
    · exact i2
    · exact i1.mul i3
  · rw [hdet, hma, hnb, hkab]; push_cast; field_simp; ring
  · have d1 := fundDisc_sq_dvd hE hs hm (b0_notMem_range hs ht hE hgen (i := 1) (by decide))
    have d2 := fundDisc_sq_dvd hE ht hn (b0_notMem_range hs ht hE hgen (i := 2) (by decide))
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hm4] at d1
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hn4] at d2
    have hb2 : b ^ 2 ∣ discr E := (pow_dvd_pow_of_dvd ⟨g, by rw [hnb]; ring⟩ 2).trans d2
    have hcop : IsCoprime (m ^ 2) (b ^ 2) := by
      rw [hma]; exact (hgb.mul_left hab).pow
    have := hcop.mul_dvd d1 hb2
    convert this using 1
    rw [hma, hnb, hkab]; ring


open Aux.ch2_biquad in
/-- **`X16`** — Marcus, Ex. 2.42 (pp. 36–37), case `m ≡ 1`, `n ≢ 1 (mod 4)`.
With `E = ℚ(√m, √n)`, `g = gcd(m, n)`, `k = mn / g²` as before: if `m ≡ 1` but `n ≢ 1 (mod 4)`,
then `1, (1+√m)/2, √n, (√n+√k)/2` is an integral basis of `𝓞 E` and `d_E = 16 m n k`. -/
theorem X16.integralBasis_one_ne (hm : Squarefree m) (hn : Squarefree n) {k : ℤ}
    (hk : m * n = (Int.gcd m n : ℤ) ^ 2 * k) (hm4 : m % 4 = 1) (hn4 : n % 4 ≠ 1)
    (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) :
    (∃ w : Fin 4 → 𝓞 E, (∀ j, algebraMap (𝓞 E) E (w j) =
        ![1, (1 + s) / 2, t, (t + s * t / ((Int.gcd m n : ℤ) : E)) / 2] j) ∧
      Submodule.span ℤ (Set.range w) = ⊤) ∧ NumberField.discr E = 16 * m * n * k := by
  obtain ⟨g, a, b, hg0, hgd, hma, hnb, hkab, hga, hgb, hab⟩ := arith hm hn hk
  have hgE' : (((Int.gcd m n : ℕ) : ℤ) : E) = (g : E) := by rw [hgd]
  rw [hgE']
  obtain ⟨hu, hunot⟩ := third_sq hs ht hE hgen hg0 hma hnb
  have hgE : (g : E) ≠ 0 := by exact_mod_cast hg0.ne'
  have hgQ : (g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hc4 : 4 ∣ b * (g + a - 2) := by
    have h1 := Int.mul_emod g a 4
    rw [← hma, hm4] at h1
    have : (g + a - 2) % 4 = 0 := by
      rcases mod_four_cases g with hg | hg | hg | hg <;>
      rcases mod_four_cases a with ha | ha | ha | ha <;>
      simp only [hg, ha] at h1 <;> omega
    exact Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero this) b
  obtain ⟨c, hc⟩ := hc4
  set P : Matrix (Fin 4) (Fin 4) ℚ :=
    !![1, 1/2, 0, 0; 0, 1/2, 0, 0; 0, 0, 1, 1/2; 0, 0, 0, 1 / (2 * g)] with hPdef
  have hdet : P.det = 1 / (4 * g) := by
    rw [hPdef, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero]
    field_simp
    norm_num
  have hP : P.det ≠ 0 := by rw [hdet]; positivity
  have hs' : s ^ 2 = algebraMap ℤ E m := by rw [hs]; simp
  have i1 := TauCeti.isIntegral_one_add_div_two_of_sq_eq hs' hm4
  have i2 : IsIntegral ℤ t := isIntegral_of_sq ht
  have i3 : IsIntegral ℤ ((t + s * t / (g : E)) / 2) := by
    refine IsIntegral.of_pow two_pos ?_
    have hw : ((t + s * t / (g : E)) / 2) ^ 2 = (c : E) + (b : E) * ((1 + s) / 2) := by
      rw [halfSum_sq hg0 hnb ht hu]
      have hcE : (b : E) * (g + a - 2) = 4 * c := by exact_mod_cast hc
      push_cast
      linear_combination (1 / 4 : E) * hcE
    rw [hw]
    exact (intCast_isIntegral c).add
      ((intCast_isIntegral b).mul i1)
  refine exists_integralBasis hs ht hE hgen P hP _ ?_ ?_ (Δ := 16 * m * n * k) ?_ ?_
  · funext j
    fin_cases j <;>
      simp [hPdef, Matrix.vecMul, dotProduct, Fin.sum_univ_four, b0]
    all_goals field_simp
  · intro j
    fin_cases j
    · exact isIntegral_one
    · exact i1
    · exact i2
    · exact i3
  · rw [hdet, hma, hnb, hkab]; push_cast; field_simp; ring
  · have d1 := fundDisc_sq_dvd hE hs hm (b0_notMem_range hs ht hE hgen (i := 1) (by decide))
    have d2 := fundDisc_sq_dvd hE ht hn (b0_notMem_range hs ht hE hgen (i := 2) (by decide))
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hm4] at d1
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one hn4] at d2
    have ha2 : a ^ 2 ∣ discr E := (pow_dvd_pow_of_dvd ⟨g, by rw [hma]; ring⟩ 2).trans d1
    have hodd : Odd a := by
      have hmo : Odd m := Int.odd_iff.2 (by omega)
      rw [hma] at hmo; exact (Int.odd_mul.1 hmo).2
    have hcop : IsCoprime ((4 * n) ^ 2) (a ^ 2) := by
      refine IsCoprime.pow ?_
      rw [hnb, show (4 : ℤ) = 2 ^ 2 by norm_num]
      exact (Int.isCoprime_two_left.2 hodd).pow_left.mul_left
        (IsCoprime.mul_left hga hab.symm)
    have := hcop.mul_dvd d2 ha2
    convert this using 1
    rw [hma, hnb, hkab]; ring

open Aux.ch2_biquad in
/-- **`X16`** — Marcus, Ex. 2.42 (pp. 36–37), case `m ≡ 3`, `n ≡ 2 (mod 4)`.
With `E = ℚ(√m, √n)`, `g = gcd(m, n)`, `k = mn / g²`: if `m ≡ 3`, `n ≡ 2 (mod 4)` (so that none
of `m, n, k` is `≡ 1 (mod 4)`), then `1, √m, √n, (√n+√k)/2` is an integral basis of `𝓞 E` and
`d_E = 64 m n k`. Maximality at `2` uses the `2`-Eisenstein generator `(√n+√k)/2 - 1`. -/
theorem X16.integralBasis_three_two (hm : Squarefree m) (hn : Squarefree n) {k : ℤ}
    (hk : m * n = (Int.gcd m n : ℤ) ^ 2 * k) (hm4 : m % 4 = 3) (hn4 : n % 4 = 2)
    (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) :
    (∃ w : Fin 4 → 𝓞 E, (∀ j, algebraMap (𝓞 E) E (w j) =
        ![1, s, t, (t + s * t / ((Int.gcd m n : ℤ) : E)) / 2] j) ∧
      Submodule.span ℤ (Set.range w) = ⊤) ∧ NumberField.discr E = 64 * m * n * k := by
  obtain ⟨g, a, b, hg0, hgd, hma, hnb, hkab, hga, hgb, hab⟩ := arith hm hn hk
  have hgE' : (((Int.gcd m n : ℕ) : ℤ) : E) = (g : E) := by rw [hgd]
  rw [hgE']
  obtain ⟨hu, hunot⟩ := third_sq hs ht hE hgen hg0 hma hnb
  have hgE : (g : E) ≠ 0 := by exact_mod_cast hg0.ne'
  have hgQ : (g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hmo : Odd m := Int.odd_iff.2 (by omega)
  have hodd : Odd g ∧ Odd a := by rw [hma] at hmo; exact Int.odd_mul.1 hmo
  have hbe : Even b := by
    have hne : Even n := Int.even_iff.2 (by omega)
    rw [hnb] at hne
    rcases Int.even_mul.1 hne with h | h
    · exact absurd h (Int.not_even_iff_odd.2 hodd.1)
    · exact h
  obtain ⟨b', hb'⟩ := hbe
  have hc4 : 4 ∣ b * (g + a) := by
    have h1 := Int.mul_emod g a 4
    rw [← hma, hm4] at h1
    have : (g + a) % 4 = 0 := by
      rcases mod_four_cases g with hg | hg | hg | hg <;>
      rcases mod_four_cases a with ha | ha | ha | ha <;>
      simp only [hg, ha] at h1 <;> omega
    exact Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero this) b
  obtain ⟨c, hc⟩ := hc4
  have i3 : IsIntegral ℤ ((t + s * t / (g : E)) / 2) := by
    refine IsIntegral.of_pow two_pos ?_
    have hw : ((t + s * t / (g : E)) / 2) ^ 2 = (c : E) + (b' : E) * s := by
      rw [halfSum_sq hg0 hnb ht hu]
      have hcE : (b : E) * (g + a) = 4 * c := by exact_mod_cast hc
      have hbE : (b : E) = b' + b' := by exact_mod_cast hb'
      push_cast
      linear_combination (1 / 4 : E) * hcE + (s / 2) * hbE
    rw [hw]
    exact (intCast_isIntegral c).add
      ((intCast_isIntegral b').mul (isIntegral_of_sq hs))
  set P : Matrix (Fin 4) (Fin 4) ℚ :=
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1/2; 0, 0, 0, 1 / (2 * g)] with hPdef
  have hdet : P.det = 1 / (2 * g) := by
    rw [hPdef, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero]
  have hP : P.det ≠ 0 := by rw [hdet]; positivity
  have hf : Matrix.vecMul (b0 s t) (P.map (algebraMap ℚ E)) =
      ![1, s, t, (t + s * t / (g : E)) / 2] := by
    funext j
    fin_cases j <;>
      simp [hPdef, Matrix.vecMul, dotProduct, Fin.sum_univ_four, b0]
    field_simp
  have hv : ∀ j, IsIntegral ℤ (basisOfMatrix hs ht hE hgen P hP j) := by
    rw [coe_basisOfMatrix, hf]
    intro j
    fin_cases j
    · exact isIntegral_one
    · exact isIntegral_of_sq hs
    · exact isIntegral_of_sq ht
    · exact i3
  set v := basisOfMatrix hs ht hE hgen P hP with hvdef
  have hdv : Algebra.discr ℚ (v : Fin 4 → E) = 4 * (16 * m * n * k : ℤ) := by
    rw [hvdef, coe_basisOfMatrix, Algebra.discr_of_matrix_vecMul, discr_b0 hs ht hE hgen, hdet,
      hma, hnb, hkab]; push_cast; field_simp; ring
  have hdvd : 16 * m * n * k ∣ discr E := by
    have d1 := fundDisc_sq_dvd hE hs hm (b0_notMem_range hs ht hE hgen (i := 1) (by decide))
    have d2 := fundDisc_sq_dvd hE ht hn (b0_notMem_range hs ht hE hgen (i := 2) (by decide))
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)] at d1
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)] at d2
    have ha2 : a ^ 2 ∣ discr E :=
      (pow_dvd_pow_of_dvd ⟨4 * g, by rw [hma]; ring⟩ 2).trans d1
    have hcop : IsCoprime ((4 * n) ^ 2) (a ^ 2) := by
      refine IsCoprime.pow ?_
      rw [hnb, show (4 : ℤ) = 2 ^ 2 by norm_num]
      exact (Int.isCoprime_two_left.2 hodd.2).pow_left.mul_left
        (IsCoprime.mul_left hga hab.symm)
    have := hcop.mul_dvd d2 ha2
    convert this using 1
    rw [hma, hnb, hkab]; ring
  have hc12 := cardQuot_le_two v hv hdv hdvd
  have hspan : ∀ x : 𝓞 E, x ∈ lattice v hv ↔
      algebraMap (𝓞 E) E x ∈ Submodule.span ℤ (Set.range ![1, s, t, (t + s * t / (g : E)) / 2]) := by
    intro x; rw [mem_lattice_iff]; rw [hvdef, coe_basisOfMatrix, hf]
  -- the parameters of the `2`-adic argument
  have hga4 : (g + a) % 4 = 0 := by
    have h1 := Int.mul_emod g a 4
    rw [← hma, hm4] at h1
    rcases mod_four_cases g with hg | hg | hg | hg <;>
    rcases mod_four_cases a with ha | ha | ha | ha <;>
    simp only [hg, ha] at h1 <;> omega
  obtain ⟨q, hq⟩ : ∃ q, g + a = 4 * q := ⟨(g + a) / 4, by omega⟩
  have hBo : Odd b' := by
    have hn2 : n = 2 * (g * b') := by rw [hnb, hb']; ring
    have : Odd (g * b') := by
      generalize g * b' = P at hn2; exact Int.odd_iff.2 (by omega)
    exact (Int.odd_mul.1 this).2
  have h2 : ∀ x : E, IsIntegral ℤ x → (2 : ℤ) • x ∈
      Submodule.span ℤ (Set.range ![1, s, t, (t + s * t / (g : E)) / 2]) := by
    intro x hx
    have hmem := (hspan _).1 (nsmul_cardQuot_mem v hv (ofInt x hx))
    rw [map_nsmul, algebraMap_ofInt] at hmem
    rcases hc12 with h | h
    · rw [h, one_smul] at hmem; exact Submodule.smul_mem _ 2 hmem
    · rw [h] at hmem; rwa [two_zsmul, ← two_nsmul]
  have htop : lattice v hv = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    rw [hspan]
    exact caseA_mem hs ht hE hgen hg0 hodd.1 hBo (by rw [hma, show a = 4 * q - g by omega])
      (by rw [hnb, hb']; ring) h2 _ (RingOfIntegers.isIntegral_coe x)
  have hc1 : (lattice v hv).cardQuot = 1 := Submodule.cardQuot_eq_one_iff.2 htop
  refine ⟨⟨fun j ↦ ofInt _ (hv j), fun j ↦ ?_, htop⟩, ?_⟩
  · rw [algebraMap_ofInt, hvdef, coe_basisOfMatrix, hf]
  · have h := discr_eq_cardQuot_sq_mul v hv
    rw [hdv, hc1] at h
    have : ((4 * (16 * m * n * k) : ℤ) : ℚ) = (discr E : ℚ) := by push_cast at h ⊢; linarith
    have := Int.cast_injective (α := ℚ) this
    rw [← this]; ring

namespace Aux.ch2_biquad

/-- Relabelling: with `u = √m√n / g`, the same field is `ℚ(√k, √m)`, and the pair `(k, m)`
satisfies the standing hypotheses with third radicand `n`. -/
theorem relabel (hm : Squarefree m) (hn : Squarefree n) {k : ℤ}
    (hk : m * n = (Int.gcd m n : ℤ) ^ 2 * k) (hs : s ^ 2 = m) (ht : t ^ 2 = n)
    (hE : finrank ℚ E = 4) (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) :
    Squarefree k ∧ k * m = (Int.gcd k m : ℤ) ^ 2 * n ∧
      (s * t / ((Int.gcd m n : ℤ) : E)) ^ 2 = k ∧
      IntermediateField.adjoin ℚ {s * t / ((Int.gcd m n : ℤ) : E), s} = ⊤ := by
  obtain ⟨g, a, b, hg0, hgd, hma, hnb, hkab, hga, hgb, hab⟩ := arith hm hn hk
  have hgE : (g : E) ≠ 0 := by exact_mod_cast hg0.ne'
  have hgd' : (((Int.gcd m n : ℕ) : ℤ) : E) = (g : E) := by rw [hgd]
  rw [hgd']
  obtain ⟨hu, -⟩ := third_sq hs ht hE hgen hg0 hma hnb
  have hm0 : m ≠ 0 := by rintro rfl; exact not_squarefree_zero hm
  have hsqa : Squarefree a := Squarefree.of_mul_right (hma ▸ hm)
  have hsqb : Squarefree b := Squarefree.of_mul_right (hnb ▸ hn)
  refine ⟨hkab ▸ squarefree_mul_iff.2 ⟨hab.isRelPrime, hsqa, hsqb⟩, ?_, by rw [hu, hkab], ?_⟩
  · have hgcd : (Int.gcd k m : ℤ) = |a| := by
      rw [hkab, hma, show a * b = b * a by ring, Int.gcd_mul_right,
        Int.isCoprime_iff_gcd_eq_one.1 hgb.symm, one_mul, Int.natCast_natAbs]
    rw [hgcd, sq_abs, hkab, hma, hnb]; ring
  · have hmE : (m : E) ≠ 0 := by exact_mod_cast hm0
    have ht_eq : t = (g : E) / m * (s * t / (g : E) * s) := by
      field_simp; rw [← hs]
    set u := s * t / (g : E)
    have huF : u ∈ IntermediateField.adjoin ℚ {u, s} := IntermediateField.subset_adjoin ℚ _ (by simp)
    have hsF : s ∈ IntermediateField.adjoin ℚ {u, s} := IntermediateField.subset_adjoin ℚ _ (by simp)
    have htF : t ∈ IntermediateField.adjoin ℚ {u, s} := by
      rw [ht_eq]
      exact mul_mem (div_mem (intCast_mem _ g) (intCast_mem _ m)) (mul_mem huF hsF)
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact hsF
    · exact htF

end Aux.ch2_biquad

open Aux.ch2_biquad in
/-- **`X16`** — Marcus, Ex. 2.42 (pp. 36–37), case `m ≡ n ≡ 3 (mod 4)`.
Here `k = mn / g² ≡ 1 (mod 4)`, and the field is also `ℚ(√k, √m)` with `√k = √m √n / g`;
with `h = gcd(k, m)`, `1, (1+√k)/2, √m, (√m + √k √m / h)/2` is an integral basis of `𝓞 E` and
`d_E = 16 k m n`. -/
theorem X16.integralBasis_three_three (hm : Squarefree m) (hn : Squarefree n) {k : ℤ}
    (hk : m * n = (Int.gcd m n : ℤ) ^ 2 * k) (hm4 : m % 4 = 3) (hn4 : n % 4 = 3)
    (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) :
    let u := s * t / ((Int.gcd m n : ℤ) : E)
    (∃ w : Fin 4 → 𝓞 E, (∀ j, algebraMap (𝓞 E) E (w j) =
        ![1, (1 + u) / 2, s, (s + u * s / ((Int.gcd k m : ℤ) : E)) / 2] j) ∧
      Submodule.span ℤ (Set.range w) = ⊤) ∧ NumberField.discr E = 16 * k * m * n := by
  intro u
  obtain ⟨hsqk, hk', hu2, hgen'⟩ := relabel hm hn hk hs ht hE hgen
  obtain ⟨g, a, b, -, -, hma, hnb, hkab, -, -, -⟩ := arith hm hn hk
  have hk4 : k % 4 = 1 := by
    have h1 := Int.mul_emod g a 4
    have h2 := Int.mul_emod g b 4
    have h3 := Int.mul_emod a b 4
    rw [← hma, hm4] at h1; rw [← hnb, hn4] at h2; rw [← hkab] at h3
    rcases mod_four_cases g with hg | hg | hg | hg <;>
    rcases mod_four_cases a with ha | ha | ha | ha <;>
    rcases mod_four_cases b with hb | hb | hb | hb <;>
    simp only [hg, ha, hb] at h1 h2 h3 <;> omega
  exact X16.integralBasis_one_ne hsqk hm hk' hk4 (by omega) hu2 hs hE hgen'

open Aux.ch2_biquad in
/-- **`X16`** — Marcus, Ex. 2.42 (pp. 36–37), case `m ≡ n ≡ 2`, `k ≡ 1 (mod 4)`.
Relabelling to the pair `(k, m)` (`√k = √m √n / g`, `h = gcd(k, m)`):
`1, (1+√k)/2, √m, (√m + √k √m / h)/2` is an integral basis of `𝓞 E` and `d_E = 16 k m n`. -/
theorem X16.integralBasis_two_two_one (hm : Squarefree m) (hn : Squarefree n) {k : ℤ}
    (hk : m * n = (Int.gcd m n : ℤ) ^ 2 * k) (hm4 : m % 4 = 2) (hk4 : k % 4 = 1)
    (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) :
    let u := s * t / ((Int.gcd m n : ℤ) : E)
    (∃ w : Fin 4 → 𝓞 E, (∀ j, algebraMap (𝓞 E) E (w j) =
        ![1, (1 + u) / 2, s, (s + u * s / ((Int.gcd k m : ℤ) : E)) / 2] j) ∧
      Submodule.span ℤ (Set.range w) = ⊤) ∧ NumberField.discr E = 16 * k * m * n := by
  intro u
  obtain ⟨hsqk, hk', hu2, hgen'⟩ := relabel hm hn hk hs ht hE hgen
  exact X16.integralBasis_one_ne hsqk hm hk' hk4 (by omega) hu2 hs hE hgen'

open Aux.ch2_biquad in
/-- **`X16`** — Marcus, Ex. 2.42 (pp. 36–37), case `m ≡ n ≡ 2`, `k ≡ 3 (mod 4)`.
Relabelling to the pair `(k, m)` (`√k = √m √n / g`, `h = gcd(k, m)`):
`1, √k, √m, (√m + √k √m / h)/2` is an integral basis of `𝓞 E` and `d_E = 64 k m n`. -/
theorem X16.integralBasis_two_two_three (hm : Squarefree m) (hn : Squarefree n) {k : ℤ}
    (hk : m * n = (Int.gcd m n : ℤ) ^ 2 * k) (hm4 : m % 4 = 2) (hk4 : k % 4 = 3)
    (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) :
    let u := s * t / ((Int.gcd m n : ℤ) : E)
    (∃ w : Fin 4 → 𝓞 E, (∀ j, algebraMap (𝓞 E) E (w j) =
        ![1, u, s, (s + u * s / ((Int.gcd k m : ℤ) : E)) / 2] j) ∧
      Submodule.span ℤ (Set.range w) = ⊤) ∧ NumberField.discr E = 64 * k * m * n := by
  intro u
  obtain ⟨hsqk, hk', hu2, hgen'⟩ := relabel hm hn hk hs ht hE hgen
  exact X16.integralBasis_three_two hsqk hm hk' hk4 hm4 hu2 hs hE hgen'


/-- **`X13`** — Marcus, Ex. 2.29–2.30 (pp. 32–33), Ex. 2.29, case `m ≡ n ≡ 1 (mod 4)`.
For coprime squarefree `m ≡ n ≡ 1 (mod 4)` (coprime quadratic discriminants `m`, `n`),
`1, (1+√m)/2, (1+√n)/2, (1+√m)/2 · (1+√m√n)/2` is an integral basis of `𝓞 E` for `E = ℚ(√m, √n)`, and `d_E = m² n²`. -/
theorem X13.integralBasis_coprime_one_one (hm : Squarefree m) (hn : Squarefree n)
    (hmn : IsCoprime m n) (hm4 : m % 4 = 1) (hn4 : n % 4 = 1)
    (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) :
    (∃ w : Fin 4 → 𝓞 E, (∀ j, algebraMap (𝓞 E) E (w j) =
        ![1, (1 + s) / 2, (1 + t) / 2, (1 + s) / 2 * ((1 + s * t) / 2)] j) ∧
      Submodule.span ℤ (Set.range w) = ⊤) ∧ NumberField.discr E = m ^ 2 * n ^ 2 := by
  have hg : Int.gcd m n = 1 := Int.isCoprime_iff_gcd_eq_one.1 hmn
  have h := X16.integralBasis_one_one hm hn (k := m * n) (by rw [hg]; ring) hm4 hn4 hs ht hE hgen
  rw [hg] at h
  simp only [Nat.cast_one, Int.cast_one, div_one] at h
  exact ⟨h.1, by rw [h.2]; ring⟩

/-- **`X13`** — Marcus, Ex. 2.29–2.30 (pp. 32–33), Ex. 2.29, case `m ≡ 1`, `n ≢ 1 (mod 4)`.
For coprime squarefree `m ≡ 1`, `n ≢ 1 (mod 4)` (coprime quadratic discriminants `m`, `4n`),
`1, (1+√m)/2, √n, (√n + √m√n)/2` is an integral basis of `𝓞 E` for `E = ℚ(√m, √n)`, and
`d_E = 16 m² n²`. -/
theorem X13.integralBasis_coprime_one_ne (hm : Squarefree m) (hn : Squarefree n)
    (hmn : IsCoprime m n) (hm4 : m % 4 = 1) (hn4 : n % 4 ≠ 1)
    (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) :
    (∃ w : Fin 4 → 𝓞 E, (∀ j, algebraMap (𝓞 E) E (w j) =
        ![1, (1 + s) / 2, t, (t + s * t) / 2] j) ∧
      Submodule.span ℤ (Set.range w) = ⊤) ∧ NumberField.discr E = 16 * m ^ 2 * n ^ 2 := by
  have hg : Int.gcd m n = 1 := Int.isCoprime_iff_gcd_eq_one.1 hmn
  have h := X16.integralBasis_one_ne hm hn (k := m * n) (by rw [hg]; ring) hm4 hn4 hs ht hE hgen
  rw [hg] at h
  simp only [Nat.cast_one, Int.cast_one, div_one] at h
  exact ⟨h.1, by rw [h.2]; ring⟩

/-- **`X13`** — Marcus, Ex. 2.29–2.30 (pp. 32–33), Ex. 2.29, case `m ≡ 3`, `n ≡ 2 (mod 4)`.
For coprime squarefree `m ≡ 3`, `n ≡ 2 (mod 4)` (quadratic discriminants `4m`, `4n` not
coprime), `1, √m, √n, (√n + √m√n)/2` is an integral basis of `𝓞 E` for `E = ℚ(√m, √n)`, and
`d_E = 64 m² n²`. -/
theorem X13.integralBasis_coprime_three_two (hm : Squarefree m) (hn : Squarefree n)
    (hmn : IsCoprime m n) (hm4 : m % 4 = 3) (hn4 : n % 4 = 2)
    (hs : s ^ 2 = m) (ht : t ^ 2 = n) (hE : finrank ℚ E = 4)
    (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) :
    (∃ w : Fin 4 → 𝓞 E, (∀ j, algebraMap (𝓞 E) E (w j) =
        ![1, s, t, (t + s * t) / 2] j) ∧
      Submodule.span ℤ (Set.range w) = ⊤) ∧ NumberField.discr E = 64 * m ^ 2 * n ^ 2 := by
  have hg : Int.gcd m n = 1 := Int.isCoprime_iff_gcd_eq_one.1 hmn
  have h := X16.integralBasis_three_two hm hn (k := m * n) (by rw [hg]; ring) hm4 hn4 hs ht hE
    hgen
  rw [hg] at h
  simp only [Nat.cast_one, Int.cast_one, div_one] at h
  exact ⟨h.1, by rw [h.2]; ring⟩

open Aux.ch2_biquad in
/-- **`X13`** — Marcus, Ex. 2.29–2.30 (pp. 32–33), Ex. 2.30.
In `E = ℚ(√7, √10)`, every algebraic integer satisfies `α³ ≡ α (mod 3 𝓞_E)`, `3` divides the
index `(𝓞_E : ℤ[α])` for every `α ∈ 𝓞_E` (the index is `0` if infinite), and hence
`𝓞_E ≠ ℤ[α]` for every `α`: `𝓞_E` is not monogenic. -/
theorem X13.not_monogenic_sqrt7_sqrt10 (hs : s ^ 2 = 7) (ht : t ^ 2 = 10)
    (hE : finrank ℚ E = 4) (hgen : IntermediateField.adjoin ℚ {s, t} = ⊤) (α : 𝓞 E) :
    (3 : 𝓞 E) ∣ α ^ 3 - α ∧
      3 ∣ (Subalgebra.toSubmodule (Algebra.adjoin ℤ {α})).toAddSubgroup.index ∧
      Algebra.adjoin ℤ {α} ≠ ⊤ := by
  have h3 := three_dvd_index_sqrt7_sqrt10 hs ht hE hgen α
  refine ⟨cube_sub_mem_sqrt7_sqrt10 hs ht hE hgen α, h3, fun htop ↦ ?_⟩
  rw [htop] at h3
  simp at h3

end Marcus
