/-
Marcus, *Number Fields*, Chapter 2: the ring of integers of a compositum
(Theorem 12, its Lemma 1 and Corollary 1).

Representation. Marcus's fields `K`, `L` and their compositum `KL` are intermediate fields
`K L : IntermediateField ℚ E` of a number field `E` with `K ⊔ L = ⊤` (so `E` is `KL`), and the
degree hypothesis `[KL : ℚ] = mn` is `finrank ℚ E = finrank ℚ K * finrank ℚ L`.
`R`, `S`, `T` are the algebraic integers of `K`, `L`, `E`. Marcus's `RS`, the set of finite sums
`∑ αᵢβᵢ` with `αᵢ ∈ R` and `βᵢ ∈ S`, is the `ℤ`-span of the products `a * b`
(`a ∈ K`, `b ∈ L` algebraic integers). An integral basis of `R` is a `ℤ`-basis of `𝓞 K`.
-/
import Mathlib.FieldTheory.LinearDisjoint
import Marcus.Ch2.Discriminant

open Module NumberField

namespace Marcus

namespace Aux.ch2b

variable {E : Type*} [Field E] [NumberField E]

/-- The generating set of Marcus's `RS` does not depend on the order of `K` and `L`. -/
theorem prodSet_comm (K L : IntermediateField ℚ E) :
    {z : E | ∃ a ∈ L, ∃ b ∈ K, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ z = a * b} =
      {z : E | ∃ a ∈ K, ∃ b ∈ L, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ z = a * b} := by
  ext z
  constructor <;>
  · rintro ⟨a, ha, b, hb, hai, hbi, rfl⟩
    exact ⟨b, hb, a, ha, hbi, hai, mul_comm a b⟩

/-- `K ⊔ L = ⊤` for intermediate fields, restated for the underlying subalgebras. -/
theorem sup_toSubalgebra_eq_top {K L : IntermediateField ℚ E} (hKL : K ⊔ L = ⊤) :
    K.toSubalgebra ⊔ L.toSubalgebra = ⊤ := by
  rw [← IntermediateField.sup_toSubalgebra_of_isAlgebraic_right, hKL,
    IntermediateField.top_toSubalgebra]

/-- Core of Theorem 12: if `K` and `L` are linearly disjoint with `K ⊔ L = E`, then
`disc(K) · x` lies in `RS` for every algebraic integer `x` of `E`. The coordinates of `x` in the
`L`-basis of `E` given by an integral basis of `K` are found by Cramer's rule from the trace
matrix, whose determinant is `disc(K)`. -/
theorem discr_mul_mem_span {K L : IntermediateField ℚ E} (H : K.LinearDisjoint L)
    (hKL : K ⊔ L = ⊤) {x : E} (hx : IsIntegral ℤ x) :
    (NumberField.discr K : E) * x ∈ Submodule.span ℤ
      {z : E | ∃ a ∈ K, ∃ b ∈ L, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ z = a * b} := by
  classical
  set b := integralBasis K with hb
  set B := H.basisOfBasisLeft (sup_toSubalgebra_eq_top hKL) b with hBdef
  have hB : ∀ i, B i = ((b i : K) : E) := fun i =>
    H.basisOfBasisLeft_apply (sup_toSubalgebra_eq_top hKL) b i
  have hbint : ∀ i, IsIntegral ℤ (b i) := fun i => by
    rw [hb, integralBasis_apply]
    exact RingOfIntegers.isIntegral_coe _
  have hBint : ∀ i, IsIntegral ℤ (B i) := fun i => by
    rw [hB]
    exact (hbint i).algebraMap
  -- the trace matrix of `B` over `L` is the image of the trace matrix of `b` over `ℚ`
  have hLK : L ⊔ K = ⊤ := by rw [sup_comm]; exact hKL
  have htr : Algebra.traceMatrix L B = (Algebra.traceMatrix ℚ b).map (algebraMap ℚ L) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, Algebra.traceForm_apply, hB, hB]
    simpa using H.symm.trace_algebraMap hLK (b i * b j)
  set c := B.equivFun x with hc
  have hTc : (Algebra.traceMatrix L B).mulVec c = fun j => Algebra.trace L E (x * B j) :=
    Algebra.traceMatrix_of_basis_mulVec B x
  have hdet : (Algebra.traceMatrix L B).det = ((NumberField.discr K : ℤ) : L) := by
    rw [htr, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Algebra.discr_def, hb,
      ← coe_discr]
    simp
  have hTint : ∀ i j, IsIntegral ℤ (Algebra.traceMatrix L B i j) := fun i j => by
    rw [htr, Matrix.map_apply]
    exact (Algebra.isIntegral_trace ((hbint i).mul (hbint j))).algebraMap
  have hcoef : ∀ i, IsIntegral ℤ (((NumberField.discr K : ℤ) : L) * c i) := by
    intro i
    have h := congrFun (congrArg (Algebra.traceMatrix L B).adjugate.mulVec hTc) i
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      hdet] at h
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h
    rw [h]
    exact IsIntegral.sum _ fun j _ =>
      (isIntegral_adjugate_apply hTint i j).mul (Algebra.isIntegral_trace (hx.mul (hBint j)))
  have hx' : x = ∑ i, c i • B i := (B.sum_equivFun x).symm
  rw [hx', Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span
    ⟨((b i : K) : E), (b i).2, ((((NumberField.discr K : ℤ) : L) * c i : L) : E),
      (((NumberField.discr K : ℤ) : L) * c i).2, (hbint i).algebraMap, (hcoef i).algebraMap, ?_⟩
  rw [Algebra.smul_def, hB]
  push_cast
  simp only [IntermediateField.algebraMap_apply]
  ring

/-- The degree hypothesis `[KL : ℚ] = [K : ℚ][L : ℚ]` makes `K` and `L` linearly disjoint. -/
theorem linearDisjoint_of_finrank {K L : IntermediateField ℚ E} (hKL : K ⊔ L = ⊤)
    (hdeg : finrank ℚ E = finrank ℚ K * finrank ℚ L) : K.LinearDisjoint L := by
  have hdim : finrank ℚ ↥(K ⊔ L) = finrank ℚ K * finrank ℚ L := by
    rw [hKL, IntermediateField.finrank_top', hdeg]
  exact IntermediateField.LinearDisjoint.of_finrank_sup hdim

/-- The images in `K` of a `ℤ`-basis of `𝓞 K` are linearly independent over `ℚ`. -/
theorem linearIndependent_coe_basis {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] (α : Basis ι ℤ (𝓞 K)) :
    LinearIndependent ℚ (fun i => ((α i : 𝓞 K) : K)) := by
  have h : (fun i => ((α i : 𝓞 K) : K)) =
      ⇑(α.localizationLocalization ℚ (nonZeroDivisors ℤ) K) := by
    funext i
    rw [Basis.localizationLocalization_apply]
  rw [h]
  exact Basis.linearIndependent _

/-- An algebraic integer of `E` lying in `K` is the image of an element of `𝓞 K`. -/
theorem exists_ringOfIntegers_of_mem {K : IntermediateField ℚ E} {a : E} (ha : a ∈ K)
    (hai : IsIntegral ℤ a) : ∃ a' : 𝓞 K, ((a' : K) : E) = a := by
  refine ⟨⟨⟨a, ha⟩, ?_⟩, rfl⟩
  rw [mem_integralClosure_iff, ← isIntegral_algebraMap_iff (A := K) (B := E)]
  exact hai

/-- The image in `E` of an element of `𝓞 K`, expanded in a `ℤ`-basis of `𝓞 K`. -/
theorem coe_eq_sum_repr {K : IntermediateField ℚ E} {ι : Type*} [Fintype ι]
    (α : Basis ι ℤ (𝓞 K)) (a : 𝓞 K) :
    ((a : K) : E) = ∑ i, α.repr a i • ((α i : K) : E) := by
  let f : 𝓞 K →+* E := (algebraMap K E).comp (algebraMap (𝓞 K) K)
  have h := congrArg f (α.sum_repr a)
  rw [map_sum] at h
  simp only [map_zsmul] at h
  exact h.symm

/-- For linearly disjoint `K`, `L` with `K ⊔ L = E`, the trace from `E` of a product `u w`
(`u ∈ K`, `w ∈ L`) is the product of the traces from `K` and from `L`. -/
theorem trace_mul_of_linearDisjoint {K L : IntermediateField ℚ E} (H : K.LinearDisjoint L)
    (hKL : K ⊔ L = ⊤) (u : K) (w : L) :
    Algebra.trace ℚ E ((u : E) * (w : E)) = Algebra.trace ℚ K u * Algebra.trace ℚ L w := by
  have hLK : L ⊔ K = ⊤ := by rw [sup_comm]; exact hKL
  rw [← Algebra.trace_trace (S := L)]
  have h1 : (u : E) * (w : E) = w • algebraMap K E u := by
    rw [Algebra.smul_def]
    simp [mul_comm]
  rw [h1, map_smul, H.symm.trace_algebraMap hLK u, smul_eq_mul, mul_comm w,
    ← Algebra.smul_def, map_smul, smul_eq_mul]

end Aux.ch2b

open Aux.ch2b

/-- **`T12`** — Marcus, Theorem 12 (p. 24).
Let `E = KL` with `[E : ℚ] = [K : ℚ][L : ℚ]` and `d = gcd(disc K, disc L)`. Then every algebraic
integer `x` of `E` satisfies `d · x ∈ RS`, i.e. `T ⊆ (1/d) RS`, where `RS` is the set of finite
sums of products of an algebraic integer of `K` with one of `L`. -/
theorem T12 {E : Type*} [Field E] [NumberField E] (K L : IntermediateField ℚ E)
    (hKL : K ⊔ L = ⊤) (hdeg : finrank ℚ E = finrank ℚ K * finrank ℚ L) {x : E}
    (hx : IsIntegral ℤ x) :
    ((Int.gcd (NumberField.discr K) (NumberField.discr L) : ℤ) : E) * x ∈ Submodule.span ℤ
      {z : E | ∃ a ∈ K, ∃ b ∈ L, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ z = a * b} := by
  have H : K.LinearDisjoint L := linearDisjoint_of_finrank hKL hdeg
  have h1 := discr_mul_mem_span H hKL hx
  have h2 := discr_mul_mem_span H.symm (by rw [sup_comm]; exact hKL) hx
  rw [prodSet_comm] at h2
  have hg := Int.gcd_eq_gcd_ab (NumberField.discr K) (NumberField.discr L)
  have : ((Int.gcd (NumberField.discr K) (NumberField.discr L) : ℤ) : E) * x =
      (NumberField.discr K).gcdA (NumberField.discr L) • ((NumberField.discr K : E) * x) +
        (NumberField.discr K).gcdB (NumberField.discr L) • ((NumberField.discr L : E) * x) := by
    rw [hg]
    push_cast
    simp only [zsmul_eq_mul]
    ring
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- **`T12.L1`** — Marcus, Theorem 12, Lemma 1 (p. 25).
Under the hypotheses of Theorem 12, for integral bases `α` of `𝓞 K` and `β` of `𝓞 L`, the
products `αᵢβⱼ` are linearly independent over `ℤ` and span `RS`, so they form a `ℤ`-basis of
`RS`; and every algebraic integer `x` of `E` has `r · x ∈ RS` for some integer `r > 0`. -/
theorem T12.L1 {E : Type*} [Field E] [NumberField E] (K L : IntermediateField ℚ E)
    (hKL : K ⊔ L = ⊤) (hdeg : finrank ℚ E = finrank ℚ K * finrank ℚ L)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (α : Basis ι ℤ (𝓞 K)) (β : Basis κ ℤ (𝓞 L)) :
    LinearIndependent ℤ (fun p : ι × κ => ((α p.1 : K) : E) * ((β p.2 : L) : E)) ∧
      Submodule.span ℤ (Set.range fun p : ι × κ => ((α p.1 : K) : E) * ((β p.2 : L) : E)) =
        Submodule.span ℤ
          {z : E | ∃ a ∈ K, ∃ b ∈ L, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ z = a * b} ∧
      ∀ x : E, IsIntegral ℤ x → ∃ r : ℤ, 0 < r ∧ (r : E) * x ∈ Submodule.span ℤ
        {z : E | ∃ a ∈ K, ∃ b ∈ L, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ z = a * b} := by
  have H : K.LinearDisjoint L := linearDisjoint_of_finrank hKL hdeg
  refine ⟨?_, le_antisymm ?_ ?_, fun x hx => ?_⟩
  · exact (H.linearIndependent_mul (linearIndependent_coe_basis α)
      (linearIndependent_coe_basis β)).restrict_scalars' ℤ
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨_, (α p.1 : K).2, _, (β p.2 : L).2,
      (RingOfIntegers.isIntegral_coe (α p.1)).algebraMap,
      (RingOfIntegers.isIntegral_coe (β p.2)).algebraMap, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, hai, hbi, rfl⟩
    obtain ⟨a', rfl⟩ := exists_ringOfIntegers_of_mem ha hai
    obtain ⟨b', rfl⟩ := exists_ringOfIntegers_of_mem hb hbi
    rw [coe_eq_sum_repr α a', coe_eq_sum_repr β b', Finset.sum_mul_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    rw [smul_mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  · refine ⟨Int.gcd (NumberField.discr K) (NumberField.discr L), ?_, T12 K L hKL hdeg hx⟩
    exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (NumberField.discr_ne_zero K)

/-- **`T12.C1`** — Marcus, Theorem 12, Corollary 1 (p. 26).
Under the hypotheses of Theorem 12, if `gcd(disc K, disc L) = 1` then the algebraic integers of
`E` are exactly `RS`; for integral bases `α`, `β` of `𝓞 K`, `𝓞 L` the products `αᵢβⱼ` form an
integral basis of `𝓞 E`; and `disc E = (disc K)^[L:ℚ] · (disc L)^[K:ℚ]`. -/
theorem T12.C1 {E : Type*} [Field E] [NumberField E] (K L : IntermediateField ℚ E)
    (hKL : K ⊔ L = ⊤) (hdeg : finrank ℚ E = finrank ℚ K * finrank ℚ L)
    (hgcd : Int.gcd (NumberField.discr K) (NumberField.discr L) = 1)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (α : Basis ι ℤ (𝓞 K)) (β : Basis κ ℤ (𝓞 L)) :
    (∀ x : E, IsIntegral ℤ x ↔ x ∈ Submodule.span ℤ
        {z : E | ∃ a ∈ K, ∃ b ∈ L, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ z = a * b}) ∧
      (∃ γ : Basis (ι × κ) ℤ (𝓞 E),
        ∀ p, ((γ p : 𝓞 E) : E) = ((α p.1 : K) : E) * ((β p.2 : L) : E)) ∧
      NumberField.discr E =
        NumberField.discr K ^ finrank ℚ L * NumberField.discr L ^ finrank ℚ K := by
  classical
  have H : K.LinearDisjoint L := linearDisjoint_of_finrank hKL hdeg
  obtain ⟨hli, hspan, -⟩ := T12.L1 K L hKL hdeg α β
  set P : Set E := {z : E | ∃ a ∈ K, ∃ b ∈ L, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ z = a * b}
    with hP
  -- the algebraic integers of `E` are exactly `RS`
  have hT : ∀ x : E, IsIntegral ℤ x ↔ x ∈ Submodule.span ℤ P := by
    intro x
    constructor
    · intro hx
      have h := T12 K L hKL hdeg hx
      rw [hgcd] at h
      simpa using h
    · intro hx
      have hle : Submodule.span ℤ P ≤ Subalgebra.toSubmodule (integralClosure ℤ E) := by
        rw [Submodule.span_le]
        rintro _ ⟨a, -, b, -, hai, hbi, rfl⟩
        exact hai.mul hbi
      exact hle hx
  refine ⟨hT, ?_⟩
  -- the products, as elements of `𝓞 E`
  let v : ι × κ → 𝓞 E := fun p =>
    ⟨((α p.1 : K) : E) * ((β p.2 : L) : E),
      (RingOfIntegers.isIntegral_coe (α p.1)).algebraMap.mul
        (RingOfIntegers.isIntegral_coe (β p.2)).algebraMap⟩
  let f : 𝓞 E →ₗ[ℤ] E := (IsScalarTower.toAlgHom ℤ (𝓞 E) E).toLinearMap
  have hf : Function.Injective f := RingOfIntegers.coe_injective
  have hfv : f ∘ v = fun p : ι × κ => ((α p.1 : K) : E) * ((β p.2 : L) : E) := rfl
  have hvli : LinearIndependent ℤ v := LinearIndependent.of_comp f (by rw [hfv]; exact hli)
  have hvsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro y _
    have hy : f y ∈ Submodule.span ℤ (Set.range (f ∘ v)) := by
      rw [hfv, hspan, ← hT]
      exact RingOfIntegers.isIntegral_coe y
    rw [Set.range_comp, ← Submodule.map_span] at hy
    obtain ⟨y', hy', hyy⟩ := hy
    rwa [← hf hyy]
  let γ : Basis (ι × κ) ℤ (𝓞 E) := Basis.mk hvli hvsp
  refine ⟨⟨γ, fun p => by rw [Basis.mk_apply]; rfl⟩, ?_⟩
  -- the discriminant: the trace matrix of the products is a Kronecker product
  have hγ : (fun p => ((γ p : 𝓞 E) : E)) =
      fun p : ι × κ => ((α p.1 : K) : E) * ((β p.2 : L) : E) := by
    funext p
    rw [Basis.mk_apply]
    rfl
  have hkr : Algebra.traceMatrix ℚ (fun p : ι × κ => ((α p.1 : K) : E) * ((β p.2 : L) : E)) =
      Matrix.kroneckerMap (· * ·) (Algebra.traceMatrix ℚ (fun i => ((α i : 𝓞 K) : K)))
        (Algebra.traceMatrix ℚ (fun j => ((β j : 𝓞 L) : L))) := by
    refine Matrix.ext fun p q => ?_
    rw [Matrix.kroneckerMap_apply, Algebra.traceMatrix_apply, Algebra.traceMatrix_apply,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.traceForm_apply,
      Algebra.traceForm_apply, ← trace_mul_of_linearDisjoint H hKL]
    push_cast
    ring_nf
  have hcardκ : Fintype.card κ = finrank ℚ L :=
    (Module.finrank_eq_card_basis β).symm.trans (RingOfIntegers.rank L)
  have hcardι : Fintype.card ι = finrank ℚ K :=
    (Module.finrank_eq_card_basis α).symm.trans (RingOfIntegers.rank K)
  have hQ : (NumberField.discr E : ℚ) =
      (NumberField.discr K : ℚ) ^ finrank ℚ L * (NumberField.discr L : ℚ) ^ finrank ℚ K := by
    rw [← discr_coe_basis γ, hγ, Algebra.discr_def, hkr, Matrix.det_kronecker,
      ← Algebra.discr_def, ← Algebra.discr_def, discr_coe_basis α, discr_coe_basis β,
      hcardκ, hcardι]
  exact_mod_cast hQ

end Marcus
