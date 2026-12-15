module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Maximal.Topology

/-! # Affine varieties and polynomial maps (Exercises 27–28) -/

public noncomputable section

namespace AtiyahMacdonald.Chapter01.Exercises

open MvPolynomial

variable {k σ τ : Type*} [Field k] {I : Ideal (MvPolynomial σ k)}
  {J : Ideal (MvPolynomial τ k)}

abbrev Points (I : Ideal (MvPolynomial σ k)) := ↥(zeroLocus k I)

abbrev Coord (I : Ideal (MvPolynomial σ k)) :=
  MvPolynomial σ k ⧸ vanishingIdeal k (zeroLocus k I)

def restrictPoly (I : Ideal (MvPolynomial σ k)) : MvPolynomial σ k →ₐ[k] Coord I :=
  Ideal.Quotient.mkₐ k _

def value (x : Points I) : Coord I →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (aeval x.val) (fun _ hp => hp _ x.property)

theorem value_restrict (x : Points I) (p : MvPolynomial σ k) :
    value x (restrictPoly I p) = aeval x.val p := by rfl

theorem value_coord (x : Points I) (i : σ) :
    value x (restrictPoly I (X i)) = x.val i := aeval_X _ _

theorem coord_ext {a b : Coord I} (h : ∀ x : Points I, value x a = value x b) : a = b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdeal_iff]
  intro x hx
  rw [map_sub, sub_eq_zero]
  exact h ⟨x, hx⟩

def evalIdeal (x : Points I) : MaximalSpectrum (Coord I) :=
  ⟨RingHom.ker (value x), RingHom.ker_isMaximal_of_surjective _ fun c =>
    ⟨algebraMap k _ c, (value x).commutes c⟩⟩

theorem exercise27 (I : Ideal (MvPolynomial σ k)) [Finite σ] [IsAlgClosed k] :
    (∀ p q, restrictPoly I p = restrictPoly I q ↔
      ∀ x : Points I, aeval x.val p = aeval x.val q) ∧
    Algebra.adjoin k (Set.range fun i => restrictPoly I (X i)) = ⊤ ∧
    Function.Bijective (evalIdeal (I := I)) := by
  refine ⟨fun p q => ⟨fun h x => congrArg (value x) h, fun h => coord_ext h⟩, ?_, ?_, ?_⟩
  · rw [show (fun i => restrictPoly I (X i)) = restrictPoly I ∘ X from rfl,
      Set.range_comp, Algebra.adjoin_image, adjoin_range_X, Algebra.map_top]
    exact top_unique fun a _ => Ideal.Quotient.mkₐ_surjective k _ a
  · intro x y h
    apply Subtype.ext
    funext i
    let a := restrictPoly I (X i) - algebraMap k (Coord I) (x.val i)
    have ha : a ∈ (evalIdeal x).asIdeal := by
      change value x a = 0
      simp [a, value_coord]
    rw [h] at ha
    change value y a = 0 at ha
    simpa [a, value_coord] using (sub_eq_zero.mp (by rw [← map_sub]; exact ha) :
      value y (restrictPoly I (X i)) = value y (algebraMap k _ (x.val i))).symm
  · intro m
    have hm := m.isMaximal
    obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal k
      (Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
        (K := m.asIdeal))
    have hx' : x ∈ zeroLocus k I := by
      intro p hp
      rw [← mem_vanishingIdeal_singleton_iff, ← hx, Ideal.mem_comap,
        Ideal.Quotient.eq_zero_iff_mem.mpr (le_vanishingIdeal_zeroLocus I hp)]
      exact m.asIdeal.zero_mem
    refine ⟨⟨x, hx'⟩, MaximalSpectrum.ext ?_⟩
    ext a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change aeval x p = 0 ↔ p ∈ Ideal.comap (Ideal.Quotient.mk _) m.asIdeal
    rw [hx, mem_vanishingIdeal_singleton_iff]

/-- A regular map is a function with a simultaneous polynomial presentation. -/
abbrev Regular (I : Ideal (MvPolynomial σ k)) (J : Ideal (MvPolynomial τ k)) :=
  {f : Points I → Points J // ∃ p : τ → MvPolynomial σ k,
    ∀ x i, (f x).val i = aeval x.val (p i)}

def onPoints (φ : Coord J →ₐ[k] Coord I) (x : Points I) : Points J := by
  let y := fun i => value x (φ (restrictPoly J (X i)))
  have he : aeval y = ((value x).comp φ).comp (restrictPoly J) :=
    MvPolynomial.algHom_ext fun i => aeval_X y i
  refine ⟨y, fun p hp => ?_⟩
  rw [he, AlgHom.comp_apply, show restrictPoly J p = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (le_vanishingIdeal_zeroLocus J hp), map_zero]

theorem onPoints_value (φ : Coord J →ₐ[k] Coord I) (x : Points I) :
    value (onPoints φ x) = (value x).comp φ := by
  apply Ideal.Quotient.algHom_ext k
  exact MvPolynomial.algHom_ext fun i => value_coord (onPoints φ x) i

def regularOfHom (φ : Coord J →ₐ[k] Coord I) : Regular I J := by
  refine ⟨onPoints φ, ?_⟩
  choose p hp using fun i => Ideal.Quotient.mkₐ_surjective k
    (vanishingIdeal k (zeroLocus k I)) (φ (restrictPoly J (X i)))
  exact ⟨p, fun x i => congrArg (value x) (hp i).symm⟩

theorem regularOfHom_bijective :
    Function.Bijective (regularOfHom (I := I) (J := J)) := by
  constructor
  · intro φ ψ h
    apply DFunLike.ext
    intro a
    apply coord_ext
    intro x
    change ((value x).comp φ) a = ((value x).comp ψ) a
    rw [← onPoints_value, ← onPoints_value, show onPoints φ = onPoints ψ from
      congrArg Subtype.val h]
  · rintro ⟨f, p, hp⟩
    let F : MvPolynomial τ k →ₐ[k] Coord I := aeval fun i => restrictPoly I (p i)
    have he (x : Points I) : (value x).comp F = aeval (f x).val := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [F, AlgHom.comp_apply, aeval_X, hp, value_restrict]
    have hz : ∀ a ∈ vanishingIdeal k (zeroLocus k J), F a = 0 := by
      intro a ha
      apply coord_ext
      intro x
      rw [map_zero, ← AlgHom.comp_apply, he]
      exact ha _ (f x).property
    refine ⟨Ideal.Quotient.liftₐ _ F hz, Subtype.ext ?_⟩
    funext x
    apply Subtype.ext
    funext i
    change value x (F (X i)) = (f x).val i
    rw [← AlgHom.comp_apply, he, aeval_X]

theorem exercise28 (I : Ideal (MvPolynomial σ k)) (J : Ideal (MvPolynomial τ k)) :
    ∃ e : Regular I J ≃ (Coord J →ₐ[k] Coord I),
      ∀ f x a, value x (e f a) = value (f.val x) a := by
  let e := Equiv.ofBijective _ (regularOfHom_bijective (I := I) (J := J))
  refine ⟨e.symm, fun f x a => ?_⟩
  obtain ⟨φ, rfl⟩ := e.surjective f
  rw [e.symm_apply_apply]
  exact DFunLike.congr_fun (onPoints_value φ x).symm a

end AtiyahMacdonald.Chapter01.Exercises
