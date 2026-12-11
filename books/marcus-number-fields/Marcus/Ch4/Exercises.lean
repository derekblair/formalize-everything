import Mathlib

/-!
# Marcus, Chapter 4 — Artin's linear independence of embeddings (Exercise 4.15)
-/

namespace Marcus

/-- **`X28`** — Marcus, Exercise 4.15 (pp. 82–83).
Any family of pairwise distinct embeddings `K →+* ℂ` of a number field, viewed as functions
`K → ℂ`, is linearly independent over `ℂ`. -/
theorem X28 {K : Type*} [Field K] [NumberField K] {ι : Type*} (σ : ι → (K →+* ℂ))
    (hσ : Function.Injective σ) : LinearIndependent ℂ (fun i => (σ i : K → ℂ)) :=
  (linearIndependent_monoidHom K ℂ).comp (fun i => (σ i : K →* ℂ))
    (fun _ _ h => hσ (RingHom.ext fun x => DFunLike.congr_fun h x))

end Marcus
