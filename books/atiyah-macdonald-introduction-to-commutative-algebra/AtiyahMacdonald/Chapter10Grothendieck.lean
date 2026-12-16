module

public import AtiyahMacdonald.Chapter10Hilbert
public import AtiyahMacdonald.Chapter07Grothendieck

/-!
# Exercise 11.5 · Hilbert–Serre in the Grothendieck group

The printed exercise asks to reformulate (11.1) in terms of the Grothendieck
group `K(A₀)`. Its cross-reference names Exercise 25 of Chapter 7, but `K(A)`
is constructed in Exercise 26, here `Chapter07.Grothendieck`.

A finitely generated `A₀`-module `N` has a class `γ(N)` in `K(A₀)`. The series
`P(M, t) = ∑ γ(Mₙ) tⁿ` lies in `K(A₀)⟦t⟧`, a module over `ℤ[t]` through
`convolve`. The reformulation states that `∏ (1 - t^{kᵢ}) · P(M, t)` lies in
`K(A₀)[t]`. It is the group-valued theorem `GradedData.hilbertSerreGroup` for
the weight `γ`. By 7.26(i), every additive `λ` with values in `ℤ` factors as
`λ₀ ∘ γ`, and `λ₀` carries `P(M, t)` coefficientwise to `P_λ(M, t)`. So
(11.1) for every `λ` is the image of this one statement.

`AdditiveWeight.ofAdditive` restricts an additive function on all finitely
generated modules to the finitely generated submodules of the ambient module.
Its subquotient law compares `U/(U ∩ f⁻¹V)` and `(V + fU)/V` through two short
exact sequences ending in the same quotient. The construction needs a
Noetherian degree-zero ring, as in 11.1.
-/

@[expose] public section

namespace AtiyahMacdonald.Chapter10

open Chapter07

universe u

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {G : Type*} [AddCommGroup G]

/-- A finitely generated submodule as a finitely generated module. -/
abbrev fgModule (U : Submodule R M) (hU : U.FG) : FGModule R :=
  ⟨U, Module.Finite.iff_fg.mpr hU⟩

private theorem additive_subsingleton {l : FGModule R → G}
    (h : KGroup.Additive (finiteClass R) l) (N : FGModule R) [Subsingleton N] : l N = 0 := by
  have := h N N N LinearMap.id 0 Function.injective_id
    (by rw [LinearMap.exact_zero_iff_surjective]; exact Function.surjective_id)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩)
  simpa using this

variable [IsNoetherianRing R]

namespace AdditiveWeight

open scoped Classical in
/-- An additive function on finitely generated modules, evaluated on the finitely
generated submodules of `M`. Its value elsewhere is never used. -/
noncomputable def ofAdditive (l : FGModule R → G) (h : KGroup.Additive (finiteClass R) l) :
    AdditiveWeight R M G where
  val U := if hU : U.FG then l (fgModule U hU) else 0
  zero := by
    rw [dite_eq_left Submodule.fg_bot]
    have : Subsingleton (fgModule (⊥ : Submodule R M) Submodule.fg_bot) :=
      inferInstanceAs (Subsingleton (⊥ : Submodule R M))
    exact additive_subsingleton h _
  exact f U V hU hV := by
    let K := U ⊓ V.comap f
    let S := V ⊔ U.map f
    have : IsNoetherian R U := isNoetherian_of_fg_of_noetherian U hU
    have hK : K.FG := Submodule.FG.of_le_of_isNoetherian (inf_le_left : K ≤ U)
    have hS : S.FG := hV.sup (hU.map f)
    rw [dite_eq_left hU, dite_eq_left hK, dite_eq_left hS, dite_eq_left hV]
    let V' := V.comap S.subtype
    have : Module.Finite R S := Module.Finite.iff_fg.mpr hS
    let Q : FGModule R := ⟨S ⧸ V', (inferInstance : Module.Finite R (S ⧸ V'))⟩
    let φ : U →ₗ[R] S := (f.domRestrict U).codRestrict S
      (fun x => Submodule.mem_sup_right (Submodule.mem_map_of_mem x.2))
    let ψ : U →ₗ[R] S ⧸ V' := V'.mkQ ∘ₗ φ
    have hψ (x : U) : ψ x = 0 ↔ f x ∈ V := by
      change Submodule.Quotient.mk (φ x) = 0 ↔ _
      rw [Submodule.Quotient.mk_eq_zero]
      rfl
    have h₁ := h (fgModule K hK) (fgModule U hU) Q (Submodule.inclusion inf_le_left) ψ
      (Submodule.inclusion_injective _) (by
        intro (x : U)
        rw [hψ]
        constructor
        · intro hx
          exact ⟨⟨x.1, x.2, hx⟩, rfl⟩
        · rintro ⟨y, rfl⟩
          exact y.2.2) (by
        intro (c : S ⧸ V')
        obtain ⟨s, rfl⟩ := V'.mkQ_surjective c
        obtain ⟨v, hv, _, ⟨u, hu, rfl⟩, e⟩ := Submodule.mem_sup.mp s.2
        refine ⟨⟨u, hu⟩, ?_⟩
        change Submodule.Quotient.mk (φ ⟨u, hu⟩) = Submodule.Quotient.mk s
        rw [Submodule.Quotient.eq]
        change f u - (s : M) ∈ V
        rw [← e, sub_add_cancel_right]
        exact V.neg_mem hv)
    have h₂ := h (fgModule V hV) (fgModule S hS) Q (Submodule.inclusion le_sup_left) V'.mkQ
      (Submodule.inclusion_injective _) (by
        intro (x : S)
        constructor
        · intro hx
          exact ⟨⟨x.1, (Submodule.Quotient.mk_eq_zero V').mp hx⟩, rfl⟩
        · rintro ⟨y, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero V').mpr y.2) V'.mkQ_surjective
    rw [← sub_eq_zero]
    calc _ = (l (fgModule V hV) - l (fgModule S hS) + l Q) -
          (l (fgModule K hK) - l (fgModule U hU) + l Q) := by abel
      _ = 0 := by rw [h₁, h₂, sub_zero]

theorem ofAdditive_val (l : FGModule R → G) (h : KGroup.Additive (finiteClass R) l)
    (U : Submodule R M) (hU : U.FG) : (ofAdditive l h).val U = l (fgModule U hU) :=
  dite_eq_left hU

/-- `γ`, with values in `K(A₀)`, on the finitely generated submodules of `M`. -/
noncomputable def classes : AdditiveWeight R M (Grothendieck R) :=
  ofAdditive KGroup.of fun _ _ _ f g hf hfg hg => by
    rw [KGroup.of_exact f g hf hfg hg]
    abel

end AdditiveWeight

namespace GradedData

variable {ι : Type*}

/-- `Mₙ` as a finitely generated `A₀`-module. -/
abbrev component (D : GradedData R M ι) (n : ℕ) : FGModule R := fgModule (D.part n) (D.finite n)

/-- Exercise 11.5. (11.1) in terms of the Grothendieck group `K(A₀)`. In the
`ℤ[t]`-module `K(A₀)⟦t⟧`, the product of `∏ (1 - t^{kᵢ})` and
`P(M, t) = ∑ γ(Mₙ) tⁿ` has only finitely many nonzero coefficients, so it lies
in `K(A₀)[t]`. An additive `λ` with values in `ℤ` induces `λ₀ : K(A₀) → ℤ` with
`λ₀(γ(Mₙ)) = λ(Mₙ)`. Applying `λ₀` to the coefficients gives (11.1) for `λ`. -/
theorem grothendieckSeries [Fintype ι] (D : GradedData R M ι) (acc : D.GradedACC) :
    (∃ N, ∀ n ≥ N, convolve (∏ i, (1 - Polynomial.X ^ D.wt i))
      (fun n => KGroup.of (D.component n)) n = 0) ∧
    ∀ (l : FGModule R → ℤ) (h : KGroup.Additive (finiteClass R) l),
      (∀ n, KGroup.lift l h (KGroup.of (D.component n)) = l (D.component n)) ∧
      ∃ p : Polynomial ℤ, (PowerSeries.mk fun n => l (D.component n)) *
        ∏ i, (1 - PowerSeries.X ^ D.wt i) = p := by
  obtain ⟨N, hN⟩ := D.hilbertSerreGroup AdditiveWeight.classes acc
  have e : (fun n => AdditiveWeight.classes.val (D.part n)) =
      fun n => KGroup.of (D.component n) := by
    funext n
    exact AdditiveWeight.ofAdditive_val _ _ _ (D.finite n)
  have hK : ∀ n ≥ N, convolve (∏ i, (1 - Polynomial.X ^ D.wt i))
      (fun n => KGroup.of (D.component n)) n = 0 := by
    rwa [e] at hN
  refine ⟨⟨N, hK⟩, fun l h => ⟨fun n => KGroup.lift_of l h _, ?_⟩⟩
  rw [← coe_denominator]
  refine exists_polynomial (N := N) fun n hn => ?_
  have e := convolve_map (KGroup.lift l h) (∏ i, (1 - Polynomial.X ^ D.wt i))
    (fun n => KGroup.of (D.component n)) n
  rw [hK n hn, map_zero] at e
  simpa [KGroup.lift_of] using e.symm

end GradedData

end AtiyahMacdonald.Chapter10
