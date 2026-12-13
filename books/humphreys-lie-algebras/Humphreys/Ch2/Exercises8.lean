import Humphreys.Ch2.RootSpaceDecomposition8
import TauCeti.Algebra.Lie.Symplectic.Killing

/-!
# Humphreys, Chapter II, §8 Exercises (pp. 40–41)

Formalization of all 11 exercises of J. E. Humphreys, *Introduction to Lie Algebras and
Representation Theory* (Springer GTM 9, 1972; 3rd printing, revised, 1980), Chapter II, §8:

- **Exercise 8.1 (p. 40):** The diagonal matrices in `A_ℓ, B_ℓ, C_ℓ, D_ℓ` (`ℓ ≥ 1`, §1.2) form a
  maximal toral subalgebra of dimension `ℓ` (`exercise_8_1`).
- **Exercise 8.2 (p. 40):** Explicit roots, 1-dimensional root spaces, and coroots `h_α` in terms
  of the §1.2 basis of `H` for `A_ℓ, B_ℓ, C_ℓ` (`ℓ ≥ 1`) and `D_ℓ` (`ℓ ≥ 2`) (`exercise_8_2_typeA`,
  `exercise_8_2_typeB`, `exercise_8_2_typeC`, `exercise_8_2_typeD`).
- **Exercise 8.3 (p. 40):** Explicit restriction of the Killing form `κ` to the diagonal maximal
  toral subalgebra `H`: `2(ℓ+1) ∑ a_i b_i` for `A_ℓ`, `2(2ℓ-1) ∑ a_i b_i` for `B_ℓ`,
  `4(ℓ+1) ∑ a_i b_i` for `C_ℓ`, and `4(ℓ-1) ∑ a_i b_i` for `D_ℓ` (`exercise_8_3`).
- **Exercise 8.4 (p. 40):** Every maximal toral subalgebra of `sl(2, F)` is 1-dimensional
  (`exercise_8_4`).
- **Exercise 8.5 (p. 40):** Every maximal toral subalgebra `H` of a semisimple Lie algebra `L` is
  self-normalizing: `H = N_L(H)` (`exercise_8_5`).
- **Exercise 8.6 (p. 41):** Explicit Killing-dual basis of `sl(n, F)` (`n = ℓ + 1 ≥ 2`) relative to
  the standard basis `slStdBasis ℓ F` (`exercise_8_6`).
- **Exercise 8.7 (p. 41):** For `h ∈ H`, `C_L(h)` is reductive (Ex. 6.5); existence of regular
  `h ∈ H` with `C_L(h) = H`; characterization in `sl(n, F)` as pairwise distinct diagonal entries
  (`exercise_8_7`).
- **Exercise 8.8 (p. 41):** Explicit Cartan integers and root strings for `A_ℓ = sl(ℓ + 1, F)`
  (all Cartan integers for `α ≠ ±β` lie in `{-1, 0, 1}`) and for `B_ℓ, C_ℓ, D_ℓ` (`exercise_8_8`).
- **Exercise 8.9 (p. 41):** Every 3-dimensional semisimple Lie algebra has the root system of
  `sl(2, F)` and is isomorphic to `sl(2, F)` (`exercise_8_9`).
- **Exercise 8.10 (p. 41):** No 4-, 5-, or 7-dimensional semisimple Lie algebras exist
  (`exercise_8_10`).
- **Exercise 8.11 (p. 41) — Fidelity Hold #4:**
  - Counterexample (`exercise_8_11_counterexample`): fails as printed at `α = β` (`(α, α) > 0` yet
    `α - α = 0 ∉ Φ`).
  - Repaired theorem (`exercise_8_11_repaired`): under `α ≠ β`, `(α, β) > 0 ⟹ α - β ∈ Φ`.
  - Converse disproof (`exercise_8_11_converse_false`): false in `B_2` (`α = ε_0, β = -ε_1` satisfy
    `(α, β) = 0 ≤ 0` yet `α - β = ε_0 + ε_1 ∈ Φ(B_2)`).
-/

open Matrix LieAlgebra LieModule Module Module.End
open HumphreysCh1
open scoped DirectSum TensorProduct

namespace HumphreysCh2

open scoped HumphreysCh1.AssocLie

/-! ### Shared Helpers for §8 Exercises -/

section Helpers

variable {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
  [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]

/-- Any finite set equipped with a fixed-point-free involution has even cardinality. -/
private theorem even_card_of_involution {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hfp : ∀ a ∈ S, f a ≠ a) (hmem : ∀ a ∈ S, f a ∈ S)
    (hinv : ∀ a ∈ S, f (f a) = a) : Even S.card := by
  suffices ∀ n : ℕ, ∀ T : Finset α, T.card = n →
      (∀ a ∈ T, f a ≠ a) → (∀ a ∈ T, f a ∈ T) → (∀ a ∈ T, f (f a) = a) → Even T.card from
    this S.card S rfl hfp hmem hinv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hcard hfpT hmemT hinvT
    by_cases hne : T.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have hfa : f a ∈ T := hmemT a ha
      have hne_a : f a ≠ a := hfpT a ha
      let T' := (T.erase a).erase (f a)
      have hfa_mem : f a ∈ T.erase a := Finset.mem_erase.mpr ⟨hne_a, hfa⟩
      have hcard' : T'.card + 2 = T.card := by
        have h1 : T'.card + 1 = (T.erase a).card := Finset.card_erase_add_one hfa_mem
        have h2 : (T.erase a).card + 1 = T.card := Finset.card_erase_add_one ha
        omega
      have hsub : T' ⊆ T := fun x hx =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hmem' : ∀ x ∈ T', f x ∈ T' := fun x hx => by
        have hx1 : x ≠ f a := (Finset.mem_erase.mp hx).1
        have hx2 : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxT : x ∈ T := hsub hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmemT x hxT⟩⟩
        · intro hfx; exact hx2 (by rw [← hinvT x hxT, hfx, hinvT a ha])
        · intro hfx; exact hx1 (by rw [← hinvT x hxT, hfx])
      have hev' : Even T'.card := ih T'.card (by omega) T' rfl
        (fun x hx => hfpT x (hsub hx)) hmem' (fun x hx => hinvT x (hsub hx))
      rcases hev' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact ⟨0, rfl⟩

/-- Any Cartan subalgebra of a finite-dimensional nontrivial Lie algebra has positive dimension. -/
private theorem finrank_pos_of_isCartanSubalgebra {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] [FiniteDimensional F L] [Nontrivial L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] : 0 < Module.finrank F H := by
  have hne : H.toSubmodule ≠ ⊥ := fun h =>
    LieSubalgebra.ne_bot_of_isCartanSubalgebra H (LieSubalgebra.toSubmodule_injective h)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have : Nontrivial H := ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

/-- **Dimension formula for a semisimple Lie algebra:** `dim L = dim H + |Φ|` for any maximal
toral subalgebra `H`, and `|Φ|` is even (`2 ∣ H.root.card`). -/
theorem finrank_eq_finrank_cartan_add_card_roots (H : LieSubalgebra F L) (hH : IsMaximalToral H) :
    have : LieAlgebra.IsKilling F L := inferInstance
    have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
    have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
    Module.finrank F L = Module.finrank F H + H.root.card ∧ Even H.root.card := by
  have : LieAlgebra.IsKilling F L := inferInstance
  have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
  have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
  classical
  have hint := TauCeti.isInternal_genWeightSpace F H L
  have hsum : Module.finrank F L =
      ∑ α : LieModule.Weight F H L, Module.finrank F (LieAlgebra.rootSpace H α) := by
    have h := TauCeti.finrank_eq_sum_finrank_of_isInternal hint
    simpa using h
  -- Split the sum over `Weight F H L` into zero weights and nonzero roots `H.root`!
  have hdim : Module.finrank F L = Module.finrank F H + H.root.card := by
    by_cases hnt : Nontrivial L
    · have h0_ne : LieAlgebra.rootSpace H (0 : H → F) ≠ ⊥ := by
        rw [LieAlgebra.rootSpace_zero_eq]
        intro hbot
        have hHbot : H = ⊥ := LieSubalgebra.toSubmodule_injective (by
          simpa using congrArg LieSubmodule.toSubmodule hbot)
        exact LieSubalgebra.ne_bot_of_isCartanSubalgebra H hHbot
      let w0 : LieModule.Weight F H L := ⟨0, h0_ne⟩
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun α : LieModule.Weight F H L => Module.finrank F (LieAlgebra.rootSpace H α))
        (Finset.mem_univ w0)
      rw [← hsplit] at hsum
      have hw0_dim : Module.finrank F (LieAlgebra.rootSpace H w0) = Module.finrank F H := by
        change Module.finrank F (LieAlgebra.rootSpace H (0 : H → F)).toSubmodule = Module.finrank F H.toSubmodule
        rw [LieAlgebra.rootSpace_zero_eq, LieSubalgebra.coe_toLieSubmodule]
      have herase_eq : Finset.univ.erase w0 = H.root := by
        ext α
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, LieSubalgebra.root,
          Finset.mem_filter]
        constructor
        · intro hne hz; exact hne (by ext h; exact congrFun hz h)
        · intro hnz heq; exact hnz (congrArg (fun w : LieModule.Weight F H L => (w : H → F)) heq)
      rw [hw0_dim, herase_eq] at hsum
      have hones : ∑ α ∈ H.root, Module.finrank F (LieAlgebra.rootSpace H α) = H.root.card := by
        have h1 : ∀ α ∈ H.root, Module.finrank F (LieAlgebra.rootSpace H α) = 1 := fun α hα =>
          LieAlgebra.IsKilling.finrank_rootSpace_eq_one α (by simpa [LieSubalgebra.root] using hα)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hones] at hsum
      exact hsum
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have hL0 : Module.finrank F L = 0 := Module.finrank_zero_of_subsingleton
      have hH0 : Module.finrank F H = 0 := Module.finrank_zero_of_subsingleton
      have hR0 : H.root = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro α _
        obtain ⟨x, -, hx0⟩ := α.exists_ne_zero
        exact hx0 (Subsingleton.elim x 0)
      rw [hL0, hH0, hR0, Finset.card_empty]
  -- `H.root.card` is even because `α ↦ -α` is a fixed-point-free involution on `H.root`!
  have heven : Even H.root.card := by
    have hfp : ∀ α ∈ H.root, -α ≠ α := fun α hα heq => by
      have hnz : α.IsNonZero := by simpa [LieSubalgebra.root] using hα
      have h0 : (2 : F) • (α : H → F) = 0 := by
        ext h
        have hh := congrArg (fun w : LieModule.Weight F H L => w h) heq
        change -(α h) = α h at hh
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination -hh
      exact hnz ((smul_eq_zero.mp h0).resolve_left two_ne_zero)
    have hmem : ∀ α ∈ H.root, -α ∈ H.root := fun α hα =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        LieModule.Weight.IsNonZero.neg (Finset.mem_filter.mp hα).2⟩
    exact even_card_of_involution H.root (fun α => -α) hfp hmem (fun α _ => neg_neg α)
  exact ⟨hdim, heven⟩

/-- **Root-exhaustion master lemma:** Given a maximal toral subalgebra `H` of semisimple `L` and a
finite family `f : I → Module.Dual F H` of pairwise distinct nonzero functionals, each with a
nonzero simultaneous eigenvector `v_i ∈ L_{f i}`, such that `dim H + |I| = dim L`:
1. The roots `H.root` are *precisely* the weights `f i` (`i : I`);
2. Each root space `L_{f i}` is `F ∙ v_i`;
3. For all `h₁, h₂ : H`, `κ(h₁, h₂) = ∑ i : I, f i h₁ * f i h₂`. -/
theorem roots_and_killing_of_exhaustion (H : LieSubalgebra F L) (hH : IsMaximalToral H)
    {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → Module.Dual F H) (v : I → L)
    (hf_inj : Function.Injective f)
    (hf_ne : ∀ i : I, f i ≠ 0)
    (hv_ne : ∀ i : I, v i ≠ 0)
    (hv_eig : ∀ (i : I) (h : H), ⁅(h : L), v i⁆ = f i h • v i)
    (hcard : Module.finrank F H + Fintype.card I = Module.finrank F L) :
    have : LieAlgebra.IsKilling F L := inferInstance
    have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
    have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
    (H.root.card = Fintype.card I) ∧
    (∀ α ∈ H.root, ∃! i : I, (α : Module.Dual F H) = f i) ∧
    (∀ i : I, (LieAlgebra.rootSpace H (f i : H → F)).toSubmodule = F ∙ v i) ∧
    (∀ h₁ h₂ : H, killingForm F L h₁ h₂ = ∑ i : I, f i h₁ * f i h₂) := by
  have : LieAlgebra.IsKilling F L := inferInstance
  have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
  have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
  classical
  have hv_mem : ∀ i : I, v i ∈ LieAlgebra.rootSpace H (f i : H → F) := fun i =>
    (rootSpaceDecomposition_of_isToral H hH.1).2.1 (f i) (v i) |>.mpr (hv_eig i)
  have hbot : ∀ i : I, LieAlgebra.rootSpace H (f i : H → F) ≠ ⊥ := fun i h0 =>
    hv_ne i (by have := hv_mem i; rwa [h0, LieSubmodule.mem_bot] at this)
  let w : I → LieModule.Weight F H L := fun i => ⟨f i, hbot i⟩
  have hw_nz : ∀ i : I, (w i).IsNonZero := fun i hz =>
    hf_ne i (LinearMap.ext fun h => congrFun hz h)
  have hw_inj : Function.Injective w := fun i j h =>
    hf_inj (LinearMap.ext fun x => congrArg (fun u : LieModule.Weight F H L => u x) h)
  let S : Finset (LieModule.Weight F H L) := Finset.univ.image w
  have hS_sub : S ⊆ H.root := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨i, -, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_nz i⟩
  have hS_card : S.card = Fintype.card I := by
    rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ]
  have hdim_tot := (finrank_eq_finrank_cartan_add_card_roots H hH).1
  have hR_card : H.root.card = Fintype.card I := by omega
  have hS_eq : S = H.root := Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card, hR_card])
  refine ⟨hR_card, fun α hα => ?_, fun i => ?_, fun h₁ h₂ => ?_⟩
  · rw [← hS_eq] at hα
    rcases Finset.mem_image.mp hα with ⟨i, -, rfl⟩
    refine ⟨i, LinearMap.ext fun _ => rfl, fun j hj => hf_inj hj.symm⟩
  · exact LieAlgebra.IsKilling.toSubmodule_rootSpace_eq_span (w i) (hw_nz i) (v i) (hv_ne i) (hv_mem i)
  · have hsum := congrArg (fun B : LinearMap.BilinForm F H => B h₁ h₂)
      (LieAlgebra.IsKilling.restrict_killingForm_eq_sum (K := F) (L := L) (H := H))
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul] at hsum
    change killingForm F L h₁ h₂ = ∑ α ∈ H.root, (α : Module.Dual F H) h₁ * (α : Module.Dual F H) h₂ at hsum
    rw [hsum, ← hS_eq, Finset.sum_image (fun i _ j _ h => hw_inj h)]
    rfl

end Helpers

/-! ### Diagonal Subalgebras of Classical Matrix Lie Algebras (§1.2) -/

section ClassicalDiagonal

variable {F : Type*} [Field F]

/-- The subalgebra of all diagonal matrices lying in a linear matrix Lie subalgebra
`S ≤ gl(ι, F)`. -/
def diagSubalgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : LieSubalgebra F (Matrix ι ι F)) : LieSubalgebra F S where
  carrier := {A : S | A.1.IsDiag}
  add_mem' := fun {A B} hA hB i j hij => by
    change (A.1 + B.1) i j = 0; rw [Matrix.add_apply, hA hij, hB hij, add_zero]
  zero_mem' := Matrix.isDiag_zero
  smul_mem' := fun c A hA i j hij => by
    change (c • A.1) i j = 0; rw [Matrix.smul_apply, hA hij, smul_zero]
  lie_mem' := fun {A B} hA hB i j hij => by
    change (A.1 * B.1 - B.1 * A.1) i j = 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have h1 : ∑ k : ι, A.1 i k * B.1 k j = 0 := Finset.sum_eq_zero fun k _ => by
      by_cases hik : i = k
      · subst hik; rw [hB hij, mul_zero]
      · rw [hA hik, zero_mul]
    have h2 : ∑ k : ι, B.1 i k * A.1 k j = 0 := Finset.sum_eq_zero fun k _ => by
      by_cases hik : i = k
      · subst hik; rw [hA hij, mul_zero]
      · rw [hB hik, zero_mul]
    rw [h1, h2, sub_self]

/-- Bracket of a diagonal matrix with any matrix `X` multiplies entry `(i, j)` by `D i i - D j j`. -/
theorem diag_lie_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D X : Matrix ι ι F} (hD : D.IsDiag) (i j : ι) :
    (D * X - X * D) i j = (D i i - D j j) * X i j := by
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  have h1 : ∑ k : ι, D i k * X k j = D i i * X i j := by
    rw [Finset.sum_eq_single i]
    · intro k _ hki; rw [hD (Ne.symm hki), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : ∑ k : ι, X i k * D k j = X i j * D j j := by
    rw [Finset.sum_eq_single j]
    · intro k _ hkj; rw [hD hkj, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [h1, h2]; ring

/-- Bracket of a diagonal matrix with a matrix unit `Matrix.single i j c`. -/
private theorem diag_lie_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι F} (hD : D.IsDiag) (i j : ι) (c : F) :
    D * Matrix.single i j c - Matrix.single i j c * D =
      (D i i - D j j) • Matrix.single i j c := by
  ext r s
  rw [diag_lie_apply hD]
  simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · simp

/-- Bracket of a diagonal matrix with a difference of two matrix units of equal weight. -/
private theorem diag_lie_single_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι F} (hD : D.IsDiag) {a : F} (i₁ j₁ i₂ j₂ : ι)
    (h1 : D i₁ i₁ - D j₁ j₁ = a) (h2 : D i₂ i₂ - D j₂ j₂ = a) :
    D * (Matrix.single i₁ j₁ (1 : F) - Matrix.single i₂ j₂ 1) -
      (Matrix.single i₁ j₁ 1 - Matrix.single i₂ j₂ 1) * D =
      a • (Matrix.single i₁ j₁ 1 - Matrix.single i₂ j₂ 1) := by
  have hc1 := diag_lie_single hD i₁ j₁ (1 : F)
  have hc2 := diag_lie_single hD i₂ j₂ (1 : F)
  rw [h1] at hc1; rw [h2] at hc2
  calc D * (Matrix.single i₁ j₁ 1 - Matrix.single i₂ j₂ 1) -
        (Matrix.single i₁ j₁ 1 - Matrix.single i₂ j₂ 1) * D
      = (D * Matrix.single i₁ j₁ 1 - Matrix.single i₁ j₁ 1 * D) -
        (D * Matrix.single i₂ j₂ 1 - Matrix.single i₂ j₂ 1 * D) := by rw [mul_sub, sub_mul]; abel
    _ = a • Matrix.single i₁ j₁ 1 - a • Matrix.single i₂ j₂ 1 := by rw [hc1, hc2]
    _ = a • (Matrix.single i₁ j₁ 1 - Matrix.single i₂ j₂ 1) := (smul_sub _ _ _).symm

/-- Bracket of a diagonal matrix with a sum of two matrix units of equal weight. -/
private theorem diag_lie_single_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι F} (hD : D.IsDiag) {a : F} (i₁ j₁ i₂ j₂ : ι)
    (h1 : D i₁ i₁ - D j₁ j₁ = a) (h2 : D i₂ i₂ - D j₂ j₂ = a) :
    D * (Matrix.single i₁ j₁ (1 : F) + Matrix.single i₂ j₂ 1) -
      (Matrix.single i₁ j₁ 1 + Matrix.single i₂ j₂ 1) * D =
      a • (Matrix.single i₁ j₁ 1 + Matrix.single i₂ j₂ 1) := by
  have hc1 := diag_lie_single hD i₁ j₁ (1 : F)
  have hc2 := diag_lie_single hD i₂ j₂ (1 : F)
  rw [h1] at hc1; rw [h2] at hc2
  calc D * (Matrix.single i₁ j₁ 1 + Matrix.single i₂ j₂ 1) -
        (Matrix.single i₁ j₁ 1 + Matrix.single i₂ j₂ 1) * D
      = (D * Matrix.single i₁ j₁ 1 - Matrix.single i₁ j₁ 1 * D) +
        (D * Matrix.single i₂ j₂ 1 - Matrix.single i₂ j₂ 1 * D) := by rw [mul_add, add_mul]; abel
    _ = a • Matrix.single i₁ j₁ 1 + a • Matrix.single i₂ j₂ 1 := by rw [hc1, hc2]
    _ = a • (Matrix.single i₁ j₁ 1 + Matrix.single i₂ j₂ 1) := (smul_add _ _ _).symm

/-- Diagonal matrices commute, so `diagSubalgebra S` is always abelian. -/
instance instIsLieAbelian_diagSubalgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : LieSubalgebra F (Matrix ι ι F)) : IsLieAbelian (diagSubalgebra S) where
  trivial A B := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    change (A.1.1 * B.1.1 - B.1.1 * A.1.1) i j = 0
    rw [diag_lie_apply A.2]
    by_cases hij : i = j
    · subst hij; simp
    · rw [B.2 hij, mul_zero]

/-- Every diagonal matrix `D ∈ S` has semisimple adjoint action on `S`, so `diagSubalgebra S`
is always a toral subalgebra of `S`! -/
theorem isToral_diagSubalgebra [IsAlgClosed F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : LieSubalgebra F (Matrix ι ι F)) :
    IsToral (diagSubalgebra S) := by
  intro ⟨D, hD⟩
  -- First show `ad_{Matrix} D.1` is semisimple (its eigenvectors `Matrix.single i j 1` span `Matrix ι ι F`)!
  have hss_amb : (LieAlgebra.ad F (Matrix ι ι F) D.1).IsSemisimple := by
    rw [isSemisimple_iff_iSup_eigenspace_eq_top, eq_top_iff]
    intro M _
    have hM : M = ∑ i : ι, ∑ j : ι, M i j • Matrix.single i j (1 : F) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro j _ hjs; simp [hjs]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      · intro i _ hir
        refine Finset.sum_eq_zero fun j _ => ?_; simp [hir]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hM]
    refine sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ _ ?_
    refine le_iSup (fun μ => (LieAlgebra.ad F (Matrix ι ι F) D.1).eigenspace μ) (D.1 i i - D.1 j j) ?_
    rw [Module.End.mem_eigenspace_iff]
    ext r s
    change (D.1 * Matrix.single i j (1 : F) - Matrix.single i j (1 : F) * D.1) r s =
      (D.1 i i - D.1 j j) * Matrix.single i j (1 : F) r s
    rw [diag_lie_apply hD]
    by_cases h : i = r ∧ j = s
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  -- Restrict to the invariant subspace `S.toSubmodule`!
  have hinv : S.toSubmodule ∈ (LieAlgebra.ad F (Matrix ι ι F) D.1).invtSubmodule :=
    fun X hX => S.lie_mem D.2 hX
  have hfin := hss_amb.isFinitelySemisimple.restrict hinv
  have hss_res : Module.End.IsSemisimple ((LieAlgebra.ad F (Matrix ι ι F) D.1).restrict hinv) :=
    Module.End.isFinitelySemisimple_iff_isSemisimple.mp hfin
  have heq : LieAlgebra.ad F S D = (LieAlgebra.ad F (Matrix ι ι F) D.1).restrict hinv := by
    ext X; rfl
  rw [heq]; exact hss_res

/-- Helper: If `diagSubalgebra S` equals its own centralizer in `S`, then it is maximal toral! -/
theorem isMaximalToral_diagSubalgebra_of_centralizer [IsAlgClosed F] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (S : LieSubalgebra F (Matrix ι ι F))
    (hcent : ∀ X : S, (∀ D ∈ diagSubalgebra S, ⁅D, X⁆ = 0) → X.1.IsDiag) :
    IsMaximalToral (diagSubalgebra S) := by
  refine ⟨isToral_diagSubalgebra S, fun T hT hle => le_antisymm ?_ hle⟩
  have hTab : IsLieAbelian T := lemma_8_1 T hT
  intro X hXT
  exact hcent X fun D hD =>
    congrArg Subtype.val (trivial_lie_zero T T (⟨D, hle hD⟩ : T) (⟨X, hXT⟩ : T))

/-- Diagonal matrices in `A_ℓ = sl(ℓ + 1, F)`. -/
abbrev diagA (ℓ : ℕ) (F : Type*) [Field F] :
    LieSubalgebra F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) :=
  diagSubalgebra (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F)

/-- Diagonal matrices in `B_ℓ = humphreysTypeB ℓ F`. -/
abbrev diagB (ℓ : ℕ) (F : Type*) [Field F] :
    LieSubalgebra F (humphreysTypeB ℓ F) :=
  diagSubalgebra (humphreysTypeB ℓ F)

/-- Diagonal matrices in `C_ℓ = sp(2ℓ, F)`. -/
abbrev diagC (ℓ : ℕ) (F : Type*) [Field F] :
    LieSubalgebra F (LieAlgebra.Symplectic.sp (Fin ℓ) F) :=
  diagSubalgebra (LieAlgebra.Symplectic.sp (Fin ℓ) F)

/-- Diagonal matrices in `D_ℓ = typeD (Fin ℓ) F`. -/
abbrev diagD (ℓ : ℕ) (F : Type*) [Field F] :
    LieSubalgebra F (LieAlgebra.Orthogonal.typeD (Fin ℓ) F) :=
  diagSubalgebra (LieAlgebra.Orthogonal.typeD (Fin ℓ) F)

/-- Helper: Standard paired diagonal matrix `diag(d, -d)` on `Fin ℓ ⊕ Fin ℓ`. -/
def pairedDiagMat {ℓ : ℕ} (d : Fin ℓ → F) : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) F :=
  Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-Matrix.diagonal d)

theorem pairedDiagMat_mem_sp {ℓ : ℕ} (d : Fin ℓ → F) :
    pairedDiagMat d ∈ LieAlgebra.Symplectic.sp (Fin ℓ) F :=
  (HumphreysCh1.mem_sp_fromBlocks_iff _ _ _ _).mpr
    ⟨Matrix.transpose_zero, Matrix.transpose_zero, by simp [Matrix.diagonal_transpose]⟩

theorem pairedDiagMat_mem_typeD {ℓ : ℕ} (d : Fin ℓ → F) :
    pairedDiagMat d ∈ LieAlgebra.Orthogonal.typeD (Fin ℓ) F :=
  (HumphreysCh1.mem_typeD_fromBlocks_iff _ _ _ _).mpr
    ⟨by simp [Matrix.diagonal_transpose], by simp, by simp⟩

/-- Helper: Standard `B_ℓ` diagonal matrix `diag(0, d, -d)` on `Unit ⊕ (Fin ℓ ⊕ Fin ℓ)`. -/
def typeBDiagMat {ℓ : ℕ} (d : Fin ℓ → F) :
    Matrix (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) F :=
  Matrix.fromBlocks 0 0 0 (pairedDiagMat d)

theorem typeBDiagMat_mem_humphreysTypeB {ℓ : ℕ} (d : Fin ℓ → F) :
    typeBDiagMat d ∈ humphreysTypeB ℓ F :=
  (HumphreysCh1.mem_humphreysTypeB_fromBlocks_iff _ _ _ _).mpr
    ⟨by simp, by simp, pairedDiagMat_mem_typeD d⟩

/-- Coordinate linear equivalence `diagA ℓ F ≃ₗ[F] (Fin ℓ → F)`. -/
def diagAEquiv (ℓ : ℕ) (F : Type*) [Field F] : diagA ℓ F ≃ₗ[F] (Fin ℓ → F) where
  toFun D i := D.1.1 i.castSucc i.castSucc
  invFun d :=
    ⟨⟨Matrix.diagonal (Fin.snoc d (-∑ i : Fin ℓ, d i)), by
      simp [LieAlgebra.SpecialLinear.sl, Matrix.traceLinearMap, Matrix.trace,
        Fin.sum_univ_castSucc]⟩, Matrix.isDiag_diagonal _⟩
  left_inv D := by
    apply Subtype.ext; apply Subtype.ext
    have htr : ∑ i : Fin (ℓ + 1), D.1.1 i i = 0 := D.1.2
    rw [Fin.sum_univ_castSucc] at htr
    have hlast : D.1.1 (Fin.last ℓ) (Fin.last ℓ) = -∑ i : Fin ℓ, D.1.1 i.castSucc i.castSucc :=
      eq_neg_of_add_eq_zero_right htr
    ext i j
    by_cases hij : i = j
    · subst hij
      induction i using Fin.lastCases with
      | last => simpa using hlast.symm
      | cast i => simp
    · simp [Matrix.diagonal_apply_ne _ hij, D.2 hij]
  right_inv d := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pairedDiagMat_isDiag {ℓ : ℕ} (d : Fin ℓ → F) : (pairedDiagMat d).IsDiag := by
  rintro (a | a) (b | b) hab
  · exact Matrix.diagonal_apply_ne d (fun h => hab (by rw [h]))
  · simp [pairedDiagMat]
  · simp [pairedDiagMat]
  · have hne : a ≠ b := fun h => hab (by rw [h])
    simp [pairedDiagMat, Matrix.diagonal_apply_ne _ hne]

private theorem typeBDiagMat_isDiag {ℓ : ℕ} (d : Fin ℓ → F) : (typeBDiagMat d).IsDiag := by
  rintro (a | a) (b | b) hab
  · exact absurd (Subsingleton.elim a b ▸ rfl) hab
  · simp [typeBDiagMat]
  · simp [typeBDiagMat]
  · exact pairedDiagMat_isDiag d (fun h => hab (by rw [h]))

/-- Coordinate linear equivalence `diagC ℓ F ≃ₗ[F] (Fin ℓ → F)`. -/
def diagCEquiv (ℓ : ℕ) (F : Type*) [Field F] : diagC ℓ F ≃ₗ[F] (Fin ℓ → F) where
  toFun D i := D.1.1 (Sum.inl i) (Sum.inl i)
  invFun d := ⟨⟨pairedDiagMat d, pairedDiagMat_mem_sp d⟩, pairedDiagMat_isDiag d⟩
  left_inv D := by
    have hD : D.1.1 = Matrix.fromBlocks D.1.1.toBlocks₁₁ D.1.1.toBlocks₁₂
        D.1.1.toBlocks₂₁ D.1.1.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks D.1.1).symm
    obtain ⟨-, -, hmq⟩ := (HumphreysCh1.mem_sp_fromBlocks_iff (F := F) D.1.1.toBlocks₁₁
      D.1.1.toBlocks₁₂ D.1.1.toBlocks₂₁ D.1.1.toBlocks₂₂).mp (hD ▸ D.1.2)
    apply Subtype.ext; apply Subtype.ext
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [pairedDiagMat]
      · simp [pairedDiagMat, Matrix.diagonal_apply_ne _ hij]
        exact (D.2 (by simp [hij])).symm
    · simp [pairedDiagMat]; exact (D.2 (by simp)).symm
    · simp [pairedDiagMat]; exact (D.2 (by simp)).symm
    · by_cases hij : i = j
      · subst hij
        have hq := congrFun (congrFun hmq i) i
        simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.transpose_apply,
          Matrix.neg_apply, Matrix.of_apply] at hq
        simp [pairedDiagMat, hq]
      · simp [pairedDiagMat, Matrix.diagonal_apply_ne _ hij]
        exact (D.2 (by simp [hij])).symm
  right_inv d := by funext i; simp [pairedDiagMat]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem diagCEquiv_apply (ℓ : ℕ) (F : Type*) [Field F] (D : diagC ℓ F) (i : Fin ℓ) :
    diagCEquiv ℓ F D i = D.1.1 (Sum.inl i) (Sum.inl i) := rfl

@[simp] theorem diagCEquiv_symm_val (ℓ : ℕ) (F : Type*) [Field F] (d : Fin ℓ → F) :
    ((diagCEquiv ℓ F).symm d).1.1 = pairedDiagMat d := rfl

/-- Coordinate linear equivalence `diagD ℓ F ≃ₗ[F] (Fin ℓ → F)`. -/
def diagDEquiv (ℓ : ℕ) (F : Type*) [Field F] : diagD ℓ F ≃ₗ[F] (Fin ℓ → F) where
  toFun D i := D.1.1 (Sum.inl i) (Sum.inl i)
  invFun d := ⟨⟨pairedDiagMat d, pairedDiagMat_mem_typeD d⟩, pairedDiagMat_isDiag d⟩
  left_inv D := by
    have hD : D.1.1 = Matrix.fromBlocks D.1.1.toBlocks₁₁ D.1.1.toBlocks₁₂
        D.1.1.toBlocks₂₁ D.1.1.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks D.1.1).symm
    obtain ⟨hq, -, -⟩ := (HumphreysCh1.mem_typeD_fromBlocks_iff (F := F) D.1.1.toBlocks₁₁
      D.1.1.toBlocks₁₂ D.1.1.toBlocks₂₁ D.1.1.toBlocks₂₂).mp (hD ▸ D.1.2)
    apply Subtype.ext; apply Subtype.ext
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [pairedDiagMat]
      · simp [pairedDiagMat, Matrix.diagonal_apply_ne _ hij]
        exact (D.2 (by simp [hij])).symm
    · simp [pairedDiagMat]; exact (D.2 (by simp)).symm
    · simp [pairedDiagMat]; exact (D.2 (by simp)).symm
    · by_cases hij : i = j
      · subst hij
        have hq' := congrFun (congrFun hq i) i
        simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.transpose_apply,
          Matrix.neg_apply, Matrix.of_apply] at hq'
        simp [pairedDiagMat, hq'.symm]
      · simp [pairedDiagMat, Matrix.diagonal_apply_ne _ hij]
        exact (D.2 (by simp [hij])).symm
  right_inv d := by funext i; simp [pairedDiagMat]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem diagDEquiv_apply (ℓ : ℕ) (F : Type*) [Field F] (D : diagD ℓ F) (i : Fin ℓ) :
    diagDEquiv ℓ F D i = D.1.1 (Sum.inl i) (Sum.inl i) := rfl

@[simp] theorem diagDEquiv_symm_val (ℓ : ℕ) (F : Type*) [Field F] (d : Fin ℓ → F) :
    ((diagDEquiv ℓ F).symm d).1.1 = pairedDiagMat d := rfl

/-- Coordinate linear equivalence `diagB ℓ F ≃ₗ[F] (Fin ℓ → F)` (`char F ≠ 2`). -/
def diagBEquiv (ℓ : ℕ) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    diagB ℓ F ≃ₗ[F] (Fin ℓ → F) where
  toFun D i := D.1.1 (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))
  invFun d := ⟨⟨typeBDiagMat d, typeBDiagMat_mem_humphreysTypeB d⟩, typeBDiagMat_isDiag d⟩
  left_inv D := by
    have hD : D.1.1 = Matrix.fromBlocks D.1.1.toBlocks₁₁ D.1.1.toBlocks₁₂
        D.1.1.toBlocks₂₁ D.1.1.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks D.1.1).symm
    obtain ⟨ha, -, hD22⟩ := (HumphreysCh1.mem_humphreysTypeB_fromBlocks_iff (F := F) D.1.1.toBlocks₁₁
      D.1.1.toBlocks₁₂ D.1.1.toBlocks₂₁ D.1.1.toBlocks₂₂).mp (hD ▸ D.1.2)
    have ha0 : D.1.1 (Sum.inl ()) (Sum.inl ()) = 0 :=
      HumphreysCh1.eq_zero_of_eq_neg h2 (congrFun (congrFun ha ()) ())
    have hD22_eq : D.1.1.toBlocks₂₂ = Matrix.fromBlocks D.1.1.toBlocks₂₂.toBlocks₁₁
        D.1.1.toBlocks₂₂.toBlocks₁₂ D.1.1.toBlocks₂₂.toBlocks₂₁ D.1.1.toBlocks₂₂.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks _).symm
    obtain ⟨hq, -, -⟩ := (HumphreysCh1.mem_typeD_fromBlocks_iff (F := F)
      D.1.1.toBlocks₂₂.toBlocks₁₁ D.1.1.toBlocks₂₂.toBlocks₁₂
      D.1.1.toBlocks₂₂.toBlocks₂₁ D.1.1.toBlocks₂₂.toBlocks₂₂).mp (hD22_eq ▸ hD22)
    apply Subtype.ext; apply Subtype.ext
    ext (a | (i | i)) (b | (j | j))
    · simp [typeBDiagMat, ha0]
    · simp [typeBDiagMat]; exact (D.2 (by simp)).symm
    · simp [typeBDiagMat]; exact (D.2 (by simp)).symm
    · simp [typeBDiagMat]; exact (D.2 (by simp)).symm
    · by_cases hij : i = j
      · subst hij; simp [typeBDiagMat, pairedDiagMat]
      · simp [typeBDiagMat, pairedDiagMat, hij]
        exact (D.2 (by simp [hij])).symm
    · simp [typeBDiagMat, pairedDiagMat]; exact (D.2 (by simp)).symm
    · simp [typeBDiagMat]; exact (D.2 (by simp)).symm
    · simp [typeBDiagMat, pairedDiagMat]; exact (D.2 (by simp)).symm
    · by_cases hij : i = j
      · subst hij
        have hq' := congrFun (congrFun hq i) i
        simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.transpose_apply,
          Matrix.neg_apply, Matrix.of_apply] at hq'
        simp [typeBDiagMat, pairedDiagMat, hq'.symm]
      · simp [typeBDiagMat, pairedDiagMat, hij]
        exact (D.2 (by simp [hij])).symm
  right_inv d := by funext i; simp [typeBDiagMat, pairedDiagMat]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem diagBEquiv_apply (ℓ : ℕ) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    (D : diagB ℓ F) (i : Fin ℓ) :
    diagBEquiv ℓ F h2 D i = D.1.1 (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) := rfl

@[simp] theorem diagBEquiv_symm_val (ℓ : ℕ) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    (d : Fin ℓ → F) :
    ((diagBEquiv ℓ F h2).symm d).1.1 = typeBDiagMat d := rfl

end ClassicalDiagonal

/-! ## Exercise 8.1 (p. 40) -/

/-- **Exercise 8.1** (Humphreys p. 40): For every classical linear Lie algebra `L` of type
`A_ℓ, B_ℓ, C_ℓ, D_ℓ` (`ℓ ≥ 1`, `CharZero F`, `IsAlgClosed F`), the set of all diagonal matrices in
`L` is a maximal toral subalgebra of dimension `ℓ`. -/
theorem exercise_8_1 {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] (ℓ : ℕ) :
    (IsMaximalToral (diagA ℓ F) ∧ Module.finrank F (diagA ℓ F) = ℓ) ∧
    (IsMaximalToral (diagB ℓ F) ∧ Module.finrank F (diagB ℓ F) = ℓ) ∧
    (IsMaximalToral (diagC ℓ F) ∧ Module.finrank F (diagC ℓ F) = ℓ) ∧
    (IsMaximalToral (diagD ℓ F) ∧ Module.finrank F (diagD ℓ F) = ℓ) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- `A_ℓ` maximal toral
    refine isMaximalToral_diagSubalgebra_of_centralizer _ fun X hX i j hij => ?_
    let D : LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F :=
      LieAlgebra.SpecialLinear.singleSubSingle i j (1 : F)
    have hD : D ∈ diagA ℓ F := fun r s hrs => by
      change (Matrix.single i i (1 : F) - Matrix.single j j (1 : F)) r s = 0
      have h1 : ¬ (i = r ∧ i = s) := fun ⟨a, b⟩ => hrs (a.symm.trans b)
      have h2 : ¬ (j = r ∧ j = s) := fun ⟨a, b⟩ => hrs (a.symm.trans b)
      simp [h1, h2]
    have h0 := congrFun (congrFun (congrArg Subtype.val (hX D hD)) i) j
    change (D.1 * X.1 - X.1 * D.1) i j = 0 at h0
    rw [diag_lie_apply hD] at h0
    have hval : D.1 i i - D.1 j j = 2 := by
      change (Matrix.single i i (1 : F) - Matrix.single j j (1 : F)) i i -
        (Matrix.single i i (1 : F) - Matrix.single j j (1 : F)) j j = 2
      simp [hij, hij.symm]; ring
    rw [hval] at h0
    exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
  · rw [(diagAEquiv ℓ F).finrank_eq]; simp
  · -- `B_ℓ` maximal toral
    refine isMaximalToral_diagSubalgebra_of_centralizer _ fun X hX a b hab => ?_
    have huse : ∀ (k : Fin ℓ),
        let D : humphreysTypeB ℓ F := ⟨typeBDiagMat (Pi.single k (1 : F)),
          typeBDiagMat_mem_humphreysTypeB _⟩
        (D.1 a a - D.1 b b) * X.1 a b = 0 := fun k => by
      let D : humphreysTypeB ℓ F := ⟨typeBDiagMat (Pi.single k (1 : F)),
        typeBDiagMat_mem_humphreysTypeB _⟩
      have hD : D ∈ diagB ℓ F := (diagBEquiv ℓ F two_ne_zero |>.symm (Pi.single k 1)).2
      have h0 := congrFun (congrFun (congrArg Subtype.val (hX D hD)) a) b
      change (D.1 * X.1 - X.1 * D.1) a b = 0 at h0
      rwa [diag_lie_apply hD] at h0
    rcases a with ⟨⟩ | (i | i) <;> rcases b with ⟨⟩ | (j | j)
    · exact absurd rfl hab
    · have h := huse j; simp [typeBDiagMat, pairedDiagMat] at h; exact h
    · have h := huse j; simp [typeBDiagMat, pairedDiagMat] at h; exact h
    · have h := huse i; simp [typeBDiagMat, pairedDiagMat] at h; exact h
    · have hij : i ≠ j := fun heq => hab (by rw [heq])
      have h := huse i; simp [typeBDiagMat, pairedDiagMat, Pi.single_eq_of_ne hij.symm] at h; exact h
    · have h := huse i
      by_cases hij : i = j
      · subst hij; simp [typeBDiagMat, pairedDiagMat] at h; exact h
      · simp [typeBDiagMat, pairedDiagMat, Pi.single_eq_of_ne (Ne.symm hij)] at h; exact h
    · have h := huse i; simp [typeBDiagMat, pairedDiagMat] at h; exact h
    · have h := huse i
      by_cases hij : i = j
      · subst hij; simp [typeBDiagMat, pairedDiagMat] at h
        exact h.resolve_left (by norm_num)
      · simp [typeBDiagMat, pairedDiagMat, Pi.single_eq_of_ne (Ne.symm hij)] at h; exact h
    · have hij : i ≠ j := fun heq => hab (by rw [heq])
      have h := huse i; simp [typeBDiagMat, pairedDiagMat, Pi.single_eq_of_ne hij.symm] at h; exact h
  · rw [(diagBEquiv ℓ F two_ne_zero).finrank_eq]; simp
  · -- `C_ℓ` maximal toral
    refine isMaximalToral_diagSubalgebra_of_centralizer _ fun X hX a b hab => ?_
    have huse : ∀ (k : Fin ℓ),
        let D : LieAlgebra.Symplectic.sp (Fin ℓ) F :=
          ⟨pairedDiagMat (Pi.single k (1 : F)), pairedDiagMat_mem_sp _⟩
        (D.1 a a - D.1 b b) * X.1 a b = 0 := fun k => by
      let D : LieAlgebra.Symplectic.sp (Fin ℓ) F :=
        ⟨pairedDiagMat (Pi.single k (1 : F)), pairedDiagMat_mem_sp _⟩
      have hD : D ∈ diagC ℓ F := (diagCEquiv ℓ F |>.symm (Pi.single k 1)).2
      have h0 := congrFun (congrFun (congrArg Subtype.val (hX D hD)) a) b
      change (D.1 * X.1 - X.1 * D.1) a b = 0 at h0
      rwa [diag_lie_apply hD] at h0
    rcases a with i | i <;> rcases b with j | j
    · have hij : i ≠ j := fun heq => hab (by rw [heq])
      have h := huse i; simp [pairedDiagMat, Pi.single_eq_of_ne hij.symm] at h; exact h
    · have h := huse i
      by_cases hij : i = j
      · subst hij; simp [pairedDiagMat] at h; exact h
      · simp [pairedDiagMat, Pi.single_eq_of_ne (Ne.symm hij)] at h; exact h
    · have h := huse i
      by_cases hij : i = j
      · subst hij; simp [pairedDiagMat] at h
        exact h.resolve_left (by norm_num)
      · simp [pairedDiagMat, Pi.single_eq_of_ne (Ne.symm hij)] at h; exact h
    · have hij : i ≠ j := fun heq => hab (by rw [heq])
      have h := huse i; simp [pairedDiagMat, Pi.single_eq_of_ne hij.symm] at h; exact h
  · rw [(diagCEquiv ℓ F).finrank_eq]; simp
  · -- `D_ℓ` maximal toral
    refine isMaximalToral_diagSubalgebra_of_centralizer _ fun X hX a b hab => ?_
    have huse : ∀ (k : Fin ℓ),
        let D : LieAlgebra.Orthogonal.typeD (Fin ℓ) F :=
          ⟨pairedDiagMat (Pi.single k (1 : F)), pairedDiagMat_mem_typeD _⟩
        (D.1 a a - D.1 b b) * X.1 a b = 0 := fun k => by
      let D : LieAlgebra.Orthogonal.typeD (Fin ℓ) F :=
        ⟨pairedDiagMat (Pi.single k (1 : F)), pairedDiagMat_mem_typeD _⟩
      have hD : D ∈ diagD ℓ F := (diagDEquiv ℓ F |>.symm (Pi.single k 1)).2
      have h0 := congrFun (congrFun (congrArg Subtype.val (hX D hD)) a) b
      change (D.1 * X.1 - X.1 * D.1) a b = 0 at h0
      rwa [diag_lie_apply hD] at h0
    rcases a with i | i <;> rcases b with j | j
    · have hij : i ≠ j := fun heq => hab (by rw [heq])
      have h := huse i; simp [pairedDiagMat, Pi.single_eq_of_ne hij.symm] at h; exact h
    · have h := huse i
      by_cases hij : i = j
      · subst hij; simp [pairedDiagMat] at h; exact h
      · simp [pairedDiagMat, Pi.single_eq_of_ne (Ne.symm hij)] at h; exact h
    · have h := huse i
      by_cases hij : i = j
      · subst hij; simp [pairedDiagMat] at h
        exact h.resolve_left (by norm_num)
      · simp [pairedDiagMat, Pi.single_eq_of_ne (Ne.symm hij)] at h; exact h
    · have hij : i ≠ j := fun heq => hab (by rw [heq])
      have h := huse i; simp [pairedDiagMat, Pi.single_eq_of_ne hij.symm] at h; exact h
  · rw [(diagDEquiv ℓ F).finrank_eq]; simp

/-! ## Exercises 8.2 & 8.3 (p. 40) — Explicit Roots, Root Spaces, Coroots, and Killing Form on `H` -/

section Ex8_2_and_8_3

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- Helper: Coordinate functional `ε_i` on `diagA ℓ F` (`D ↦ D i i`). -/
def epsA (ℓ : ℕ) (F : Type*) [Field F] (i : Fin (ℓ + 1)) : Module.Dual F (diagA ℓ F) where
  toFun D := D.1.1 i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem epsA_apply (ℓ : ℕ) (F : Type*) [Field F] (i : Fin (ℓ + 1)) (D : diagA ℓ F) :
    epsA ℓ F i D = D.1.1 i i := rfl

/-- Helper: Coordinate functional `ε_i` on `diagB ℓ F` (`D ↦ D (inr (inl i)) (inr (inl i))`). -/
def epsB (ℓ : ℕ) (F : Type*) [Field F] (i : Fin ℓ) : Module.Dual F (diagB ℓ F) where
  toFun D := D.1.1 (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem epsB_apply (ℓ : ℕ) (F : Type*) [Field F] (i : Fin ℓ) (D : diagB ℓ F) :
    epsB ℓ F i D = D.1.1 (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) := rfl

@[simp] theorem epsB_diagBEquiv_symm (ℓ : ℕ) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    (i : Fin ℓ) (d : Fin ℓ → F) :
    epsB ℓ F i ((diagBEquiv ℓ F h2).symm d) = d i := by
  simp [epsB_apply, diagBEquiv, typeBDiagMat, pairedDiagMat]

/-- Helper: Coordinate functional `ε_i` on `diagC ℓ F` (`D ↦ D (inl i) (inl i)`). -/
def epsC (ℓ : ℕ) (F : Type*) [Field F] (i : Fin ℓ) : Module.Dual F (diagC ℓ F) where
  toFun D := D.1.1 (Sum.inl i) (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem epsC_apply (ℓ : ℕ) (F : Type*) [Field F] (i : Fin ℓ) (D : diagC ℓ F) :
    epsC ℓ F i D = D.1.1 (Sum.inl i) (Sum.inl i) := rfl

@[simp] theorem epsC_diagCEquiv_symm (ℓ : ℕ) (F : Type*) [Field F] (i : Fin ℓ) (d : Fin ℓ → F) :
    epsC ℓ F i ((diagCEquiv ℓ F).symm d) = d i := by
  simp [epsC_apply, diagCEquiv, pairedDiagMat]

/-- Helper: Coordinate functional `ε_i` on `diagD ℓ F` (`D ↦ D (inl i) (inl i)`). -/
def epsD (ℓ : ℕ) (F : Type*) [Field F] (i : Fin ℓ) : Module.Dual F (diagD ℓ F) where
  toFun D := D.1.1 (Sum.inl i) (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem epsD_apply (ℓ : ℕ) (F : Type*) [Field F] (i : Fin ℓ) (D : diagD ℓ F) :
    epsD ℓ F i D = D.1.1 (Sum.inl i) (Sum.inl i) := rfl

@[simp] theorem epsD_diagDEquiv_symm (ℓ : ℕ) (F : Type*) [Field F] (i : Fin ℓ) (d : Fin ℓ → F) :
    epsD ℓ F i ((diagDEquiv ℓ F).symm d) = d i := by
  simp [epsD_apply, diagDEquiv, pairedDiagMat]

/-- Helper: Number of off-diagonal pairs `{(i, j) : Fin ℓ × Fin ℓ | i ≠ j}` is `ℓ * (ℓ - 1)`. -/
private theorem card_ne_pairs (ℓ : ℕ) :
    Fintype.card { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 } = ℓ * (ℓ - 1) := by
  have hcomp : Fintype.card { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 } =
      Fintype.card (Fin ℓ × Fin ℓ) - Fintype.card { p : Fin ℓ × Fin ℓ // p.1 = p.2 } :=
    Fintype.card_subtype_compl (fun p : Fin ℓ × Fin ℓ => p.1 = p.2)
  have hdiag : Fintype.card { p : Fin ℓ × Fin ℓ // p.1 = p.2 } = ℓ := by
    let e : Fin ℓ ≃ { p : Fin ℓ × Fin ℓ // p.1 = p.2 } :=
      { toFun := fun i => ⟨(i, i), rfl⟩
        invFun := fun p => p.1.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, h⟩ => by dsimp only at h; subst h; rfl }
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hprod : Fintype.card (Fin ℓ × Fin ℓ) = ℓ * ℓ := by simp
  rw [hcomp, hprod, hdiag]
  cases ℓ with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

/-- **Exercise 8.2 (`A_ℓ = sl(ℓ + 1, F)`) & Exercise 8.3 (`A_ℓ`)** (Humphreys p. 40):
For `A_ℓ` (`ℓ ≥ 1`), the roots relative to `H = diagA ℓ F` are precisely `ε_i - ε_j` (`i ≠ j`),
each root space is `F ∙ E_{ij}`, the coroot is `h_{ε_i - ε_j} = E_{ii} - E_{jj}` (expressed as
a signed sum of the §1.2 basis `h_k = E_{kk} - E_{k+1, k+1}`), and the Killing form on `H` is
`κ(D₁, D₂) = 2(ℓ + 1) ∑_i D₁ i i * D₂ i i`. -/
theorem exercise_8_2_and_8_3_typeA (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    have : LieAlgebra.HasTrivialRadical F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) :=
      (exercise_6_5_b_repaired (F := F)).1 ℓ hℓ
    have : LieAlgebra.IsKilling F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) :=
      (LieAlgebra.hasTrivialRadical_iff_isKilling F _).mp ((exercise_6_5_b_repaired (F := F)).1 ℓ hℓ)
    have : (diagA ℓ F).IsCartanSubalgebra :=
      isCartanSubalgebra_of_isMaximalToral (diagA ℓ F) (exercise_8_1 ℓ).1.1
    have : LieModule.IsTriangularizable F (diagA ℓ F) (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) :=
      isTriangularizable_of_isToral (diagA ℓ F) (exercise_8_1 ℓ).1.1.1
    let Idx := { p : Fin (ℓ + 1) × Fin (ℓ + 1) // p.1 ≠ p.2 }
    let rootFun : Idx → Module.Dual F (diagA ℓ F) := fun p => epsA ℓ F p.1.1 - epsA ℓ F p.1.2
    let rootVec : Idx → LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F :=
      fun p => LieAlgebra.SpecialLinear.single p.1.1 p.1.2 p.2 (1 : F)
    (diagA ℓ F).root.card = (ℓ + 1) * ℓ ∧
    (∀ α ∈ (diagA ℓ F).root, ∃! p : Idx, (α : Module.Dual F (diagA ℓ F)) = rootFun p) ∧
    (∀ p : Idx, (LieAlgebra.rootSpace (diagA ℓ F) (rootFun p : diagA ℓ F → F)).toSubmodule =
      F ∙ rootVec p) ∧
    (∀ p : Idx,
      let hα : diagA ℓ F := ⟨LieAlgebra.SpecialLinear.singleSubSingle p.1.1 p.1.2 (1 : F), fun r s hrs => by
        change (Matrix.single p.1.1 p.1.1 (1 : F) - Matrix.single p.1.2 p.1.2 (1 : F)) r s = 0
        have h1 : ¬ (p.1.1 = r ∧ p.1.1 = s) := fun ⟨a, b⟩ => hrs (a.symm.trans b)
        have h2 : ¬ (p.1.2 = r ∧ p.1.2 = s) := fun ⟨a, b⟩ => hrs (a.symm.trans b)
        simp [h1, h2]⟩
      ⁅rootVec p, LieAlgebra.SpecialLinear.single p.1.2 p.1.1 p.2.symm (1 : F)⁆ = (hα : LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) ∧
      rootFun p hα = 2) ∧
    (∀ D₁ D₂ : diagA ℓ F,
      killingForm F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) D₁ D₂ =
        2 * ((ℓ + 1 : ℕ) : F) * ∑ i : Fin (ℓ + 1), D₁.1.1 i i * D₂.1.1 i i) := by
  intro _ _ _ _ Idx rootFun rootVec
  have : LieAlgebra.HasTrivialRadical F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) :=
    (exercise_6_5_b_repaired (F := F)).1 ℓ hℓ
  have : LieAlgebra.IsKilling F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) :=
    (LieAlgebra.hasTrivialRadical_iff_isKilling F _).mp ((exercise_6_5_b_repaired (F := F)).1 ℓ hℓ)
  have : (diagA ℓ F).IsCartanSubalgebra :=
    isCartanSubalgebra_of_isMaximalToral (diagA ℓ F) (exercise_8_1 ℓ).1.1
  have : LieModule.IsTriangularizable F (diagA ℓ F) (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) :=
    isTriangularizable_of_isToral (diagA ℓ F) (exercise_8_1 ℓ).1.1.1
  have hcard_idx : Fintype.card Idx = (ℓ + 1) * ℓ := by
    simpa [Idx] using card_ne_pairs (ℓ + 1)
  have hdim_sl : Module.finrank F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) = (ℓ + 1) * (ℓ + 1) - 1 := by
    rw [HumphreysCh1.finrank_sl_succ (F := F) ℓ, sq]
  have hcard_eq : Module.finrank F (diagA ℓ F) + Fintype.card Idx =
      Module.finrank F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) := by
    rw [(exercise_8_1 ℓ).1.2, hcard_idx, hdim_sl]
    have : 1 ≤ (ℓ + 1) * (ℓ + 1) := by nlinarith
    zify [this]; ring
  have hsingle_diag : ∀ (a b : Fin (ℓ + 1)) (hab : a ≠ b),
      (LieAlgebra.SpecialLinear.singleSubSingle a b (1 : F) : LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) ∈
        diagA ℓ F := fun a b _ r s hrs => by
    change (Matrix.single a a (1 : F) - Matrix.single b b (1 : F)) r s = 0
    have h1 : ¬ (a = r ∧ a = s) := fun ⟨x, y⟩ => hrs (x.symm.trans y)
    have h2 : ¬ (b = r ∧ b = s) := fun ⟨x, y⟩ => hrs (x.symm.trans y)
    simp [h1, h2]
  have hf_inj : Function.Injective rootFun := by
    intro ⟨⟨i, j⟩, hij⟩ ⟨⟨a, b⟩, hab⟩ heq
    -- Evaluate `rootFun` on `E_{kk} - E_{mm}` to recover `i = a` and `j = b`!
    -- Specifically, test against `E_{ii} - E_{jj}`: LHS = `2`, RHS = `(δ_{ai} - δ_{aj}) - (δ_{bi} - δ_{bj})`!
    -- That equals `2` ONLY when `a = i` and `b = j` (since `i ≠ j` and `a ≠ b`)!
    let D : diagA ℓ F := ⟨LieAlgebra.SpecialLinear.singleSubSingle i j (1 : F), hsingle_diag i j hij⟩
    have hv := congrArg (fun f : Module.Dual F (diagA ℓ F) => f D) heq
    simp only [rootFun, LinearMap.sub_apply, epsA_apply, D,
      LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
      and_self, ↓reduceIte, hij, hij.symm] at hv
    have h2 : (2 : F) = (if i = a then 1 else 0) - (if j = a then 1 else 0) -
        ((if i = b then 1 else 0) - (if j = b then 1 else 0)) := by
      rw [show (2 : F) = 1 - 0 - (0 - 1) by ring]; exact hv
    by_cases hia : i = a <;> by_cases hja : j = a <;> by_cases hib : i = b <;> by_cases hjb : j = b
    all_goals
      first | (subst hia; subst hjb; rfl)
            | exact absurd (hia.trans hja.symm) hij
            | exact absurd (hia.symm.trans hib) hab
            | exact absurd (hja.symm.trans hjb) hab
            | (exfalso; simp only [hia, hja, hib, hjb, hab, hab.symm, ↓reduceIte] at h2; norm_num at h2)
  have hf_ne : ∀ p : Idx, rootFun p ≠ 0 := fun ⟨⟨i, j⟩, hij⟩ h0 => by
    let D : diagA ℓ F := ⟨LieAlgebra.SpecialLinear.singleSubSingle i j (1 : F), hsingle_diag i j hij⟩
    have hv := congrArg (fun f : Module.Dual F (diagA ℓ F) => f D) h0
    simp only [rootFun, LinearMap.sub_apply, LinearMap.zero_apply, epsA_apply,
      D, LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.sub_apply,
      Matrix.single_apply, and_self, ↓reduceIte, hij, hij.symm] at hv
    exact two_ne_zero (by linear_combination hv : (2 : F) = 0)
  have hv_ne : ∀ p : Idx, rootVec p ≠ 0 := fun ⟨⟨i, j⟩, hij⟩ h0 => by
    have h := congrFun (congrFun (congrArg Subtype.val h0) i) j
    simp [rootVec] at h
  have hv_eig : ∀ (p : Idx) (D : diagA ℓ F), ⁅(D : LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F), rootVec p⁆ =
      rootFun p D • rootVec p := fun ⟨⟨i, j⟩, hij⟩ D => by
    apply Subtype.ext; ext r s
    change (D.1.1 * Matrix.single i j (1 : F) - Matrix.single i j (1 : F) * D.1.1) r s =
      (D.1.1 i i - D.1.1 j j) * Matrix.single i j (1 : F) r s
    rw [diag_lie_apply D.2]
    by_cases h : i = r ∧ j = s
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  obtain ⟨hRcard, hRbij, hRspan, -⟩ :=
    roots_and_killing_of_exhaustion (diagA ℓ F) (exercise_8_1 ℓ).1.1 rootFun rootVec
      hf_inj hf_ne hv_ne hv_eig hcard_eq
  refine ⟨hRcard.trans hcard_idx, hRbij, hRspan, fun ⟨⟨i, j⟩, hij⟩ => ?_, fun D₁ D₂ => ?_⟩
  · refine ⟨?_, ?_⟩
    · apply Subtype.ext
      change ⁅Matrix.single i j (1 : F), Matrix.single j i (1 : F)⁆ =
        Matrix.single i i (1 : F) - Matrix.single j j (1 : F)
      rw [HumphreysCh1.matrix_unit_bracket]
      simp
    · simp [rootFun, LieAlgebra.SpecialLinear.val_singleSubSingle, hij, hij.symm]; ring
  · rw [killingForm_sl_apply]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · intro k _ hki; rw [D₁.2 (Ne.symm hki), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Index type for the `2ℓ²` roots of `B_ℓ` (`±ε_i`, `ε_i - ε_j`, `±(ε_i + ε_j)`). -/
abbrev TypeBRootIdx (ℓ : ℕ) : Type :=
  (Bool × Fin ℓ) ⊕ { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 } ⊕
  (Bool × { p : Fin ℓ × Fin ℓ // p.1 < p.2 })

/-- Index type for the `2ℓ²` roots of `C_ℓ` (`±2ε_i`, `ε_i - ε_j`, `±(ε_i + ε_j)`). -/
abbrev TypeCRootIdx (ℓ : ℕ) : Type :=
  (Bool × Fin ℓ) ⊕ { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 } ⊕
  (Bool × { p : Fin ℓ × Fin ℓ // p.1 < p.2 })

/-- Index type for the `2ℓ(ℓ - 1)` roots of `D_ℓ` (`ε_i - ε_j`, `±(ε_i + ε_j)`). -/
abbrev TypeDRootIdx (ℓ : ℕ) : Type :=
  { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 } ⊕ (Bool × { p : Fin ℓ × Fin ℓ // p.1 < p.2 })

/-- Helper: Number of strict pairs `{(i, j) : Fin ℓ × Fin ℓ | i < j}` satisfies `2 * card = ℓ * (ℓ - 1)`. -/
private theorem two_mul_card_lt_pairs (ℓ : ℕ) :
    2 * Fintype.card { p : Fin ℓ × Fin ℓ // p.1 < p.2 } = ℓ * (ℓ - 1) := by
  let Slt := { p : Fin ℓ × Fin ℓ // p.1 < p.2 }
  let Sgt := { p : Fin ℓ × Fin ℓ // p.2 < p.1 }
  let Sne := { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 }
  have hswap : Fintype.card Slt = Fintype.card Sgt := Fintype.card_congr
    { toFun := fun ⟨⟨a, b⟩, h⟩ => ⟨(b, a), h⟩
      invFun := fun ⟨⟨a, b⟩, h⟩ => ⟨(b, a), h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : Fintype.card Sne = Fintype.card Slt + Fintype.card Sgt := by
    let e : Sne ≃ Slt ⊕ Sgt :=
      { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
          if h : a < b then Sum.inl ⟨(a, b), h⟩ else Sum.inr ⟨(a, b), lt_of_le_of_ne (not_lt.mp h) hab.symm⟩
        invFun := fun
          | Sum.inl ⟨⟨a, b⟩, h⟩ => ⟨(a, b), ne_of_lt h⟩
          | Sum.inr ⟨⟨a, b⟩, h⟩ => ⟨(a, b), ne_of_gt h⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ => by by_cases h : a < b <;> simp [h]
        right_inv := fun
          | Sum.inl ⟨⟨a, b⟩, h⟩ => by simp [h]
          | Sum.inr ⟨⟨a, b⟩, h⟩ => by simp [not_lt.mpr (le_of_lt h)] }
    rw [Fintype.card_congr e, Fintype.card_sum]
  have hne : Fintype.card Sne = ℓ * (ℓ - 1) := card_ne_pairs ℓ
  change 2 * Fintype.card Slt = ℓ * (ℓ - 1)
  omega

private theorem card_typeDRootIdx (ℓ : ℕ) :
    Fintype.card (TypeDRootIdx ℓ) = 2 * ℓ * (ℓ - 1) := by
  have hlt := two_mul_card_lt_pairs ℓ
  have hne := card_ne_pairs ℓ
  simp only [TypeDRootIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hne, hlt]
  ring

omit [CharZero F] [IsAlgClosed F] in
/-- Helper: Sum of `(a_i - a_j)(b_i - b_j)` over `i ≠ j` plus `2(a_i + a_j)(b_i + b_j)` over `i < j`. -/
private theorem sum_diff_add_sum_add_roots {ℓ : ℕ} (a b : Fin ℓ → F) :
    (∑ p : { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 }, (a p.1.1 - a p.1.2) * (b p.1.1 - b p.1.2)) +
    (∑ s : Bool × { p : Fin ℓ × Fin ℓ // p.1 < p.2 },
      ((if s.1 then (1 : F) else -1) * (a s.2.1.1 + a s.2.1.2)) *
      ((if s.1 then (1 : F) else -1) * (b s.2.1.1 + b s.2.1.2))) =
    4 * ((ℓ : F) - 1) * ∑ i : Fin ℓ, a i * b i := by
  have h1 : ∑ p : { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 }, (a p.1.1 - a p.1.2) * (b p.1.1 - b p.1.2) =
      2 * (ℓ : F) * (∑ i : Fin ℓ, a i * b i) - 2 * (∑ i : Fin ℓ, a i) * (∑ j : Fin ℓ, b j) := by
    have hsub : ∑ p : { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 }, (a p.1.1 - a p.1.2) * (b p.1.1 - b p.1.2) =
        ∑ p : Fin ℓ × Fin ℓ, (a p.1 - a p.2) * (b p.1 - b p.2) := by
      have hst : ∑ p : { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 }, (a p.1.1 - a p.1.2) * (b p.1.1 - b p.1.2) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin ℓ × Fin ℓ => p.1 ≠ p.2),
            (a p.1 - a p.2) * (b p.1 - b p.2) :=
        (Finset.sum_subtype (Finset.univ.filter fun p : Fin ℓ × Fin ℓ => p.1 ≠ p.2)
          (fun _ => by simp) (fun p => (a p.1 - a p.2) * (b p.1 - b p.2))).symm
      rw [hst]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
      have heq : p.1 = p.2 := by simpa using hp
      rw [heq, sub_self, zero_mul]
    rw [hsub, Fintype.sum_prod_type]
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
    have s1 : (∑ x : Fin ℓ, ∑ _y : Fin ℓ, a x * b x) = (ℓ : F) * ∑ x : Fin ℓ, a x * b x := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    have s2 : (∑ x : Fin ℓ, ∑ y : Fin ℓ, a x * b y) = (∑ x : Fin ℓ, a x) * (∑ y : Fin ℓ, b y) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have s3 : (∑ x : Fin ℓ, ∑ y : Fin ℓ, a y * b x) = (∑ y : Fin ℓ, a y) * (∑ x : Fin ℓ, b x) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have s4 : (∑ _x : Fin ℓ, ∑ y : Fin ℓ, a y * b y) = (ℓ : F) * ∑ y : Fin ℓ, a y * b y := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [s1, s2, s3, s4]; ring
  have h2 : ∑ s : Bool × { p : Fin ℓ × Fin ℓ // p.1 < p.2 },
        ((if s.1 then (1 : F) else -1) * (a s.2.1.1 + a s.2.1.2)) *
        ((if s.1 then (1 : F) else -1) * (b s.2.1.1 + b s.2.1.2)) =
      (2 * (ℓ : F) - 4) * (∑ i : Fin ℓ, a i * b i) + 2 * (∑ i : Fin ℓ, a i) * (∑ j : Fin ℓ, b j) := by
    let e : Bool × { p : Fin ℓ × Fin ℓ // p.1 < p.2 } ≃ { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 } :=
      { toFun := fun
          | (true, ⟨⟨i, j⟩, h⟩) => ⟨(i, j), ne_of_lt h⟩
          | (false, ⟨⟨i, j⟩, h⟩) => ⟨(j, i), ne_of_gt h⟩
        invFun := fun ⟨⟨i, j⟩, hij⟩ =>
          if h : i < j then (true, ⟨(i, j), h⟩)
          else (false, ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩)
        left_inv := fun
          | (true, ⟨⟨i, j⟩, h⟩) => by simp [h]
          | (false, ⟨⟨i, j⟩, h⟩) => by simp [not_lt.mpr (le_of_lt h)]
        right_inv := fun ⟨⟨i, j⟩, hij⟩ => by by_cases h : i < j <;> simp [h] }
    have hreidx : ∑ s : Bool × { p : Fin ℓ × Fin ℓ // p.1 < p.2 },
          ((if s.1 then (1 : F) else -1) * (a s.2.1.1 + a s.2.1.2)) *
          ((if s.1 then (1 : F) else -1) * (b s.2.1.1 + b s.2.1.2)) =
        ∑ p : { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 }, (a p.1.1 + a p.1.2) * (b p.1.1 + b p.1.2) := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun s _ => ?_
      rcases s with ⟨b', ⟨⟨i, j⟩, h⟩⟩
      cases b' with
      | false => simp [e]; ring
      | true => simp [e]
    rw [hreidx]
    have hadd : (∑ p : { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 }, (a p.1.1 + a p.1.2) * (b p.1.1 + b p.1.2)) +
        4 * (∑ i : Fin ℓ, a i * b i) =
        ∑ p : Fin ℓ × Fin ℓ, (a p.1 + a p.2) * (b p.1 + b p.2) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin ℓ × Fin ℓ => p.1 ≠ p.2) (fun p => (a p.1 + a p.2) * (b p.1 + b p.2))
      rw [← hsplit]
      congr 1
      · exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin ℓ × Fin ℓ => p.1 ≠ p.2)
          (fun _ => by simp) (fun p => (a p.1 + a p.2) * (b p.1 + b p.2))).symm
      · rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun i : Fin ℓ => (i, i))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
          (fun i _ j _ h => (Prod.mk.inj h).1)
          (fun p hp => by
            have hpeq : p.1 = p.2 := by simpa using (Finset.mem_filter.mp hp).2
            exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hpeq⟩)
          fun i _ => by ring
    have hfull : ∑ p : Fin ℓ × Fin ℓ, (a p.1 + a p.2) * (b p.1 + b p.2) =
        2 * (ℓ : F) * (∑ i : Fin ℓ, a i * b i) + 2 * (∑ i : Fin ℓ, a i) * (∑ j : Fin ℓ, b j) := by
      rw [Fintype.sum_prod_type]
      simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
      have s1 : (∑ x : Fin ℓ, ∑ _y : Fin ℓ, a x * b x) = (ℓ : F) * ∑ x : Fin ℓ, a x * b x := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      have s2 : (∑ x : Fin ℓ, ∑ y : Fin ℓ, a x * b y) = (∑ x : Fin ℓ, a x) * (∑ y : Fin ℓ, b y) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have s3 : (∑ x : Fin ℓ, ∑ y : Fin ℓ, a y * b x) = (∑ y : Fin ℓ, a y) * (∑ x : Fin ℓ, b x) := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have s4 : (∑ _x : Fin ℓ, ∑ y : Fin ℓ, a y * b y) = (ℓ : F) * ∑ y : Fin ℓ, a y * b y := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [s1, s2, s3, s4]; ring
    linear_combination hadd + hfull
  rw [h1, h2]; ring

/-- Helper: Root vectors of `D_ℓ = typeD (Fin ℓ) F`. -/
private def rootVecTypeD (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] :
    TypeDRootIdx ℓ → LieAlgebra.Orthogonal.typeD (Fin ℓ) F
  | Sum.inl ⟨⟨i, j⟩, _⟩ =>
      ⟨Matrix.single (Sum.inl i) (Sum.inl j) 1 - Matrix.single (Sum.inr j) (Sum.inr i) 1,
        by
          have h := (HumphreysCh1.typeDStdBasis ℓ F (two_ne_zero : (2 : F) ≠ 0) (Sum.inl (i, j))).2
          rw [HumphreysCh1.coe_typeDStdBasis_apply] at h; exact h⟩
  | Sum.inr (true, ⟨⟨i, j⟩, hij⟩) =>
      ⟨Matrix.single (Sum.inl i) (Sum.inr j) 1 - Matrix.single (Sum.inl j) (Sum.inr i) 1,
        by
          have h := (HumphreysCh1.typeDStdBasis ℓ F (two_ne_zero : (2 : F) ≠ 0) (Sum.inr (Sum.inl ⟨(i, j), hij⟩))).2
          rw [HumphreysCh1.coe_typeDStdBasis_apply] at h; exact h⟩
  | Sum.inr (false, ⟨⟨i, j⟩, hij⟩) =>
      ⟨Matrix.single (Sum.inr j) (Sum.inl i) 1 - Matrix.single (Sum.inr i) (Sum.inl j) 1,
        by
          have h := (HumphreysCh1.typeDStdBasis ℓ F (two_ne_zero : (2 : F) ≠ 0) (Sum.inr (Sum.inr ⟨(i, j), hij⟩))).2
          rw [HumphreysCh1.coe_typeDStdBasis_apply] at h
          have hneg := (LieAlgebra.Orthogonal.typeD (Fin ℓ) F).neg_mem h
          simpa [HumphreysCh1.typeDStdMat, sub_eq_add_neg, add_comm] using hneg⟩

/-- Helper: Root functionals of `D_ℓ` (`ε_i - ε_j`, `±(ε_i + ε_j)`). -/
def rootFunTypeD (ℓ : ℕ) (F : Type*) [Field F] :
    TypeDRootIdx ℓ → Module.Dual F (diagD ℓ F)
  | Sum.inl ⟨⟨i, j⟩, _⟩ => epsD ℓ F i - epsD ℓ F j
  | Sum.inr (true, ⟨⟨i, j⟩, _⟩) => epsD ℓ F i + epsD ℓ F j
  | Sum.inr (false, ⟨⟨i, j⟩, _⟩) => -(epsD ℓ F i + epsD ℓ F j)

omit [CharZero F] [IsAlgClosed F] in
/-- Helper: Evaluation of `rootFunTypeD` on the coordinate basis `h_k = (diagDEquiv ℓ F).symm (Pi.single k 1)`. -/
private theorem rootFunTypeD_eval (ℓ : ℕ) (p : TypeDRootIdx ℓ) (k : Fin ℓ) :
    rootFunTypeD ℓ F p ((diagDEquiv ℓ F).symm (Pi.single k 1)) =
      match p with
      | Sum.inl ⟨⟨i, j⟩, _⟩ => (if i = k then (1 : F) else 0) - (if j = k then 1 else 0)
      | Sum.inr (true, ⟨⟨i, j⟩, _⟩) => (if i = k then (1 : F) else 0) + (if j = k then 1 else 0)
      | Sum.inr (false, ⟨⟨i, j⟩, _⟩) => -((if i = k then (1 : F) else 0) + (if j = k then 1 else 0)) := by
  rcases p with ⟨⟨i, j⟩, _⟩ | ⟨b, ⟨⟨i, j⟩, _⟩⟩
  · simp [rootFunTypeD, pairedDiagMat, Pi.single_apply, eq_comm]
  · cases b <;> simp [rootFunTypeD, pairedDiagMat, Pi.single_apply, eq_comm]

omit [IsAlgClosed F] in
/-- Helper: Injectivity of `rootFunTypeD ℓ F` (shared by `D_ℓ`, `B_ℓ`, and `C_ℓ`). -/
private theorem rootFunTypeD_injective (ℓ : ℕ) :
    Function.Injective (rootFunTypeD ℓ F) := by
  have hsum : ∀ p : TypeDRootIdx ℓ,
      (∑ k : Fin ℓ, rootFunTypeD ℓ F p ((diagDEquiv ℓ F).symm (Pi.single k 1))) =
        match p with
        | Sum.inl _ => 0
        | Sum.inr (true, _) => 2
        | Sum.inr (false, _) => -2 := by
    intro p
    rcases p with ⟨⟨i, j⟩, _⟩ | ⟨b, ⟨⟨i, j⟩, _⟩⟩
    · simp_rw [rootFunTypeD_eval]; simp [Finset.sum_sub_distrib]
    · cases b
      · simp_rw [rootFunTypeD_eval]; simp [Finset.sum_neg_distrib, Finset.sum_add_distrib]; ring
      · simp_rw [rootFunTypeD_eval]; simp [Finset.sum_add_distrib]; ring
  intro p1 p2 heq
  have hs := congrArg (fun f : Module.Dual F (diagD ℓ F) =>
    ∑ k : Fin ℓ, f ((diagDEquiv ℓ F).symm (Pi.single k 1))) heq
  rw [hsum p1, hsum p2] at hs
  have hk : ∀ k : Fin ℓ,
      rootFunTypeD ℓ F p1 ((diagDEquiv ℓ F).symm (Pi.single k 1)) =
      rootFunTypeD ℓ F p2 ((diagDEquiv ℓ F).symm (Pi.single k 1)) := fun k =>
    congrArg (fun f : Module.Dual F (diagD ℓ F) => f _) heq
  rcases p1 with ⟨⟨i1, j1⟩, h1⟩ | ⟨b1, ⟨⟨i1, j1⟩, h1⟩⟩ <;>
  rcases p2 with ⟨⟨i2, j2⟩, h2⟩ | ⟨b2, ⟨⟨i2, j2⟩, h2⟩⟩
  · have hi := hk i1; have hj := hk j1
    rw [rootFunTypeD_eval, rootFunTypeD_eval] at hi hj
    simp only [↓reduceIte, h1.symm, h1, sub_zero, zero_sub] at hi hj
    have hi2 : i2 = i1 := by
      by_contra hne
      by_cases hj2 : j2 = i1
      · simp [hne, hj2] at hi; exact two_ne_zero (by linear_combination hi : (2 : F) = 0)
      · simp [hne, hj2] at hi
    have hj2 : j2 = j1 := by
      by_contra hne
      by_cases hi2' : i2 = j1
      · exact h1 (hi2.symm.trans hi2')
      · simp [hne, hi2'] at hj
    subst hi2; subst hj2; rfl
  · exfalso; cases b2 <;> norm_num at hs
  · exfalso; cases b1 <;> norm_num at hs
  · have hsame : b1 = b2 := by
      cases b1 <;> cases b2 <;> try rfl
      · exfalso; exact (by norm_num : (-2 : F) ≠ 2) hs
      · exfalso; exact (by norm_num : (2 : F) ≠ -2) hs
    subst hsame
    have hpair : ∀ k : Fin ℓ, (k = i1 ∨ k = j1) ↔ (k = i2 ∨ k = j2) := by
      intro k
      have hkk := hk k; rw [rootFunTypeD_eval, rootFunTypeD_eval] at hkk
      cases b1 <;>
        (by_cases h1a : i1 = k <;> by_cases h1b : j1 = k <;>
         by_cases h2a : i2 = k <;> by_cases h2b : j2 = k <;>
         simp [h1a, h1b, h2a, h2b, eq_comm] at hkk ⊢ <;>
         first | exact absurd (h1a.trans h1b.symm) (ne_of_lt h1)
               | exact absurd (h2a.trans h2b.symm) (ne_of_lt h2))
    rcases (hpair i1).mp (Or.inl rfl) with rfl | rfl
    · rcases (hpair j1).mp (Or.inr rfl) with h' | rfl
      · exact absurd h' (ne_of_gt h1)
      · rfl
    · rcases (hpair j1).mp (Or.inr rfl) with rfl | h'
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · exact absurd h' (ne_of_gt h1)

/-- **Exercise 8.2 (`D_ℓ`) & Exercise 8.3 (`D_ℓ`)** (Humphreys p. 40):
For `D_ℓ = o(2ℓ, F)` (`ℓ ≥ 2`), the roots relative to `H = diagD ℓ F` are precisely
`ε_i - ε_j` (`i ≠ j`) and `±(ε_i + ε_j)` (`i < j`), each root space is the 1-dimensional span of
the corresponding §1.2 basis vector, the coroots are `h_i - h_j` and `±(h_i + h_j)`, and the
Killing form on `H` is `κ(D₁, D₂) = 4(ℓ - 1) ∑_i d₁_i d₂_i`. -/
theorem exercise_8_2_and_8_3_typeD (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    have : LieAlgebra.HasTrivialRadical F (LieAlgebra.Orthogonal.typeD (Fin ℓ) F) :=
      (exercise_6_5_b_repaired (F := F)).2.2.2 ℓ hℓ
    have : LieAlgebra.IsKilling F (LieAlgebra.Orthogonal.typeD (Fin ℓ) F) :=
      (LieAlgebra.hasTrivialRadical_iff_isKilling F _).mp ((exercise_6_5_b_repaired (F := F)).2.2.2 ℓ hℓ)
    have : (diagD ℓ F).IsCartanSubalgebra :=
      isCartanSubalgebra_of_isMaximalToral (diagD ℓ F) (exercise_8_1 ℓ).2.2.2.1
    have : LieModule.IsTriangularizable F (diagD ℓ F) (LieAlgebra.Orthogonal.typeD (Fin ℓ) F) :=
      isTriangularizable_of_isToral (diagD ℓ F) (exercise_8_1 ℓ).2.2.2.1.1
    (diagD ℓ F).root.card = 2 * ℓ * (ℓ - 1) ∧
    (∀ α ∈ (diagD ℓ F).root, ∃! p : TypeDRootIdx ℓ, (α : Module.Dual F (diagD ℓ F)) = rootFunTypeD ℓ F p) ∧
    (∀ p : TypeDRootIdx ℓ,
      (LieAlgebra.rootSpace (diagD ℓ F) (rootFunTypeD ℓ F p : diagD ℓ F → F)).toSubmodule =
        F ∙ rootVecTypeD ℓ F p) ∧
    (∀ (i j : Fin ℓ) (hij : i ≠ j),
      ⁅rootVecTypeD ℓ F (Sum.inl ⟨(i, j), hij⟩), rootVecTypeD ℓ F (Sum.inl ⟨(j, i), hij.symm⟩)⁆ =
        ((diagDEquiv ℓ F).symm (Pi.single i 1 - Pi.single j 1) : LieAlgebra.Orthogonal.typeD (Fin ℓ) F)) ∧
    (∀ (i j : Fin ℓ) (hij : i < j),
      ⁅rootVecTypeD ℓ F (Sum.inr (true, ⟨(i, j), hij⟩)), rootVecTypeD ℓ F (Sum.inr (false, ⟨(i, j), hij⟩))⁆ =
        ((diagDEquiv ℓ F).symm (Pi.single i 1 + Pi.single j 1) : LieAlgebra.Orthogonal.typeD (Fin ℓ) F)) ∧
    (∀ D₁ D₂ : diagD ℓ F,
      killingForm F (LieAlgebra.Orthogonal.typeD (Fin ℓ) F) D₁ D₂ =
        4 * ((ℓ : F) - 1) * ∑ i : Fin ℓ, diagDEquiv ℓ F D₁ i * diagDEquiv ℓ F D₂ i) := by
  have : LieAlgebra.HasTrivialRadical F (LieAlgebra.Orthogonal.typeD (Fin ℓ) F) :=
    (exercise_6_5_b_repaired (F := F)).2.2.2 ℓ hℓ
  have : LieAlgebra.IsKilling F (LieAlgebra.Orthogonal.typeD (Fin ℓ) F) :=
    (LieAlgebra.hasTrivialRadical_iff_isKilling F _).mp ((exercise_6_5_b_repaired (F := F)).2.2.2 ℓ hℓ)
  have : (diagD ℓ F).IsCartanSubalgebra :=
    isCartanSubalgebra_of_isMaximalToral (diagD ℓ F) (exercise_8_1 ℓ).2.2.2.1
  have : LieModule.IsTriangularizable F (diagD ℓ F) (LieAlgebra.Orthogonal.typeD (Fin ℓ) F) :=
    isTriangularizable_of_isToral (diagD ℓ F) (exercise_8_1 ℓ).2.2.2.1.1
  have hcard_idx : Fintype.card (TypeDRootIdx ℓ) = 2 * ℓ * (ℓ - 1) := card_typeDRootIdx ℓ
  have hdim_D : Module.finrank F (LieAlgebra.Orthogonal.typeD (Fin ℓ) F) = ℓ * (2 * ℓ - 1) := by
    rw [HumphreysCh1.finrank_typeD (F := F) ℓ two_ne_zero]
    cases ℓ with
    | zero => simp
    | succ m =>
      have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h1]
      have h2 : 2 * (m + 1) ^ 2 = (m + 1) * (2 * m + 1) + (m + 1) := by ring
      omega
  have hcard_eq : Module.finrank F (diagD ℓ F) + Fintype.card (TypeDRootIdx ℓ) =
      Module.finrank F (LieAlgebra.Orthogonal.typeD (Fin ℓ) F) := by
    rw [(exercise_8_1 ℓ).2.2.2.2, hcard_idx, hdim_D]
    cases ℓ with
    | zero => omega
    | succ m =>
      have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [this, Nat.add_sub_cancel]; ring
  have hf_inj : Function.Injective (rootFunTypeD ℓ F) := rootFunTypeD_injective ℓ
  have hf_ne : ∀ p : TypeDRootIdx ℓ, rootFunTypeD ℓ F p ≠ 0 := fun p h0 => by
    rcases p with ⟨⟨i, j⟩, hij⟩ | ⟨b, ⟨⟨i, j⟩, hij⟩⟩
    · have h := congrArg (fun f : Module.Dual F (diagD ℓ F) => f ((diagDEquiv ℓ F).symm (Pi.single i 1))) h0
      rw [rootFunTypeD_eval] at h; simp [hij.symm] at h
    · have h := congrArg (fun f : Module.Dual F (diagD ℓ F) => f ((diagDEquiv ℓ F).symm (Pi.single i 1))) h0
      rw [rootFunTypeD_eval] at h; cases b <;> simp [ne_of_gt hij] at h
  have hv_ne : ∀ p : TypeDRootIdx ℓ, rootVecTypeD ℓ F p ≠ 0 := fun p h0 => by
    rcases p with ⟨⟨i, j⟩, hij⟩ | ⟨b, ⟨⟨i, j⟩, hij⟩⟩
    · have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inl i)) (Sum.inl j)
      simp [rootVecTypeD] at h
    · cases b
      · have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inr j)) (Sum.inl i)
        simp [rootVecTypeD, ne_of_lt hij] at h
      · have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inl i)) (Sum.inr j)
        simp [rootVecTypeD, ne_of_lt hij] at h
  have hv_eig : ∀ (p : TypeDRootIdx ℓ) (D : diagD ℓ F),
      ⁅(D : LieAlgebra.Orthogonal.typeD (Fin ℓ) F), rootVecTypeD ℓ F p⁆ =
        rootFunTypeD ℓ F p D • rootVecTypeD ℓ F p := by
    intro p D
    have hDeq : D.1.1 = pairedDiagMat (diagDEquiv ℓ F D) := by
      have := (diagDEquiv ℓ F).left_inv D
      exact (congrArg (fun X : diagD ℓ F => X.1.1) this).symm
    have hDr : ∀ k : Fin ℓ, D.1.1 (Sum.inr k) (Sum.inr k) = -D.1.1 (Sum.inl k) (Sum.inl k) := fun k => by
      have := congrFun (congrFun hDeq (Sum.inr k)) (Sum.inr k)
      simpa [pairedDiagMat] using this
    apply Subtype.ext
    change D.1.1 * (rootVecTypeD ℓ F p).1 - (rootVecTypeD ℓ F p).1 * D.1.1 =
      rootFunTypeD ℓ F p D • (rootVecTypeD ℓ F p).1
    rcases p with ⟨⟨i, j⟩, hij⟩ | ⟨s, ⟨⟨i, j⟩, hij⟩⟩
    · exact diag_lie_single_sub D.2 _ _ _ _
        (by simp [rootFunTypeD])
        (by simp [rootFunTypeD, hDr]; ring)
    · cases s with
      | false =>
        exact diag_lie_single_sub D.2 _ _ _ _
          (by simp [rootFunTypeD, hDr]; ring)
          (by simp [rootFunTypeD, hDr]; ring)
      | true =>
        exact diag_lie_single_sub D.2 _ _ _ _
          (by simp [rootFunTypeD, hDr])
          (by simp [rootFunTypeD, hDr]; ring)
  obtain ⟨hRcard, hRbij, hRspan, hRkill⟩ :=
    roots_and_killing_of_exhaustion (diagD ℓ F) (exercise_8_1 ℓ).2.2.2.1
      (rootFunTypeD ℓ F) (rootVecTypeD ℓ F) hf_inj hf_ne hv_ne hv_eig hcard_eq
  refine ⟨hRcard.trans hcard_idx, hRbij, hRspan, fun i j hij => ?_, fun i j hij => ?_, fun D₁ D₂ => ?_⟩
  · -- `[x_{ij}, x_{ji}] = h_i - h_j`
    apply Subtype.ext
    change ⁅Matrix.single (Sum.inl i) (Sum.inl j) (1 : F) - Matrix.single (Sum.inr j) (Sum.inr i) 1,
      Matrix.single (Sum.inl j) (Sum.inl i) 1 - Matrix.single (Sum.inr i) (Sum.inr j) 1⁆ =
      pairedDiagMat (Pi.single i 1 - Pi.single j 1)
    rw [sub_lie, lie_sub, lie_sub, HumphreysCh1.matrix_unit_bracket, HumphreysCh1.matrix_unit_bracket,
      HumphreysCh1.matrix_unit_bracket, HumphreysCh1.matrix_unit_bracket]
    ext (r | r) (c | c) <;>
      simp [pairedDiagMat, Matrix.single_apply, Pi.single_apply] <;>
      (by_cases hrc : r = c
       · subst hrc
         by_cases h1 : i = r <;> by_cases h2 : j = r <;>
           simp [h1, h2, eq_comm]
       · have hnr : ∀ x : Fin ℓ, ¬ (x = r ∧ x = c) := fun x ⟨a, b⟩ => hrc (a.symm.trans b)
         simp [hrc, hnr])
  · -- `[y^+_{ij}, y^-_{ij}] = h_i + h_j`
    apply Subtype.ext
    change ⁅Matrix.single (Sum.inl i) (Sum.inr j) (1 : F) - Matrix.single (Sum.inl j) (Sum.inr i) 1,
      Matrix.single (Sum.inr j) (Sum.inl i) 1 - Matrix.single (Sum.inr i) (Sum.inl j) 1⁆ =
      pairedDiagMat (Pi.single i 1 + Pi.single j 1)
    have hne : i ≠ j := ne_of_lt hij
    rw [sub_lie, lie_sub, lie_sub, HumphreysCh1.matrix_unit_bracket, HumphreysCh1.matrix_unit_bracket,
      HumphreysCh1.matrix_unit_bracket, HumphreysCh1.matrix_unit_bracket]
    ext (r | r) (c | c) <;>
      simp [pairedDiagMat, Matrix.single_apply, Pi.single_apply, hne, hne.symm] <;>
      (by_cases hrc : r = c
       · subst hrc
         by_cases h1 : i = r <;> by_cases h2 : j = r <;>
           simp [h1, h2, eq_comm, sub_eq_add_neg]
       · have hnr : ∀ x : Fin ℓ, ¬ (x = r ∧ x = c) := fun x ⟨a, b⟩ => hrc (a.symm.trans b)
         simp [hrc, hnr])
  · -- Killing form on `diagD ℓ F`: `4(ℓ - 1) ∑ d₁_i d₂_i`!
    rw [hRkill D₁ D₂, Fintype.sum_sum_type]
    have hsum := sum_diff_add_sum_add_roots (diagDEquiv ℓ F D₁) (diagDEquiv ℓ F D₂)
    rw [← hsum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => by simp [rootFunTypeD])
      (Finset.sum_congr rfl fun s _ => ?_)
    rcases s with ⟨b', ⟨⟨i, j⟩, _⟩⟩
    cases b' <;> simp [rootFunTypeD]

/-- Root vectors of `B_ℓ = humphreysTypeB ℓ F`. -/
private def rootVecTypeB (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] :
    TypeBRootIdx ℓ → humphreysTypeB ℓ F
  | Sum.inl (true, i) =>
      ⟨Matrix.single (Sum.inr (Sum.inl i)) (Sum.inl ()) 1 -
        Matrix.single (Sum.inl ()) (Sum.inr (Sum.inr i)) 1, by
        rw [humphreysTypeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
          Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
        ext (a | (r | r)) (b | (c | c)) <;>
          simp [humphreysSB, LieAlgebra.Orthogonal.JD, Matrix.mul_apply, Matrix.single_apply,
            Matrix.one_apply, Fintype.sum_sum_type, eq_comm]⟩
  | Sum.inl (false, i) =>
      ⟨Matrix.single (Sum.inl ()) (Sum.inr (Sum.inl i)) 1 -
        Matrix.single (Sum.inr (Sum.inr i)) (Sum.inl ()) 1, by
        rw [humphreysTypeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
          Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
        ext (a | (r | r)) (b | (c | c)) <;>
          simp [humphreysSB, LieAlgebra.Orthogonal.JD, Matrix.mul_apply, Matrix.single_apply,
            Matrix.one_apply, Fintype.sum_sum_type, eq_comm]⟩
  | Sum.inr p =>
      ⟨Matrix.fromBlocks 0 0 0 (rootVecTypeD ℓ F p).1,
        (HumphreysCh1.mem_humphreysTypeB_fromBlocks_iff _ _ _ _).mpr
          ⟨by simp, by simp, (rootVecTypeD ℓ F p).2⟩⟩

/-- Root functionals of `B_ℓ = humphreysTypeB ℓ F`. -/
def rootFunTypeB (ℓ : ℕ) (F : Type*) [Field F] :
    TypeBRootIdx ℓ → Module.Dual F (diagB ℓ F)
  | Sum.inl (true, i) => epsB ℓ F i
  | Sum.inl (false, i) => -epsB ℓ F i
  | Sum.inr (Sum.inl ⟨⟨i, j⟩, _⟩) => epsB ℓ F i - epsB ℓ F j
  | Sum.inr (Sum.inr (true, ⟨⟨i, j⟩, _⟩)) => epsB ℓ F i + epsB ℓ F j
  | Sum.inr (Sum.inr (false, ⟨⟨i, j⟩, _⟩)) => -(epsB ℓ F i + epsB ℓ F j)

/-- **Exercise 8.2 (`B_ℓ`) & Exercise 8.3 (`B_ℓ`)** (Humphreys p. 40):
For `B_ℓ = o(2ℓ + 1, F)` (`ℓ ≥ 1`), the roots relative to `H = diagB ℓ F` are precisely
`±ε_i` (`1 ≤ i ≤ ℓ`), `ε_i - ε_j` (`i ≠ j`), and `±(ε_i + ε_j)` (`i < j`), each root space is
1-dimensional spanned by `rootVecTypeB`, the coroots are `±2 h_i`, `h_i - h_j`, and `±(h_i + h_j)`,
and the Killing form on `H` is `κ(D₁, D₂) = 2(2ℓ - 1) ∑_i d₁_i d₂_i`. -/
theorem exercise_8_2_and_8_3_typeB (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    have : LieAlgebra.HasTrivialRadical F (humphreysTypeB ℓ F) :=
      (exercise_6_5_b_repaired (F := F)).2.1 ℓ hℓ
    have : LieAlgebra.IsKilling F (humphreysTypeB ℓ F) :=
      (LieAlgebra.hasTrivialRadical_iff_isKilling F _).mp ((exercise_6_5_b_repaired (F := F)).2.1 ℓ hℓ)
    have : (diagB ℓ F).IsCartanSubalgebra :=
      isCartanSubalgebra_of_isMaximalToral (diagB ℓ F) (exercise_8_1 ℓ).2.1.1
    have : LieModule.IsTriangularizable F (diagB ℓ F) (humphreysTypeB ℓ F) :=
      isTriangularizable_of_isToral (diagB ℓ F) (exercise_8_1 ℓ).2.1.1.1
    (diagB ℓ F).root.card = 2 * ℓ * ℓ ∧
    (∀ α ∈ (diagB ℓ F).root, ∃! p : TypeBRootIdx ℓ, (α : Module.Dual F (diagB ℓ F)) = rootFunTypeB ℓ F p) ∧
    (∀ p : TypeBRootIdx ℓ,
      (LieAlgebra.rootSpace (diagB ℓ F) (rootFunTypeB ℓ F p : diagB ℓ F → F)).toSubmodule =
        F ∙ rootVecTypeB ℓ F p) ∧
    (∀ i : Fin ℓ,
      ⁅(2 : F) • rootVecTypeB ℓ F (Sum.inl (true, i)), rootVecTypeB ℓ F (Sum.inl (false, i))⁆ =
        ((diagBEquiv ℓ F two_ne_zero).symm ((2 : F) • Pi.single i 1) : humphreysTypeB ℓ F)) ∧
    (∀ D₁ D₂ : diagB ℓ F,
      killingForm F (humphreysTypeB ℓ F) D₁ D₂ =
        2 * (2 * (ℓ : F) - 1) * ∑ i : Fin ℓ, diagBEquiv ℓ F two_ne_zero D₁ i *
          diagBEquiv ℓ F two_ne_zero D₂ i) := by
  have : LieAlgebra.HasTrivialRadical F (humphreysTypeB ℓ F) :=
    (exercise_6_5_b_repaired (F := F)).2.1 ℓ hℓ
  have : LieAlgebra.IsKilling F (humphreysTypeB ℓ F) :=
    (LieAlgebra.hasTrivialRadical_iff_isKilling F _).mp ((exercise_6_5_b_repaired (F := F)).2.1 ℓ hℓ)
  have : (diagB ℓ F).IsCartanSubalgebra :=
    isCartanSubalgebra_of_isMaximalToral (diagB ℓ F) (exercise_8_1 ℓ).2.1.1
  have : LieModule.IsTriangularizable F (diagB ℓ F) (humphreysTypeB ℓ F) :=
    isTriangularizable_of_isToral (diagB ℓ F) (exercise_8_1 ℓ).2.1.1.1
  have hcard_D : Fintype.card (TypeDRootIdx ℓ) = 2 * ℓ * (ℓ - 1) := card_typeDRootIdx ℓ
  have hcard_idx : Fintype.card (TypeBRootIdx ℓ) = 2 * ℓ * ℓ := by
    change Fintype.card ((Bool × Fin ℓ) ⊕ TypeDRootIdx ℓ) = 2 * ℓ * ℓ
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hcard_D]
    cases ℓ with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
  have hdim_B : Module.finrank F (humphreysTypeB ℓ F) = ℓ * (2 * ℓ + 1) := by
    rw [HumphreysCh1.finrank_humphreysTypeB (F := F) ℓ two_ne_zero]; ring
  have hcard_eq : Module.finrank F (diagB ℓ F) + Fintype.card (TypeBRootIdx ℓ) =
      Module.finrank F (humphreysTypeB ℓ F) := by
    rw [(exercise_8_1 ℓ).2.1.2, hcard_idx, hdim_B]; ring
  have heval : ∀ (p : TypeBRootIdx ℓ) (k : Fin ℓ),
      rootFunTypeB ℓ F p ((diagBEquiv ℓ F two_ne_zero).symm (Pi.single k 1)) =
        match p with
        | Sum.inl (true, i) => if i = k then (1 : F) else 0
        | Sum.inl (false, i) => -(if i = k then (1 : F) else 0)
        | Sum.inr (Sum.inl ⟨⟨i, j⟩, _⟩) => (if i = k then (1 : F) else 0) - (if j = k then 1 else 0)
        | Sum.inr (Sum.inr (true, ⟨⟨i, j⟩, _⟩)) => (if i = k then (1 : F) else 0) + (if j = k then 1 else 0)
        | Sum.inr (Sum.inr (false, ⟨⟨i, j⟩, _⟩)) => -((if i = k then (1 : F) else 0) + (if j = k then 1 else 0)) := by
    intro p k
    rcases p with ⟨b, i⟩ | (⟨⟨i, j⟩, _⟩ | ⟨b, ⟨⟨i, j⟩, _⟩⟩)
    · cases b <;> simp [rootFunTypeB, typeBDiagMat, pairedDiagMat, Pi.single_apply, eq_comm]
    · simp [rootFunTypeB, typeBDiagMat, pairedDiagMat, Pi.single_apply, eq_comm]
    · cases b <;> simp [rootFunTypeB, typeBDiagMat, pairedDiagMat, Pi.single_apply, eq_comm]
  have hsqsum : ∀ p : TypeBRootIdx ℓ,
      (∑ k : Fin ℓ, (rootFunTypeB ℓ F p ((diagBEquiv ℓ F two_ne_zero).symm (Pi.single k 1))) ^ 2) =
        match p with
        | Sum.inl _ => 1
        | Sum.inr _ => 2 := by
    intro p
    rcases p with ⟨b, i⟩ | (⟨⟨i, j⟩, hij⟩ | ⟨b, ⟨⟨i, j⟩, hij⟩⟩)
    · rw [Finset.sum_eq_single i]
      · rw [heval]; cases b <;> simp
      · intro k _ hki; rw [heval]; cases b <;> simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          (rootFunTypeB ℓ F (Sum.inr (Sum.inl ⟨(i, j), hij⟩))
            ((diagBEquiv ℓ F two_ne_zero).symm (Pi.single k 1))) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
          have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [heval]; simp [Ne.symm hk1, Ne.symm hk2]
      rw [hrest, add_zero, heval, heval]; simp [hij, hij.symm]; ring
    · have hne : i ≠ j := ne_of_lt hij
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          (rootFunTypeB ℓ F (Sum.inr (Sum.inr (b, ⟨(i, j), hij⟩)))
            ((diagBEquiv ℓ F two_ne_zero).symm (Pi.single k 1))) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
          have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [heval]; cases b <;> simp [Ne.symm hk1, Ne.symm hk2]
      rw [hrest, add_zero, heval, heval]; cases b <;> simp [hne, hne.symm] <;> ring
  have hf_inj : Function.Injective (rootFunTypeB ℓ F) := by
    intro p1 p2 heq
    have hsq := congrArg (fun f : Module.Dual F (diagB ℓ F) =>
      ∑ k : Fin ℓ, (f ((diagBEquiv ℓ F two_ne_zero).symm (Pi.single k 1))) ^ 2) heq
    rw [hsqsum p1, hsqsum p2] at hsq
    have hk : ∀ k : Fin ℓ,
        rootFunTypeB ℓ F p1 ((diagBEquiv ℓ F two_ne_zero).symm (Pi.single k 1)) =
        rootFunTypeB ℓ F p2 ((diagBEquiv ℓ F two_ne_zero).symm (Pi.single k 1)) := fun k =>
      congrArg (fun f : Module.Dual F (diagB ℓ F) => f _) heq
    rcases p1 with ⟨b1, i1⟩ | q1 <;> rcases p2 with ⟨b2, i2⟩ | q2
    · have hi := hk i1; rw [heval, heval] at hi
      by_cases hij : i2 = i1
      · subst hij; cases b1 <;> cases b2 <;> simp at hi ⊢
        · exact absurd (by linear_combination -hi : (2 : F) = 0) two_ne_zero
        · exact absurd (by linear_combination hi : (2 : F) = 0) two_ne_zero
      · cases b1 <;> cases b2 <;> simp [hij] at hi
    · exfalso; exact one_ne_zero (by linear_combination -hsq : (1 : F) = 0)
    · exfalso; exact one_ne_zero (by linear_combination hsq : (1 : F) = 0)
    · congr 1
      have hcoord : ∀ k : Fin ℓ,
          rootFunTypeD ℓ F q1 ((diagDEquiv ℓ F).symm (Pi.single k 1)) =
          rootFunTypeD ℓ F q2 ((diagDEquiv ℓ F).symm (Pi.single k 1)) := fun k => by
        have h1 := hk k
        have hB1 : rootFunTypeB ℓ F (Sum.inr q1) ((diagBEquiv ℓ F two_ne_zero).symm (Pi.single k 1)) =
            rootFunTypeD ℓ F q1 ((diagDEquiv ℓ F).symm (Pi.single k 1)) := by
          rcases q1 with ⟨⟨i, j⟩, _⟩ | ⟨b, ⟨⟨i, j⟩, _⟩⟩
          · simp [rootFunTypeB, rootFunTypeD, typeBDiagMat, pairedDiagMat]
          · cases b <;> simp [rootFunTypeB, rootFunTypeD, typeBDiagMat, pairedDiagMat]
        have hB2 : rootFunTypeB ℓ F (Sum.inr q2) ((diagBEquiv ℓ F two_ne_zero).symm (Pi.single k 1)) =
            rootFunTypeD ℓ F q2 ((diagDEquiv ℓ F).symm (Pi.single k 1)) := by
          rcases q2 with ⟨⟨i, j⟩, _⟩ | ⟨b, ⟨⟨i, j⟩, _⟩⟩
          · simp [rootFunTypeB, rootFunTypeD, typeBDiagMat, pairedDiagMat]
          · cases b <;> simp [rootFunTypeB, rootFunTypeD, typeBDiagMat, pairedDiagMat]
        rw [← hB1, ← hB2]; exact h1
      have hDeq : rootFunTypeD ℓ F q1 = rootFunTypeD ℓ F q2 := by
        apply LinearMap.ext; intro D
        have hD : D = ∑ k : Fin ℓ, diagDEquiv ℓ F D k • (diagDEquiv ℓ F).symm (Pi.single k 1) := by
          apply (diagDEquiv ℓ F).injective
          rw [map_sum]
          ext k
          simp only [Finset.sum_apply, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply,
            Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        rw [hD, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, hcoord k]
      exact rootFunTypeD_injective ℓ hDeq
  have hf_ne : ∀ p : TypeBRootIdx ℓ, rootFunTypeB ℓ F p ≠ 0 := fun p h0 => by
    have hsq := congrArg (fun f : Module.Dual F (diagB ℓ F) =>
      ∑ k : Fin ℓ, (f ((diagBEquiv ℓ F two_ne_zero).symm (Pi.single k 1))) ^ 2) h0
    rw [hsqsum p] at hsq
    simp only [LinearMap.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hsq
    cases p <;> simp at hsq
  have hv_ne : ∀ p : TypeBRootIdx ℓ, rootVecTypeB ℓ F p ≠ 0 := fun p h0 => by
    rcases p with ⟨b, i⟩ | q
    · cases b
      · have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inl ())) (Sum.inr (Sum.inl i))
        simp [rootVecTypeB] at h
      · have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inr (Sum.inl i))) (Sum.inl ())
        simp [rootVecTypeB] at h
    · rcases q with ⟨⟨i, j⟩, hij⟩ | ⟨b, ⟨⟨i, j⟩, hij⟩⟩
      · have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inl j))
        simp [rootVecTypeB, rootVecTypeD] at h
      · cases b
        · have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inr (Sum.inr j))) (Sum.inr (Sum.inl i))
          simp [rootVecTypeB, rootVecTypeD, ne_of_lt hij] at h
        · have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inr j))
          simp [rootVecTypeB, rootVecTypeD, ne_of_lt hij] at h
  have hv_eig : ∀ (p : TypeBRootIdx ℓ) (D : diagB ℓ F),
      ⁅(D : humphreysTypeB ℓ F), rootVecTypeB ℓ F p⁆ = rootFunTypeB ℓ F p D • rootVecTypeB ℓ F p := by
    intro p D
    have hDeq : D.1.1 = typeBDiagMat (diagBEquiv ℓ F two_ne_zero D) := by
      have := (diagBEquiv ℓ F two_ne_zero).left_inv D
      exact (congrArg (fun X : diagB ℓ F => X.1.1) this).symm
    have hD0 : D.1.1 (Sum.inl ()) (Sum.inl ()) = 0 := by
      have := congrFun (congrFun hDeq (Sum.inl ())) (Sum.inl ())
      simpa [typeBDiagMat] using this
    have hDr : ∀ k : Fin ℓ, D.1.1 (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr k)) =
        -D.1.1 (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl k)) := fun k => by
      have := congrFun (congrFun hDeq (Sum.inr (Sum.inr k))) (Sum.inr (Sum.inr k))
      simpa [typeBDiagMat, pairedDiagMat] using this
    apply Subtype.ext
    change D.1.1 * (rootVecTypeB ℓ F p).1 - (rootVecTypeB ℓ F p).1 * D.1.1 =
      rootFunTypeB ℓ F p D • (rootVecTypeB ℓ F p).1
    rcases p with ⟨s, i⟩ | pD
    · cases s with
      | false =>
        exact diag_lie_single_sub D.2 _ _ _ _
          (by simp [rootFunTypeB, hD0])
          (by simp [rootFunTypeB, hD0, hDr])
      | true =>
        exact diag_lie_single_sub D.2 _ _ _ _
          (by simp [rootFunTypeB, hD0])
          (by simp [rootFunTypeB, hD0, hDr])
    · rw [hDeq]
      set d := diagBEquiv ℓ F two_ne_zero D
      have hval : rootFunTypeB ℓ F (Sum.inr pD) D =
          match pD with
          | Sum.inl ⟨⟨i, j⟩, _⟩ => d i - d j
          | Sum.inr (true, ⟨⟨i, j⟩, _⟩) => d i + d j
          | Sum.inr (false, ⟨⟨i, j⟩, _⟩) => -(d i + d j) := by
        rcases pD with ⟨⟨i, j⟩, _⟩ | ⟨s, ⟨⟨i, j⟩, _⟩⟩
        · simp [rootFunTypeB, d]
        · cases s <;> simp [rootFunTypeB, d]
      have hfb_sub : ∀ (A B : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) F),
          Matrix.fromBlocks (0 : Matrix Unit Unit F) 0 0 A - Matrix.fromBlocks 0 0 0 B =
            Matrix.fromBlocks 0 0 0 (A - B) := fun A B => by
        ext (r | r) (c | c) <;> simp
      simp only [rootVecTypeB, typeBDiagMat, Matrix.fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, hfb_sub, Matrix.fromBlocks_smul, smul_zero, hval]
      congr 1
      rcases pD with ⟨⟨i, j⟩, _⟩ | ⟨s, ⟨⟨i, j⟩, _⟩⟩
      · exact diag_lie_single_sub (pairedDiagMat_isDiag d) _ _ _ _
          (by simp [pairedDiagMat]) (by simp [pairedDiagMat]; ring)
      · cases s with
        | false =>
          exact diag_lie_single_sub (pairedDiagMat_isDiag d) _ _ _ _
            (by simp [pairedDiagMat]; ring) (by simp [pairedDiagMat]; ring)
        | true =>
          exact diag_lie_single_sub (pairedDiagMat_isDiag d) _ _ _ _
            (by simp [pairedDiagMat]) (by simp [pairedDiagMat]; ring)
  obtain ⟨hRcard, hRbij, hRspan, hRkill⟩ :=
    roots_and_killing_of_exhaustion (diagB ℓ F) (exercise_8_1 ℓ).2.1.1
      (rootFunTypeB ℓ F) (rootVecTypeB ℓ F) hf_inj hf_ne hv_ne hv_eig hcard_eq
  refine ⟨hRcard.trans hcard_idx, hRbij, hRspan, fun i => ?_, fun D₁ D₂ => ?_⟩
  · -- `[2 x_{+ε_i}, x_{-ε_i}] = 2 h_i`
    apply Subtype.ext
    rw [smul_lie]
    have hbr : (⁅rootVecTypeB ℓ F (Sum.inl (true, i)), rootVecTypeB ℓ F (Sum.inl (false, i))⁆ :
        humphreysTypeB ℓ F).1 = typeBDiagMat (Pi.single i 1) := by
      change ⁅Matrix.single (Sum.inr (Sum.inl i)) (Sum.inl ()) (1 : F) -
          Matrix.single (Sum.inl ()) (Sum.inr (Sum.inr i)) 1,
        Matrix.single (Sum.inl ()) (Sum.inr (Sum.inl i)) 1 -
          Matrix.single (Sum.inr (Sum.inr i)) (Sum.inl ()) 1⁆ = _
      rw [sub_lie, lie_sub, lie_sub, HumphreysCh1.matrix_unit_bracket, HumphreysCh1.matrix_unit_bracket,
        HumphreysCh1.matrix_unit_bracket, HumphreysCh1.matrix_unit_bracket]
      ext (a | (r | r)) (b | (c | c)) <;>
        simp [typeBDiagMat, pairedDiagMat, Matrix.single_apply, Pi.single_apply] <;>
        (by_cases hrc : r = c
         · subst hrc; by_cases h1 : i = r <;> simp [h1, eq_comm]
         · have hnr : ¬ (i = r ∧ i = c) := fun ⟨a, b⟩ => hrc (a.symm.trans b)
           simp [hrc, hnr])
    change (2 : F) • (⁅rootVecTypeB ℓ F (Sum.inl (true, i)), rootVecTypeB ℓ F (Sum.inl (false, i))⁆ :
        humphreysTypeB ℓ F).1 = typeBDiagMat ((2 : F) • Pi.single i 1)
    rw [hbr]
    ext (a | (r | r)) (b | (c | c)) <;>
      simp [typeBDiagMat, pairedDiagMat, Matrix.diagonal_apply]
    by_cases h : r = c <;> simp [h]
  · -- Killing form on `diagB ℓ F`: `2(2ℓ - 1) ∑ d₁_i d₂_i`!
    rw [hRkill D₁ D₂, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hshort : (∑ s : Bool × Fin ℓ,
        rootFunTypeB ℓ F (Sum.inl s) D₁ * rootFunTypeB ℓ F (Sum.inl s) D₂) =
        2 * ∑ i : Fin ℓ, diagBEquiv ℓ F two_ne_zero D₁ i * diagBEquiv ℓ F two_ne_zero D₂ i := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, two_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [rootFunTypeB]
    have hlong := sum_diff_add_sum_add_roots (diagBEquiv ℓ F two_ne_zero D₁)
      (diagBEquiv ℓ F two_ne_zero D₂)
    have hlong' : (∑ p : { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 },
          rootFunTypeB ℓ F (Sum.inr (Sum.inl p)) D₁ * rootFunTypeB ℓ F (Sum.inr (Sum.inl p)) D₂) +
        (∑ s : Bool × { p : Fin ℓ × Fin ℓ // p.1 < p.2 },
          rootFunTypeB ℓ F (Sum.inr (Sum.inr s)) D₁ * rootFunTypeB ℓ F (Sum.inr (Sum.inr s)) D₂) =
        4 * ((ℓ : F) - 1) * ∑ i : Fin ℓ, diagBEquiv ℓ F two_ne_zero D₁ i *
          diagBEquiv ℓ F two_ne_zero D₂ i := by
      rw [← hlong]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => by simp [rootFunTypeB])
        (Finset.sum_congr rfl fun s _ => ?_)
      rcases s with ⟨b', ⟨⟨i, j⟩, _⟩⟩
      cases b' <;> simp [rootFunTypeB]
    rw [hshort, hlong']; ring

/-- Root vectors of `C_ℓ = sp(2ℓ, F)`. -/
private def rootVecTypeC (ℓ : ℕ) (F : Type*) [Field F] :
    TypeCRootIdx ℓ → LieAlgebra.Symplectic.sp (Fin ℓ) F
  | Sum.inl (true, i) =>
      ⟨Matrix.single (Sum.inl i) (Sum.inr i) 1, by
        have h := (HumphreysCh1.spStdBasis ℓ F (Sum.inr (Sum.inl ⟨(i, i), le_rfl⟩))).2
        rw [HumphreysCh1.coe_spStdBasis_apply] at h; simpa [HumphreysCh1.spStdMat] using h⟩
  | Sum.inl (false, i) =>
      ⟨Matrix.single (Sum.inr i) (Sum.inl i) 1, by
        have h := (HumphreysCh1.spStdBasis ℓ F (Sum.inr (Sum.inr ⟨(i, i), le_rfl⟩))).2
        rw [HumphreysCh1.coe_spStdBasis_apply] at h; simpa [HumphreysCh1.spStdMat] using h⟩
  | Sum.inr (Sum.inl ⟨⟨i, j⟩, _⟩) =>
      ⟨Matrix.single (Sum.inl i) (Sum.inl j) 1 - Matrix.single (Sum.inr j) (Sum.inr i) 1, by
        have h := (HumphreysCh1.spStdBasis ℓ F (Sum.inl (i, j))).2
        rw [HumphreysCh1.coe_spStdBasis_apply] at h; exact h⟩
  | Sum.inr (Sum.inr (true, ⟨⟨i, j⟩, hij⟩)) =>
      ⟨Matrix.single (Sum.inl i) (Sum.inr j) 1 + Matrix.single (Sum.inl j) (Sum.inr i) 1, by
        have h := (HumphreysCh1.spStdBasis ℓ F (Sum.inr (Sum.inl ⟨(i, j), le_of_lt hij⟩))).2
        rw [HumphreysCh1.coe_spStdBasis_apply] at h
        simpa [HumphreysCh1.spStdMat, ne_of_lt hij] using h⟩
  | Sum.inr (Sum.inr (false, ⟨⟨i, j⟩, hij⟩)) =>
      ⟨Matrix.single (Sum.inr i) (Sum.inl j) 1 + Matrix.single (Sum.inr j) (Sum.inl i) 1, by
        have h := (HumphreysCh1.spStdBasis ℓ F (Sum.inr (Sum.inr ⟨(i, j), le_of_lt hij⟩))).2
        rw [HumphreysCh1.coe_spStdBasis_apply] at h
        simpa [HumphreysCh1.spStdMat, ne_of_lt hij] using h⟩

/-- Root functionals of `C_ℓ = sp(2ℓ, F)`. -/
def rootFunTypeC (ℓ : ℕ) (F : Type*) [Field F] :
    TypeCRootIdx ℓ → Module.Dual F (diagC ℓ F)
  | Sum.inl (true, i) => (2 : F) • epsC ℓ F i
  | Sum.inl (false, i) => -((2 : F) • epsC ℓ F i)
  | Sum.inr (Sum.inl ⟨⟨i, j⟩, _⟩) => epsC ℓ F i - epsC ℓ F j
  | Sum.inr (Sum.inr (true, ⟨⟨i, j⟩, _⟩)) => epsC ℓ F i + epsC ℓ F j
  | Sum.inr (Sum.inr (false, ⟨⟨i, j⟩, _⟩)) => -(epsC ℓ F i + epsC ℓ F j)

/-- **Exercise 8.2 (`C_ℓ`) & Exercise 8.3 (`C_ℓ`)** (Humphreys p. 40):
For `C_ℓ = sp(2ℓ, F)` (`ℓ ≥ 1`), the roots relative to `H = diagC ℓ F` are precisely
`±2ε_i`, `ε_i - ε_j` (`i ≠ j`), and `±(ε_i + ε_j)` (`i < j`), each root space is 1-dimensional
spanned by `rootVecTypeC`, the coroots are `±h_i`, `h_i - h_j`, and `±(h_i + h_j)`, and the
Killing form on `H` is `κ(D₁, D₂) = 4(ℓ + 1) ∑_i d₁_i d₂_i`. -/
theorem exercise_8_2_and_8_3_typeC (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    have : LieAlgebra.HasTrivialRadical F (LieAlgebra.Symplectic.sp (Fin ℓ) F) :=
      (exercise_6_5_b_repaired (F := F)).2.2.1 ℓ hℓ
    have : LieAlgebra.IsKilling F (LieAlgebra.Symplectic.sp (Fin ℓ) F) :=
      (LieAlgebra.hasTrivialRadical_iff_isKilling F _).mp ((exercise_6_5_b_repaired (F := F)).2.2.1 ℓ hℓ)
    have : (diagC ℓ F).IsCartanSubalgebra :=
      isCartanSubalgebra_of_isMaximalToral (diagC ℓ F) (exercise_8_1 ℓ).2.2.1.1
    have : LieModule.IsTriangularizable F (diagC ℓ F) (LieAlgebra.Symplectic.sp (Fin ℓ) F) :=
      isTriangularizable_of_isToral (diagC ℓ F) (exercise_8_1 ℓ).2.2.1.1.1
    (diagC ℓ F).root.card = 2 * ℓ * ℓ ∧
    (∀ α ∈ (diagC ℓ F).root, ∃! p : TypeCRootIdx ℓ, (α : Module.Dual F (diagC ℓ F)) = rootFunTypeC ℓ F p) ∧
    (∀ p : TypeCRootIdx ℓ,
      (LieAlgebra.rootSpace (diagC ℓ F) (rootFunTypeC ℓ F p : diagC ℓ F → F)).toSubmodule =
        F ∙ rootVecTypeC ℓ F p) ∧
    (∀ i : Fin ℓ,
      ⁅rootVecTypeC ℓ F (Sum.inl (true, i)), rootVecTypeC ℓ F (Sum.inl (false, i))⁆ =
        ((diagCEquiv ℓ F).symm (Pi.single i 1) : LieAlgebra.Symplectic.sp (Fin ℓ) F)) ∧
    (∀ D₁ D₂ : diagC ℓ F,
      killingForm F (LieAlgebra.Symplectic.sp (Fin ℓ) F) D₁ D₂ =
        4 * ((ℓ : F) + 1) * ∑ i : Fin ℓ, diagCEquiv ℓ F D₁ i * diagCEquiv ℓ F D₂ i) := by
  have : LieAlgebra.HasTrivialRadical F (LieAlgebra.Symplectic.sp (Fin ℓ) F) :=
    (exercise_6_5_b_repaired (F := F)).2.2.1 ℓ hℓ
  have : LieAlgebra.IsKilling F (LieAlgebra.Symplectic.sp (Fin ℓ) F) :=
    (LieAlgebra.hasTrivialRadical_iff_isKilling F _).mp ((exercise_6_5_b_repaired (F := F)).2.2.1 ℓ hℓ)
  have : (diagC ℓ F).IsCartanSubalgebra :=
    isCartanSubalgebra_of_isMaximalToral (diagC ℓ F) (exercise_8_1 ℓ).2.2.1.1
  have : LieModule.IsTriangularizable F (diagC ℓ F) (LieAlgebra.Symplectic.sp (Fin ℓ) F) :=
    isTriangularizable_of_isToral (diagC ℓ F) (exercise_8_1 ℓ).2.2.1.1.1
  have hcard_D : Fintype.card (TypeDRootIdx ℓ) = 2 * ℓ * (ℓ - 1) := card_typeDRootIdx ℓ
  have hcard_idx : Fintype.card (TypeCRootIdx ℓ) = 2 * ℓ * ℓ := by
    change Fintype.card ((Bool × Fin ℓ) ⊕ TypeDRootIdx ℓ) = 2 * ℓ * ℓ
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hcard_D]
    cases ℓ with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
  have hdim_C : Module.finrank F (LieAlgebra.Symplectic.sp (Fin ℓ) F) = ℓ * (2 * ℓ + 1) := by
    rw [HumphreysCh1.finrank_sp (F := F) ℓ]; ring
  have hcard_eq : Module.finrank F (diagC ℓ F) + Fintype.card (TypeCRootIdx ℓ) =
      Module.finrank F (LieAlgebra.Symplectic.sp (Fin ℓ) F) := by
    rw [(exercise_8_1 ℓ).2.2.1.2, hcard_idx, hdim_C]; ring
  have heval : ∀ (p : TypeCRootIdx ℓ) (k : Fin ℓ),
      rootFunTypeC ℓ F p ((diagCEquiv ℓ F).symm (Pi.single k 1)) =
        match p with
        | Sum.inl (true, i) => 2 * (if i = k then (1 : F) else 0)
        | Sum.inl (false, i) => -(2 * (if i = k then (1 : F) else 0))
        | Sum.inr (Sum.inl ⟨⟨i, j⟩, _⟩) => (if i = k then (1 : F) else 0) - (if j = k then 1 else 0)
        | Sum.inr (Sum.inr (true, ⟨⟨i, j⟩, _⟩)) => (if i = k then (1 : F) else 0) + (if j = k then 1 else 0)
        | Sum.inr (Sum.inr (false, ⟨⟨i, j⟩, _⟩)) => -((if i = k then (1 : F) else 0) + (if j = k then 1 else 0)) := by
    intro p k
    rcases p with ⟨b, i⟩ | (⟨⟨i, j⟩, _⟩ | ⟨b, ⟨⟨i, j⟩, _⟩⟩)
    · cases b <;> simp [rootFunTypeC, pairedDiagMat, Pi.single_apply, eq_comm]
    · simp [rootFunTypeC, pairedDiagMat, Pi.single_apply, eq_comm]
    · cases b <;> simp [rootFunTypeC, pairedDiagMat, Pi.single_apply, eq_comm]
  have hsqsum : ∀ p : TypeCRootIdx ℓ,
      (∑ k : Fin ℓ, (rootFunTypeC ℓ F p ((diagCEquiv ℓ F).symm (Pi.single k 1))) ^ 2) =
        match p with
        | Sum.inl _ => 4
        | Sum.inr _ => 2 := by
    intro p
    rcases p with ⟨b, i⟩ | (⟨⟨i, j⟩, hij⟩ | ⟨b, ⟨⟨i, j⟩, hij⟩⟩)
    · rw [Finset.sum_eq_single i]
      · rw [heval]; cases b <;> simp <;> norm_num
      · intro k _ hki; rw [heval]; cases b <;> simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          (rootFunTypeC ℓ F (Sum.inr (Sum.inl ⟨(i, j), hij⟩))
            ((diagCEquiv ℓ F).symm (Pi.single k 1))) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
          have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [heval]; simp [Ne.symm hk1, Ne.symm hk2]
      rw [hrest, add_zero, heval, heval]; simp [hij, hij.symm]; ring
    · have hne : i ≠ j := ne_of_lt hij
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          (rootFunTypeC ℓ F (Sum.inr (Sum.inr (b, ⟨(i, j), hij⟩)))
            ((diagCEquiv ℓ F).symm (Pi.single k 1))) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
          have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [heval]; cases b <;> simp [Ne.symm hk1, Ne.symm hk2]
      rw [hrest, add_zero, heval, heval]; cases b <;> simp [hne, hne.symm] <;> ring
  have hf_inj : Function.Injective (rootFunTypeC ℓ F) := by
    intro p1 p2 heq
    have hsq := congrArg (fun f : Module.Dual F (diagC ℓ F) =>
      ∑ k : Fin ℓ, (f ((diagCEquiv ℓ F).symm (Pi.single k 1))) ^ 2) heq
    rw [hsqsum p1, hsqsum p2] at hsq
    have hk : ∀ k : Fin ℓ,
        rootFunTypeC ℓ F p1 ((diagCEquiv ℓ F).symm (Pi.single k 1)) =
        rootFunTypeC ℓ F p2 ((diagCEquiv ℓ F).symm (Pi.single k 1)) := fun k =>
      congrArg (fun f : Module.Dual F (diagC ℓ F) => f _) heq
    rcases p1 with ⟨b1, i1⟩ | q1 <;> rcases p2 with ⟨b2, i2⟩ | q2
    · have hi := hk i1; rw [heval, heval] at hi
      by_cases hij : i2 = i1
      · subst hij; cases b1 <;> cases b2 <;> simp at hi ⊢
        · exact absurd (by linear_combination -hi : (4 : F) = 0) (by norm_num)
        · exact absurd (by linear_combination hi : (4 : F) = 0) (by norm_num)
      · cases b1 <;> cases b2 <;> simp [hij] at hi
    · exfalso; exact two_ne_zero (by linear_combination hsq : (2 : F) = 0)
    · exfalso; exact two_ne_zero (by linear_combination -hsq : (2 : F) = 0)
    · congr 1
      have hcoord : ∀ k : Fin ℓ,
          rootFunTypeD ℓ F q1 ((diagDEquiv ℓ F).symm (Pi.single k 1)) =
          rootFunTypeD ℓ F q2 ((diagDEquiv ℓ F).symm (Pi.single k 1)) := fun k => by
        have h1 := hk k
        have hC1 : rootFunTypeC ℓ F (Sum.inr q1) ((diagCEquiv ℓ F).symm (Pi.single k 1)) =
            rootFunTypeD ℓ F q1 ((diagDEquiv ℓ F).symm (Pi.single k 1)) := by
          rcases q1 with ⟨⟨i, j⟩, _⟩ | ⟨b, ⟨⟨i, j⟩, _⟩⟩
          · simp [rootFunTypeC, rootFunTypeD, pairedDiagMat]
          · cases b <;> simp [rootFunTypeC, rootFunTypeD, pairedDiagMat]
        have hC2 : rootFunTypeC ℓ F (Sum.inr q2) ((diagCEquiv ℓ F).symm (Pi.single k 1)) =
            rootFunTypeD ℓ F q2 ((diagDEquiv ℓ F).symm (Pi.single k 1)) := by
          rcases q2 with ⟨⟨i, j⟩, _⟩ | ⟨b, ⟨⟨i, j⟩, _⟩⟩
          · simp [rootFunTypeC, rootFunTypeD, pairedDiagMat]
          · cases b <;> simp [rootFunTypeC, rootFunTypeD, pairedDiagMat]
        rw [← hC1, ← hC2]; exact h1
      have hDeq : rootFunTypeD ℓ F q1 = rootFunTypeD ℓ F q2 := by
        apply LinearMap.ext; intro D
        have hD : D = ∑ k : Fin ℓ, diagDEquiv ℓ F D k • (diagDEquiv ℓ F).symm (Pi.single k 1) := by
          apply (diagDEquiv ℓ F).injective
          rw [map_sum]
          ext k
          simp only [Finset.sum_apply, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply,
            Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        rw [hD, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, hcoord k]
      exact rootFunTypeD_injective ℓ hDeq
  have hf_ne : ∀ p : TypeCRootIdx ℓ, rootFunTypeC ℓ F p ≠ 0 := fun p h0 => by
    have hsq := congrArg (fun f : Module.Dual F (diagC ℓ F) =>
      ∑ k : Fin ℓ, (f ((diagCEquiv ℓ F).symm (Pi.single k 1))) ^ 2) h0
    rw [hsqsum p] at hsq
    simp only [LinearMap.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hsq
    cases p <;> norm_num at hsq
  have hv_ne : ∀ p : TypeCRootIdx ℓ, rootVecTypeC ℓ F p ≠ 0 := fun p h0 => by
    rcases p with ⟨b, i⟩ | (⟨⟨i, j⟩, hij⟩ | ⟨b, ⟨⟨i, j⟩, hij⟩⟩)
    · cases b
      · have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inr i)) (Sum.inl i)
        simp [rootVecTypeC] at h
      · have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inl i)) (Sum.inr i)
        simp [rootVecTypeC] at h
    · have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inl i)) (Sum.inl j)
      simp [rootVecTypeC] at h
    · cases b
      · have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inr i)) (Sum.inl j)
        simp [rootVecTypeC, ne_of_lt hij] at h
      · have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inl i)) (Sum.inr j)
        simp [rootVecTypeC, ne_of_lt hij] at h
  have hv_eig : ∀ (p : TypeCRootIdx ℓ) (D : diagC ℓ F),
      ⁅(D : LieAlgebra.Symplectic.sp (Fin ℓ) F), rootVecTypeC ℓ F p⁆ =
        rootFunTypeC ℓ F p D • rootVecTypeC ℓ F p := by
    intro p D
    have hDeq : D.1.1 = pairedDiagMat (diagCEquiv ℓ F D) := by
      have := (diagCEquiv ℓ F).left_inv D
      exact (congrArg (fun X : diagC ℓ F => X.1.1) this).symm
    have hDr : ∀ k : Fin ℓ, D.1.1 (Sum.inr k) (Sum.inr k) = -D.1.1 (Sum.inl k) (Sum.inl k) := fun k => by
      have := congrFun (congrFun hDeq (Sum.inr k)) (Sum.inr k)
      simpa [pairedDiagMat] using this
    apply Subtype.ext
    change D.1.1 * (rootVecTypeC ℓ F p).1 - (rootVecTypeC ℓ F p).1 * D.1.1 =
      rootFunTypeC ℓ F p D • (rootVecTypeC ℓ F p).1
    rcases p with ⟨s, i⟩ | (⟨⟨i, j⟩, hij⟩ | ⟨s, ⟨⟨i, j⟩, hij⟩⟩)
    · cases s with
      | false =>
        dsimp only [rootVecTypeC]
        rw [diag_lie_single D.2]
        congr 1; simp [rootFunTypeC, hDr]; ring
      | true =>
        dsimp only [rootVecTypeC]
        rw [diag_lie_single D.2]
        congr 1; simp [rootFunTypeC, hDr]; ring
    · exact diag_lie_single_sub D.2 _ _ _ _
        (by simp [rootFunTypeC])
        (by simp [rootFunTypeC, hDr]; ring)
    · cases s with
      | false =>
        exact diag_lie_single_add D.2 _ _ _ _
          (by simp [rootFunTypeC, hDr]; ring)
          (by simp [rootFunTypeC, hDr]; ring)
      | true =>
        exact diag_lie_single_add D.2 _ _ _ _
          (by simp [rootFunTypeC, hDr])
          (by simp [rootFunTypeC, hDr]; ring)
  obtain ⟨hRcard, hRbij, hRspan, hRkill⟩ :=
    roots_and_killing_of_exhaustion (diagC ℓ F) (exercise_8_1 ℓ).2.2.1.1
      (rootFunTypeC ℓ F) (rootVecTypeC ℓ F) hf_inj hf_ne hv_ne hv_eig hcard_eq
  refine ⟨hRcard.trans hcard_idx, hRbij, hRspan, fun i => ?_, fun D₁ D₂ => ?_⟩
  · -- `[E_{L i, R i}, E_{R i, L i}] = h_i`
    apply Subtype.ext
    change ⁅Matrix.single (Sum.inl i) (Sum.inr i) (1 : F), Matrix.single (Sum.inr i) (Sum.inl i) 1⁆ =
      pairedDiagMat (Pi.single i 1)
    rw [HumphreysCh1.matrix_unit_bracket]
    ext (r | r) (c | c) <;>
      simp [pairedDiagMat, Matrix.single_apply, Pi.single_apply] <;>
      (by_cases hrc : r = c
       · subst hrc; by_cases h1 : i = r <;> simp [h1, eq_comm]
       · have hnr : ¬ (i = r ∧ i = c) := fun ⟨a, b⟩ => hrc (a.symm.trans b)
         simp [hrc, hnr])
  · -- Killing form on `diagC ℓ F`: `4(ℓ + 1) ∑ d₁_i d₂_i`!
    rw [hRkill D₁ D₂, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hlong : (∑ s : Bool × Fin ℓ,
        rootFunTypeC ℓ F (Sum.inl s) D₁ * rootFunTypeC ℓ F (Sum.inl s) D₂) =
        8 * ∑ i : Fin ℓ, diagCEquiv ℓ F D₁ i * diagCEquiv ℓ F D₂ i := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [rootFunTypeC]; ring
    have hshort := sum_diff_add_sum_add_roots (diagCEquiv ℓ F D₁) (diagCEquiv ℓ F D₂)
    have hshort' : (∑ p : { p : Fin ℓ × Fin ℓ // p.1 ≠ p.2 },
          rootFunTypeC ℓ F (Sum.inr (Sum.inl p)) D₁ * rootFunTypeC ℓ F (Sum.inr (Sum.inl p)) D₂) +
        (∑ s : Bool × { p : Fin ℓ × Fin ℓ // p.1 < p.2 },
          rootFunTypeC ℓ F (Sum.inr (Sum.inr s)) D₁ * rootFunTypeC ℓ F (Sum.inr (Sum.inr s)) D₂) =
        4 * ((ℓ : F) - 1) * ∑ i : Fin ℓ, diagCEquiv ℓ F D₁ i * diagCEquiv ℓ F D₂ i := by
      rw [← hshort]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => by simp [rootFunTypeC])
        (Finset.sum_congr rfl fun s _ => ?_)
      rcases s with ⟨b', ⟨⟨i, j⟩, _⟩⟩
      cases b' <;> simp [rootFunTypeC]
    rw [hlong, hshort']; ring

/-- **Exercise 8.3** (Humphreys p. 40): Unified summary of the explicit restriction of the Killing
form `κ` to the diagonal maximal toral subalgebra `H` in all four classical families `A_ℓ, B_ℓ,
C_ℓ, D_ℓ`. -/
theorem exercise_8_3 (ℓ : ℕ) :
    (1 ≤ ℓ → ∀ D₁ D₂ : diagA ℓ F,
      killingForm F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) D₁ D₂ =
        2 * ((ℓ + 1 : ℕ) : F) * ∑ i : Fin (ℓ + 1), D₁.1.1 i i * D₂.1.1 i i) ∧
    (1 ≤ ℓ → ∀ D₁ D₂ : diagB ℓ F,
      killingForm F (humphreysTypeB ℓ F) D₁ D₂ =
        2 * (2 * (ℓ : F) - 1) * ∑ i : Fin ℓ, diagBEquiv ℓ F two_ne_zero D₁ i *
          diagBEquiv ℓ F two_ne_zero D₂ i) ∧
    (1 ≤ ℓ → ∀ D₁ D₂ : diagC ℓ F,
      killingForm F (LieAlgebra.Symplectic.sp (Fin ℓ) F) D₁ D₂ =
        4 * ((ℓ : F) + 1) * ∑ i : Fin ℓ, diagCEquiv ℓ F D₁ i * diagCEquiv ℓ F D₂ i) ∧
    (2 ≤ ℓ → ∀ D₁ D₂ : diagD ℓ F,
      killingForm F (LieAlgebra.Orthogonal.typeD (Fin ℓ) F) D₁ D₂ =
        4 * ((ℓ : F) - 1) * ∑ i : Fin ℓ, diagDEquiv ℓ F D₁ i * diagDEquiv ℓ F D₂ i) :=
  ⟨fun hℓ => (exercise_8_2_and_8_3_typeA ℓ hℓ).2.2.2.2,
   fun hℓ => (exercise_8_2_and_8_3_typeB ℓ hℓ).2.2.2.2,
   fun hℓ => (exercise_8_2_and_8_3_typeC ℓ hℓ).2.2.2.2,
   fun hℓ => (exercise_8_2_and_8_3_typeD ℓ hℓ).2.2.2.2.2⟩

end Ex8_2_and_8_3

/-! ## Exercises 8.4 & 8.5 (p. 40) -/

/-- **Exercise 8.4** (Humphreys p. 40): Every maximal toral subalgebra of `sl(2, F)` (`CharZero F`,
`IsAlgClosed F`) is one-dimensional. -/
theorem exercise_8_4 {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (H : LieSubalgebra F (Sl2 F)) (hH : IsMaximalToral H) :
    Module.finrank F H = 1 := by
  have : LieAlgebra.HasTrivialRadical F (Sl2 F) := (exercise_6_5_b_repaired (F := F)).1 1 le_rfl
  have : LieAlgebra.IsKilling F (Sl2 F) :=
    (LieAlgebra.hasTrivialRadical_iff_isKilling F _).mp ((exercise_6_5_b_repaired (F := F)).1 1 le_rfl)
  have hcart : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
  obtain ⟨hdim, heven⟩ := finrank_eq_finrank_cartan_add_card_roots H hH
  have hsl_dim : Module.finrank F (Sl2 F) = 3 := by simp
  rw [hsl_dim] at hdim
  have hntL : Nontrivial (Sl2 F) := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  have hH_pos : 0 < Module.finrank F H := finrank_pos_of_isCartanSubalgebra H
  have hH_lt3 : Module.finrank F H < 3 := by
    by_contra hge
    have htop : H = ⊤ :=
      LieSubalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq (by
        have hle : Module.finrank F H ≤ Module.finrank F (Sl2 F) := Submodule.finrank_le H.toSubmodule
        change Module.finrank F H = Module.finrank F (Sl2 F)
        omega))
    have hHab : IsLieAbelian H := lemma_8_1 H hH.1
    have h0 : ⁅sl2X F, sl2Y F⁆ = 0 := by
      have hx : sl2X F ∈ H := htop ▸ trivial
      have hy : sl2Y F ∈ H := htop ▸ trivial
      exact congrArg Subtype.val (trivial_lie_zero H H ⟨sl2X F, hx⟩ ⟨sl2Y F, hy⟩)
    rw [lie_sl2X_sl2Y] at h0
    have h10 : (1 : F) = 0 := by
      simpa [sl2H] using congrFun (congrFun (congrArg Subtype.val h0) (0 : Fin 2)) (0 : Fin 2)
    exact one_ne_zero h10
  rcases heven with ⟨k, hk⟩
  omega

/-- **Exercise 8.5** (Humphreys p. 40): If `L` is semisimple (`CharZero F`, `IsAlgClosed F`) and
`H` is a maximal toral subalgebra of `L`, then `H` is self-normalizing (`H.normalizer = H`). -/
theorem exercise_8_5 {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (H : LieSubalgebra F L) (hH : IsMaximalToral H) :
    H.normalizer = H :=
  (isCartanSubalgebra_of_isMaximalToral H hH).self_normalizing

/-! ## Exercise 8.6 (p. 41) — Killing-Dual Basis of `sl(n, F)` -/

/-- Explicit Killing-dual basis vectors of `sl(ℓ + 1, F)` (`n = ℓ + 1 ≥ 2`) relative to
`slStdBasis ℓ F`:
- `E_{ij}` (`i ≠ j`) ↦ `(2(ℓ + 1))⁻¹ • E_{ji}`;
- `h_k = E_{kk} - E_{k+1, k+1}` (`k : Fin ℓ`) ↦
  `(2(ℓ + 1)²)⁻¹ • ∑_{m : Fin ℓ} ((min m k + 1) * (ℓ - max m k)) • h_m`
  `= (2(ℓ + 1)²)⁻¹ • diag(ℓ - k, …, ℓ - k, -(k + 1), …, -(k + 1))`. -/
noncomputable def slKillingDualVec (ℓ : ℕ) (F : Type*) [Field F] :
    SlStdIdx ℓ → LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F
  | Sum.inl ⟨⟨i, j⟩, hij⟩ =>
      ((2 * ((ℓ + 1 : ℕ) : F))⁻¹) • LieAlgebra.SpecialLinear.single j i hij.symm (1 : F)
  | Sum.inr k =>
      ((2 * (((ℓ + 1 : ℕ) : F) ^ 2))⁻¹) •
        ∑ m : Fin ℓ, (((min m.1 k.1 + 1) * (ℓ - max m.1 k.1) : ℕ) : F) •
          slStdVec ℓ F (Sum.inr m)

/-- **Exercise 8.6** (Humphreys p. 41): For every `ℓ ≥ 1` (`n = ℓ + 1 ≥ 2`, `CharZero F`),
`slKillingDualVec ℓ F` is the basis of `sl(ℓ + 1, F)` dual to `slStdBasis ℓ F` with respect to
the Killing form `κ` (and `slKillingDualVec ℓ F (Sum.inr k)` has diagonal entry
`(ℓ - k) / (2(ℓ + 1)²)` for `r ≤ k` and `-(k + 1) / (2(ℓ + 1)²)` for `r > k`). -/
theorem exercise_8_6 {F : Type*} [Field F] [CharZero F] (ℓ : ℕ) :
    (∀ (k : Fin ℓ) (r s : Fin (ℓ + 1)),
      (slKillingDualVec ℓ F (Sum.inr k) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F) r s =
        if r = s then
          ((2 * (((ℓ + 1 : ℕ) : F) ^ 2))⁻¹) *
            (if r.1 ≤ k.1 then ((ℓ - k.1 : ℕ) : F) else -((k.1 + 1 : ℕ) : F))
        else 0) ∧
    (∀ idx₁ idx₂ : SlStdIdx ℓ,
      killingForm F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F)
        (slStdBasis ℓ F idx₁) (slKillingDualVec ℓ F idx₂) =
        if idx₁ = idx₂ then 1 else 0) := by
  have hn0 : ((ℓ + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n0 : 2 * ((ℓ + 1 : ℕ) : F) ≠ 0 := mul_ne_zero two_ne_zero hn0
  have h2n2 : 2 * (((ℓ + 1 : ℕ) : F) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hn0)
  have hdiag_entry : ∀ (k : Fin ℓ) (r s : Fin (ℓ + 1)),
      (slKillingDualVec ℓ F (Sum.inr k) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F) r s =
        if r = s then
          ((2 * (((ℓ + 1 : ℕ) : F) ^ 2))⁻¹) *
            (if r.1 ≤ k.1 then ((ℓ - k.1 : ℕ) : F) else -((k.1 + 1 : ℕ) : F))
        else 0 := by
    intro k r s
    let g : ℕ → F := fun m => (((min m k.1 + 1) * (ℓ - max m k.1) : ℕ) : F)
    have hcoe : (slKillingDualVec ℓ F (Sum.inr k) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F) r s =
        ((2 * (((ℓ + 1 : ℕ) : F) ^ 2))⁻¹) *
          ∑ m : Fin ℓ, g m.1 *
            ((Matrix.single m.castSucc m.castSucc (1 : F) -
              Matrix.single m.succ m.succ (1 : F)) r s) := by
      simp only [slKillingDualVec, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
      congr 1
      have hsum_val : ((∑ m : Fin ℓ, g m.1 • slStdVec ℓ F (Sum.inr m) :
          LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F) =
          ∑ m : Fin ℓ, g m.1 • (slStdVec ℓ F (Sum.inr m) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F) := by
        change (LieSubalgebra.incl _).toLinearMap _ = _; simp [map_sum]
      rw [hsum_val, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun m _ => by
        simp [slStdVec, LieAlgebra.SpecialLinear.val_singleSubSingle]
    rw [hcoe]
    by_cases hrs : r = s
    · subst hrs
      rw [ite_eq_left rfl]; congr 1
      -- Compute the telescoping sum `∑ m : Fin ℓ, g m * (δ_{m, r} - δ_{m+1, r})`!
      have hterm : ∀ m : Fin ℓ,
          g m.1 * ((Matrix.single m.castSucc m.castSucc (1 : F) -
              Matrix.single m.succ m.succ (1 : F)) r r) =
          (if m.1 = r.1 then g m.1 else 0) - (if m.1 + 1 = r.1 then g m.1 else 0) := fun m => by
        simp only [Matrix.sub_apply, Matrix.single_apply, and_self, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_succ, mul_sub]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hsum1 : ∑ m : Fin ℓ, (if m.1 = r.1 then g m.1 else 0) =
          if r.1 < ℓ then g r.1 else 0 := by
        by_cases hrl : r.1 < ℓ
        · rw [ite_eq_left hrl, Finset.sum_eq_single (⟨r.1, hrl⟩ : Fin ℓ)]
          · simp
          · intro m _ hmr; have : m.1 ≠ r.1 := fun h => hmr (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hrl]
          refine Finset.sum_eq_zero fun m _ => by
            have : m.1 ≠ r.1 := by omega
            simp [this]
      have hsum2 : ∑ m : Fin ℓ, (if m.1 + 1 = r.1 then g m.1 else 0) =
          if 0 < r.1 then g (r.1 - 1) else 0 := by
        by_cases hr0 : 0 < r.1
        · rw [ite_eq_left hr0, Finset.sum_eq_single (⟨r.1 - 1, by omega⟩ : Fin ℓ)]
          · simp [show r.1 - 1 + 1 = r.1 by omega]
          · intro m _ hmr
            have : m.1 + 1 ≠ r.1 := fun h => hmr (Fin.ext (by dsimp; omega))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hr0]
          refine Finset.sum_eq_zero fun m _ => by
            have : m.1 + 1 ≠ r.1 := by omega
            simp [this]
      rw [hsum1, hsum2]
      by_cases hrk : r.1 ≤ k.1
      · rw [ite_eq_left hrk, ite_eq_left (show r.1 < ℓ by omega)]
        by_cases hr0 : 0 < r.1
        · rw [ite_eq_left hr0]
          simp only [g, Nat.min_eq_left hrk, Nat.max_eq_right hrk,
            Nat.min_eq_left (show r.1 - 1 ≤ k.1 by omega),
            Nat.max_eq_right (show r.1 - 1 ≤ k.1 by omega), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hsub : ((r.1 - 1 : ℕ) : F) + 1 = (r.1 : F) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hsub]; ring
        · rw [ite_eq_right hr0, sub_zero]
          have hr_eq : r.1 = 0 := by omega
          simp [g, hr_eq]
      · rw [ite_eq_right hrk, ite_eq_left (show 0 < r.1 by omega)]
        by_cases hrl : r.1 < ℓ
        · rw [ite_eq_left hrl]
          simp only [g, Nat.min_eq_right (show k.1 ≤ r.1 by omega),
            Nat.max_eq_left (show k.1 ≤ r.1 by omega),
            Nat.min_eq_right (show k.1 ≤ r.1 - 1 by omega),
            Nat.max_eq_left (show k.1 ≤ r.1 - 1 by omega), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hsub1 : ((ℓ - r.1 : ℕ) : F) = (ℓ : F) - (r.1 : F) := Nat.cast_sub (by omega)
          have hsub2 : ((ℓ - (r.1 - 1) : ℕ) : F) = (ℓ : F) - (r.1 : F) + 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          rw [hsub1, hsub2]; ring
        · rw [ite_eq_right hrl, zero_sub]
          have hr_eq : r.1 = ℓ := by omega
          simp only [g, hr_eq, Nat.min_eq_right (show k.1 ≤ ℓ - 1 by omega),
            Nat.max_eq_left (show k.1 ≤ ℓ - 1 by omega), show ℓ - (ℓ - 1) = 1 by omega, mul_one]
    · rw [ite_eq_right hrs]
      have h0 : ∑ m : Fin ℓ, g m.1 *
          ((Matrix.single m.castSucc m.castSucc (1 : F) -
            Matrix.single m.succ m.succ (1 : F)) r s) = 0 :=
        Finset.sum_eq_zero fun m _ => by
          have h1 : ¬ (m.castSucc = r ∧ m.castSucc = s) := fun ⟨a, b⟩ => hrs (a.symm.trans b)
          have h2 : ¬ (m.succ = r ∧ m.succ = s) := fun ⟨a, b⟩ => hrs (a.symm.trans b)
          simp [h1, h2]
      rw [h0, mul_zero]
  refine ⟨hdiag_entry, fun idx₁ idx₂ => ?_⟩
  rw [killingForm_sl_apply, slStdBasis_apply]
  rcases idx₁ with ⟨⟨i, j⟩, hij⟩ | k1 <;> rcases idx₂ with ⟨⟨a, b⟩, hab⟩ | k2
  · -- Off-diagonal vs off-diagonal
    have htr : ((slStdVec ℓ F (Sum.inl ⟨(i, j), hij⟩) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F) *
        (slKillingDualVec ℓ F (Sum.inl ⟨(a, b), hab⟩) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F)).trace =
        if i = a ∧ j = b then (2 * ((ℓ + 1 : ℕ) : F))⁻¹ else 0 := by
      simp only [slStdVec, slKillingDualVec, SetLike.val_smul, Matrix.mul_smul, Matrix.trace_smul,
        LieAlgebra.SpecialLinear.val_single, smul_eq_mul]
      have hmul : (Matrix.single i j (1 : F) * Matrix.single b a (1 : F)).trace =
          if i = a ∧ j = b then 1 else 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        by_cases h : i = a ∧ j = b
        · rcases h with ⟨rfl, rfl⟩
          rw [ite_eq_left ⟨rfl, rfl⟩, Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [Ne.symm hkj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro r _ hri; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hri]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [ite_eq_right h]
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => ?_
          by_cases h1 : i = r ∧ j = k
          · rcases h1 with ⟨rfl, rfl⟩
            have h2 : ¬ (b = j ∧ a = i) := fun ⟨hb, ha⟩ => h ⟨ha.symm, hb.symm⟩
            simp [h2]
          · simp [h1]
      rw [hmul]; split_ifs <;> ring
    rw [htr]
    by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      exact mul_inv_cancel₀ h2n0
    · have hne : (Sum.inl ⟨(i, j), hij⟩ : SlStdIdx ℓ) ≠ Sum.inl ⟨(a, b), hab⟩ := by
        intro heq; apply h; injection heq with heq'; injection heq' with heq''
        exact Prod.mk.inj heq''
      simp [h, hne]
  · -- Off-diagonal vs diagonal: trace is `0`!
    have htr : ((slStdVec ℓ F (Sum.inl ⟨(i, j), hij⟩) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F) *
        (slKillingDualVec ℓ F (Sum.inr k2) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F)).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, slStdVec,
        LieAlgebra.SpecialLinear.val_single, Matrix.single_apply, hdiag_entry]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : i = r ∧ j = c
      · rcases h1 with ⟨rfl, rfl⟩; simp [hij.symm]
      · simp [h1]
    rw [htr, mul_zero]; simp
  · -- Diagonal vs off-diagonal: trace is `0`!
    have htr : ((slStdVec ℓ F (Sum.inr k1) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F) *
        (slKillingDualVec ℓ F (Sum.inl ⟨(a, b), hab⟩) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F)).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, slStdVec, slKillingDualVec,
        SetLike.val_smul, LieAlgebra.SpecialLinear.val_singleSubSingle,
        LieAlgebra.SpecialLinear.val_single, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.single_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : b = c ∧ a = r
      · rcases h1 with ⟨rfl, rfl⟩
        have hba : a ≠ b := hab
        have h2 : ¬ (k1.castSucc = a ∧ k1.castSucc = b) := fun ⟨x, y⟩ => hba (x.symm.trans y)
        have h3 : ¬ (k1.succ = a ∧ k1.succ = b) := fun ⟨x, y⟩ => hba (x.symm.trans y)
        simp [h2, h3]
      · simp [h1]
    rw [htr, mul_zero]; simp
  · -- Diagonal vs diagonal: `Tr((E_{k1,k1} - E_{k1+1, k1+1}) * h_{k2}^*) = δ_{k1, k2} / (2(ℓ+1))`!
    have htr : ((slStdVec ℓ F (Sum.inr k1) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F) *
        (slKillingDualVec ℓ F (Sum.inr k2) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F)).trace =
        (slKillingDualVec ℓ F (Sum.inr k2) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F) k1.castSucc k1.castSucc -
        (slKillingDualVec ℓ F (Sum.inr k2) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F) k1.succ k1.succ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, slStdVec,
        LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply]
      have hdiag : ∀ r : Fin (ℓ + 1),
          ∑ c : Fin (ℓ + 1),
            ((if k1.castSucc = r ∧ k1.castSucc = c then (1 : F) else 0) -
              if k1.succ = r ∧ k1.succ = c then 1 else 0) *
            (slKillingDualVec ℓ F (Sum.inr k2) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F) c r =
          (if k1.castSucc = r then (slKillingDualVec ℓ F (Sum.inr k2) : Matrix _ _ F) r r else 0) -
          (if k1.succ = r then (slKillingDualVec ℓ F (Sum.inr k2) : Matrix _ _ F) r r else 0) := by
        intro r
        rw [Finset.sum_eq_single r]
        · simp only [and_self]; split_ifs <;> ring
        · intro c _ hcr
          have h1 : ¬ (k1.castSucc = r ∧ k1.castSucc = c) := fun ⟨x, y⟩ => hcr (y.symm.trans x)
          have h2 : ¬ (k1.succ = r ∧ k1.succ = c) := fun ⟨x, y⟩ => hcr (y.symm.trans x)
          simp [h1, h2]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      simp only [hdiag, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [htr, hdiag_entry k2 k1.castSucc k1.castSucc, hdiag_entry k2 k1.succ k1.succ]
    simp only [↓reduceIte, Fin.val_castSucc, Fin.val_succ]
    by_cases hk : k1 = k2
    · subst hk
      have h1 : k1.1 ≤ k1.1 := le_rfl
      have h2 : ¬ (k1.1 + 1 ≤ k1.1) := by omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left rfl]
      have hadd : ((ℓ - k1.1 : ℕ) : F) + ((k1.1 + 1 : ℕ) : F) = ((ℓ + 1 : ℕ) : F) := by
        rw [Nat.cast_sub (le_of_lt k1.2)]; push_cast; ring
      field_simp [h2n0, h2n2, hn0]
      rw [← hadd]; ring
    · have hne : (Sum.inr k1 : SlStdIdx ℓ) ≠ Sum.inr k2 := fun h => hk (Sum.inr.inj h)
      rw [ite_eq_right hne]
      have hval_ne : k1.1 ≠ k2.1 := fun h => hk (Fin.ext h)
      by_cases hlt : k1.1 < k2.1
      · have h1 : k1.1 ≤ k2.1 := le_of_lt hlt
        have h2 : k1.1 + 1 ≤ k2.1 := by omega
        rw [ite_eq_left h1, ite_eq_left h2, sub_self, mul_zero]
      · have h1 : ¬ (k1.1 ≤ k2.1) := by omega
        have h2 : ¬ (k1.1 + 1 ≤ k2.1) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, sub_self, mul_zero]

/-! ## Exercise 8.7 (p. 41) — Centralizer `C_L(h)` Reductive & Regular Elements -/

/-- The centralizer `C_L(h) = {x ∈ L | [h, x] = 0}` of a single element `h ∈ L`. -/
def centralizerOfElem {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L] (h : L) :
    LieSubalgebra F L where
  carrier := {x : L | ⁅h, x⁆ = 0}
  add_mem' := fun {a b} hx hy => by
    change ⁅h, a + b⁆ = 0; rw [lie_add, hx, hy, add_zero]
  zero_mem' := lie_zero h
  smul_mem' := fun c x hx => by
    change ⁅h, c • x⁆ = 0; rw [lie_smul, hx, smul_zero]
  lie_mem' := fun {x y} hx hy => by
    change ⁅h, ⁅x, y⁆⁆ = 0; rw [leibniz_lie h x y, hx, hy, zero_lie, lie_zero, add_zero]

@[simp]
theorem mem_centralizerOfElem_iff {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (h x : L) : x ∈ centralizerOfElem (F := F) h ↔ ⁅h, x⁆ = 0 := Iff.rfl

/-- Helper: Avoidance of finitely many proper subspaces of a vector space over an infinite field. -/
private theorem exists_notMem_biUnion_of_ne_top {F V ι : Type*} [Field F] [Infinite F]
    [AddCommGroup V] [Module F V] (s : Finset ι) (W : ι → Submodule F V)
    (hW : ∀ i ∈ s, W i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ W i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s has ih =>
    obtain ⟨u, hu⟩ := ih fun i hi => hW i (Finset.mem_insert_of_mem hi)
    by_cases hua : u ∉ W a
    · exact ⟨u, fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hua
        · exact hu i hi'⟩
    · push Not at hua
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ W a := by
        by_contra hall; push Not at hall
        exact hW a (Finset.mem_insert_self a s) (eq_top_iff.mpr fun x _ => hall x)
      -- For every `i ∈ s`, at most one `c : F` satisfies `u + c • w ∈ W i` (since `u ∉ W i`)!
      have huniq : ∀ i ∈ s, ∀ c1 c2 : F, u + c1 • w ∈ W i → u + c2 • w ∈ W i → c1 = c2 := by
        intro i hi c1 c2 h1 h2
        by_contra hne
        have hdiff : (c1 - c2) • w ∈ W i := by
          have := (W i).sub_mem h1 h2
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        have hwW : w ∈ W i := by
          have := (W i).smul_mem (c1 - c2)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        have huW : u ∈ W i := by
          have := (W i).sub_mem h1 ((W i).smul_mem c1 hwW)
          rwa [add_sub_cancel_right] at this
        exact hu i hi huW
      -- Collect the finitely many bad scalars `c ≠ 0` (at most one per `i ∈ s`, plus `0`)!
      let bad : Finset F := insert 0 (s.biUnion fun i =>
        if h : ∃ c : F, u + c • w ∈ W i then {h.choose} else ∅)
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
      have hc0 : c ≠ 0 := fun h0 => hc (Finset.mem_insert.mpr (Or.inl h0))
      refine ⟨u + c • w, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · intro hmem
        have hcw : c • w ∈ W i := by
          have := (W i).sub_mem hmem hua; rwa [add_sub_cancel_left] at this
        exact hw (by simpa [inv_smul_smul₀ hc0] using (W i).smul_mem c⁻¹ hcw)
      · intro hmem
        apply hc
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, hi', ?_⟩)
        have hex : ∃ c' : F, u + c' • w ∈ W i := ⟨c, hmem⟩
        rw [dite_eq_left hex, Finset.mem_singleton]
        exact huniq i hi' c hex.choose hmem hex.choose_spec

/-- **Exercise 8.7** (Humphreys p. 41):
1. If `L` is semisimple (`CharZero F`, `IsAlgClosed F`), `H` is a maximal toral subalgebra, and
   `h ∈ H`, then `C_L(h)` (`centralizerOfElem h`) is **reductive** (in the sense of Exercise 6.5).
2. `H` contains regular elements `h ∈ H` with `C_L(h) = H`.
3. In `sl(n, F)` (`n = ℓ + 1 ≥ 2`) with `H = diagA ℓ F`, `C_L(h) = H` if and only if the diagonal
   entries of `h` are pairwise distinct. -/
theorem exercise_8_7 {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (H : LieSubalgebra F L) (hH : IsMaximalToral H) :
    (∀ h : H, IsReductive F (centralizerOfElem (F := F) h.1)) ∧
    (∃ h : H, centralizerOfElem (F := F) h.1 = H) ∧
    (∀ (ℓ : ℕ) (h : diagA ℓ F),
      centralizerOfElem (F := F) h.1 = diagA ℓ F ↔
        ∀ i j : Fin (ℓ + 1), i ≠ j → h.1.1 i i ≠ h.1.1 j j) := by
  have : LieAlgebra.IsKilling F L := inferInstance
  have hHab : IsLieAbelian H := lemma_8_1 H hH.1
  have hcart : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
  have htri : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
  have hmem_rt := (rootSpaceDecomposition_of_isToral H hH.1).2.1
  refine ⟨fun h => ?_, ?_, fun ℓ h => ?_⟩
  · -- Part 1: `M := C_L(h)` is reductive (`Rad M = Z(M)`).
    let M := centralizerOfElem (F := F) h.1
    have hH_le_M : H ≤ M := fun x hx =>
      congrArg Subtype.val (trivial_lie_zero H H h ⟨x, hx⟩)
    -- Every `y ∈ M` is a sum of weight vectors `y_α ∈ M ∩ L_α` (with `α(h) = 0`)!
    -- Moreover, `I := Rad M` is an ideal of `M`, hence stable under `ad_L H`!
    let R : LieIdeal F M := LieAlgebra.radical F M
    have hR_sol : LieAlgebra.IsSolvable R := inferInstance
    -- Lift `R` to an `H`-submodule `R_L` of `L`!
    let RL : LieSubmodule F H L :=
      { R.toSubmodule.map M.incl.toLinearMap with
        lie_mem := fun {x w} hw => by
          rcases hw with ⟨u, hu, rfl⟩
          exact ⟨⁅(⟨x.1, hH_le_M x.2⟩ : M), u⁆, R.lie_mem hu, rfl⟩ }
    -- Show `RL ≤ H`! First, since `H` acts semisimply on `L`, `RL` decomposes into its intersections
    -- with root spaces `L_α`!
    have hRL_decomp : ∀ y ∈ RL,
        y ∈ ⨆ α : LieModule.Weight F H L, (RL ⊓ LieAlgebra.rootSpace H α).toSubmodule := by
      -- Since `RL` is an `H`-submodule and `H` is abelian/triangularizable on `RL` (sub-rep of `L`),
      -- `RL = ⨆ α, genWeightSpace RL α`!
      have htri_RL : LieModule.IsTriangularizable F H RL := by
        refine ⟨fun x => ?_⟩
        have hinv : ∀ v ∈ RL.toSubmodule, LieModule.toEnd F H L x v ∈ RL.toSubmodule :=
          fun v hv => RL.lie_mem hv
        have hss : Module.End.IsSemisimple ((LieModule.toEnd F H L x).restrict hinv) :=
          Module.End.isFinitelySemisimple_iff_isSemisimple.mp
            ((hH.1 x).isFinitelySemisimple.restrict hinv)
        have heq : LieModule.toEnd F H RL x = (LieModule.toEnd F H L x).restrict hinv := by ext u; rfl
        have htop := (isSemisimple_iff_iSup_eigenspace_eq_top (F := F) _).mp (heq ▸ hss)
        exact eq_top_iff.mpr (le_trans (eq_top_iff.mp htop) (iSup_mono fun μ => Module.End.eigenspace_le_maxGenEigenspace))
      intro y hy
      have hy' : (⟨y, hy⟩ : RL) ∈ ⨆ α : LieModule.Weight F H RL,
          (LieModule.genWeightSpace RL α).toSubmodule := by
        rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' F H RL]; trivial
      have hmap : ∀ u : RL, u ∈ ⨆ α : LieModule.Weight F H RL, (LieModule.genWeightSpace RL α).toSubmodule →
          (u : L) ∈ ⨆ α : LieModule.Weight F H L, (RL ⊓ LieAlgebra.rootSpace H α).toSubmodule := by
        intro u hu
        induction hu using Submodule.iSup_induction' with
        | mem α z hz =>
          by_cases hz0 : z = 0
          · subst hz0; exact Submodule.zero_mem _
          · have hz_wt : (z : L) ∈ LieAlgebra.rootSpace H (α : H → F) := by
              rw [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace]
              intro x
              obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace RL α z).mp hz x
              refine ⟨k, ?_⟩
              have hpow : ∀ m : ℕ, (((LieModule.toEnd F H RL x - α x • 1) ^ m) z : L) =
                  ((LieModule.toEnd F H L x - α x • 1) ^ m) (z : L) := by
                intro m; induction m with
                | zero => rfl
                | succ m ih =>
                  rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
                  rfl
              rw [← hpow k, hk]; rfl
            have hne_L : LieAlgebra.rootSpace H (α : H → F) ≠ ⊥ := fun hbot =>
              hz0 (Subtype.ext (by rwa [hbot, LieSubmodule.mem_bot] at hz_wt))
            let αL : LieModule.Weight F H L := ⟨α, hne_L⟩
            exact le_iSup (fun β : LieModule.Weight F H L => (RL ⊓ LieAlgebra.rootSpace H β).toSubmodule)
              αL ⟨z.2, hz_wt⟩
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
      exact hmap ⟨y, hy⟩ hy'
    -- No nonzero root space `L_α` (`α ≠ 0`) can meet `RL` nontrivially!
    have hRL_root_bot : ∀ α : LieModule.Weight F H L, α.IsNonZero →
        RL ⊓ LieAlgebra.rootSpace H α = ⊥ := by
      intro α hα
      rw [eq_bot_iff]; intro x ⟨hxRL, hxα⟩
      by_contra hx0
      rw [LieSubmodule.mem_bot] at hx0
      -- Since `x ∈ RL ≤ M`, `0 = ⁅h, x⁆ = α(h) • x`, so `α(h) = 0`!
      rcases hxRL with ⟨xM, hxMR, rfl⟩
      have hαh : α h = 0 := by
        have h0 : ⁅(h : L), xM.1⁆ = 0 := xM.2
        rw [(hmem_rt α xM.1).mp hxα h] at h0
        exact (smul_eq_zero.mp h0).resolve_right hx0
      -- By Prop 8.3(f), `∃ yα ∈ L_{-α}` forming an `sl(2, F)`-triple `(x, yα, hα)`!
      obtain ⟨yα, hyα, hxy, hhx, hhy, Sα, eS, heX, heY, heH⟩ :=
        (proposition_8_3 H hH).2.2.2.2.2.1 α hα xM.1 hxα hx0
      -- Since `(-α)(h) = -α(h) = 0`, `yα ∈ M`!
      have hyM : yα ∈ M := by
        rw [mem_centralizerOfElem_iff, (hmem_rt (-α) yα).mp hyα h]
        change -(α h) • yα = 0; rw [hαh, neg_zero, zero_smul]
      -- Since `R` is an ideal of `M`, `hα = ⁅x, yα⁆ ∈ R` and `yα = (-1/2) ⁅hα, yα⁆ ∈ R`, so `Sα ≤ R`!
      let yM : M := ⟨yα, hyM⟩
      let hαM : M := ⁅xM, yM⁆
      have hhαR : hαM ∈ R := by
        change ⁅xM, yM⁆ ∈ R
        rw [← lie_skew]; exact R.neg_mem (R.lie_mem hxMR)
      have hyR : yM ∈ R := by
        have h1 : ⁅hαM, yM⁆ ∈ R := by
          rw [← lie_skew]; exact R.neg_mem (R.lie_mem hhαR)
        have h2 : ⁅hαM, yM⁆ = (-2 : F) • yM := Subtype.ext (by
          change ⁅⁅xM.1, yα⁆, yα⁆ = (-2 : F) • yα
          rw [hxy, hhy, neg_smul])
        rw [h2] at h1
        have hne : (-2 : F) ≠ 0 := neg_ne_zero.mpr two_ne_zero
        simpa [inv_smul_smul₀ hne] using R.smul_mem (-2 : F)⁻¹ h1
      -- Now embed `Sl2 F ↪ R` via `eS` (since `x, y, hα ∈ R`, `eS` lands in `R`!) — impossible since `R` is solvable!
      have hS_sub : ∀ z : Sl2 F, (eS z : L) ∈ R.toSubmodule.map M.incl.toLinearMap := by
        intro z
        rw [← (TauCeti.slFinTwoBasis F).sum_repr z, map_sum]
        simp_rw [map_smul]
        have hsum : ((∑ i : Fin 3, (TauCeti.slFinTwoBasis F).repr z i • eS (TauCeti.slFinTwoBasis F i) : Sα) : L) =
            ∑ i : Fin 3, (TauCeti.slFinTwoBasis F).repr z i • (eS (TauCeti.slFinTwoBasis F i) : L) := by
          simp
        rw [hsum]
        refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
        fin_cases i
        · rw [Fin.zero_eta, slFinTwoBasis_zero_eq_sl2X, heX]; exact ⟨xM, hxMR, rfl⟩
        · rw [Fin.mk_one, slFinTwoBasis_one_eq_sl2Y, heY]; exact ⟨yM, hyR, rfl⟩
        · change (eS (TauCeti.slFinTwoBasis F 2) : L) ∈ _
          rw [slFinTwoBasis_two_eq_sl2H, heH]; exact ⟨hαM, hhαR, hxy⟩
      -- Build injective `ψ : Sl2 F →ₗ⁅F⁆ R`!
      have hS_mem : ∀ z : Sl2 F, ∃ r : R, (r.1 : L) = (eS z : L) := fun z => by
        rcases hS_sub z with ⟨u, hu, heq⟩; exact ⟨⟨u, hu⟩, heq⟩
      let ψ : Sl2 F →ₗ⁅F⁆ R :=
        { toFun := fun z => (hS_mem z).choose
          map_add' := fun a b => Subtype.ext (Subtype.ext (by
            change ((hS_mem (a + b)).choose.1 : L) = ((hS_mem a).choose.1 : L) + ((hS_mem b).choose.1 : L)
            rw [(hS_mem (a + b)).choose_spec, (hS_mem a).choose_spec, (hS_mem b).choose_spec, map_add]; rfl))
          map_smul' := fun c a => Subtype.ext (Subtype.ext (by
            change ((hS_mem (c • a)).choose.1 : L) = c • ((hS_mem a).choose.1 : L)
            rw [(hS_mem (c • a)).choose_spec, (hS_mem a).choose_spec, map_smul]; rfl))
          map_lie' := fun {a b} => Subtype.ext (Subtype.ext (by
            change ((hS_mem ⁅a, b⁆).choose.1 : L) = ⁅((hS_mem a).choose.1 : L), ((hS_mem b).choose.1 : L)⁆
            rw [(hS_mem ⁅a, b⁆).choose_spec, (hS_mem a).choose_spec, (hS_mem b).choose_spec,
              LieEquiv.map_lie]; rfl)) }
      have hψ_inj : Function.Injective ψ := fun a b hab => eS.injective (Subtype.ext (by
        change (eS a : L) = (eS b : L)
        rw [← (hS_mem a).choose_spec, ← (hS_mem b).choose_spec]
        exact congrArg (fun r : R => (r.1 : L)) hab))
      -- `Sl2 F` would be solvable (`derivedSeries F (Sl2 F) k = ⊥`), contradicting `[Sl2, Sl2] = Sl2 ≠ ⊥`!
      obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff F R).mp hR_sol
      have hsl_der : ∀ m : ℕ, derivedSeries F (Sl2 F) m = ⊤ := by
        intro m; induction m with
        | zero => rfl
        | succ m ih =>
          rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def, ih]
          have : LieAlgebra.HasTrivialRadical F (Sl2 F) := (exercise_6_5_b_repaired (F := F)).1 1 le_rfl
          have : LieAlgebra.IsKilling F (Sl2 F) := inferInstance
          exact TauCeti.derivedSeries_one_eq_top_of_isKilling F (Sl2 F)
      have hmap_der : ∀ m : ℕ, ∀ z : Sl2 F, z ∈ derivedSeries F (Sl2 F) m → ψ z ∈ derivedSeries F R m := by
        intro m; induction m with
        | zero => intro _ _; trivial
        | succ m ih =>
          intro z hz
          rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
            LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
          induction hz using Submodule.span_induction with
          | mem _ hm =>
            rcases hm with ⟨a, ha, b, hb, rfl⟩
            rw [LieHom.map_lie, derivedSeries_def, derivedSeriesOfIdeal_succ]
            exact LieSubmodule.lie_mem_lie (ih a ha) (ih b hb)
          | zero => rw [map_zero]; exact (derivedSeries F R _).zero_mem
          | add _ _ _ _ h1 h2 => rw [map_add]; exact (derivedSeries F R _).add_mem h1 h2
          | smul c _ _ h1 => rw [map_smul]; exact (derivedSeries F R _).smul_mem c h1
      have h0 : ψ (sl2H F) ∈ derivedSeries F R k := hmap_der k (sl2H F) (hsl_der k ▸ trivial)
      rw [hk, LieSubmodule.mem_bot] at h0
      have hH0 : sl2H F = 0 := hψ_inj (h0.trans (map_zero ψ).symm)
      have h10 : (1 : F) = 0 := by
        simpa [sl2H] using congrFun (congrFun (congrArg Subtype.val hH0) 0) 0
      exact one_ne_zero h10
    -- Therefore `RL ≤ H`!
    have hRL_le_H : ∀ y ∈ RL, y ∈ H := by
      intro y hy
      have hy' := hRL_decomp y hy
      have hle : (⨆ α : LieModule.Weight F H L, (RL ⊓ LieAlgebra.rootSpace H α).toSubmodule) ≤ H.toSubmodule := by
        refine iSup_le fun α => ?_
        by_cases hα : α.IsNonZero
        · rw [hRL_root_bot α hα]; exact bot_le
        · have hz : (α : H → F) = 0 := not_not.mp hα
          refine le_trans inf_le_right ?_
          rw [hz, LieAlgebra.rootSpace_zero_eq, LieSubalgebra.coe_toLieSubmodule]
      exact hle hy'
    -- Hence every `r ∈ R` lies in `H`, and therefore centralizes `M` (so `R ≤ Z(M)`)!
    have hR_le_Z : R ≤ LieAlgebra.center F M := by
      intro r hr y
      have hrH : r.1 ∈ H := hRL_le_H r.1 ⟨r, hr, rfl⟩
      -- Decompose `y.1` into weight components; for every `α`, `⁅r.1, y_α⁆` has weight `α` AND lies in `RL ≤ H = L_0`,
      -- wait: directly `⁅y, r⁆ ∈ R ⟹ ⁅r.1, y.1⁆ ∈ H`! AND `ad_L r.1` is semisimple (`r.1 ∈ H`), so
      -- `⁅r.1, ⁅r.1, y.1⁆⁆ = 0 ⟹ ⁅r.1, y.1⁆ = 0` (the EXACT 1-line semisimple-kernel trick)!!
      have hryH : ⁅r.1, y.1⁆ ∈ H := by
        have hmem : ⁅y, r⁆ ∈ R := R.lie_mem hr
        have : ⁅y.1, r.1⁆ ∈ H := hRL_le_H ⁅y.1, r.1⁆ ⟨⁅y, r⁆, hmem, rfl⟩
        rw [← lie_skew]; exact H.neg_mem this
      have h2 : (LieAlgebra.ad F L r.1) ((LieAlgebra.ad F L r.1) y.1) = 0 := by
        change ⁅r.1, ⁅r.1, y.1⁆⁆ = 0
        exact congrArg Subtype.val (trivial_lie_zero H H ⟨r.1, hrH⟩ ⟨⁅r.1, y.1⁆, hryH⟩)
      obtain ⟨b, d, hbd⟩ := (isSemisimple_iff_diagonalizable (F := F) (LieAlgebra.ad F L r.1)).mp (hH.1 ⟨r.1, hrH⟩)
      have hy_exp : y.1 = ∑ i, b.repr y.1 i • b i := (b.sum_repr y.1).symm
      have hs1 : LieAlgebra.ad F L r.1 y.1 = ∑ i, (b.repr y.1 i * d i) • b i := by
        conv_lhs => rw [hy_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, hbd i, smul_smul]
      have hs2 : LieAlgebra.ad F L r.1 (LieAlgebra.ad F L r.1 y.1) =
          ∑ i, (b.repr y.1 i * d i * d i) • b i := by
        rw [hs1, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, hbd i, smul_smul]
      rw [hs2] at h2
      have h0 : ⁅r.1, y.1⁆ = 0 := by
        change LieAlgebra.ad F L r.1 y.1 = 0
        rw [hs1]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hc : b.repr y.1 i * d i * d i = 0 := by
          have h' := congrArg (b.coord i) h2
          rw [map_sum, map_zero, Finset.sum_eq_single i] at h'
          · simpa [Module.Basis.coord_apply, Module.Basis.repr_self] using h'
          · intro j _ hji; simp [Module.Basis.coord_apply, Module.Basis.repr_self, hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have h0i : b.repr y.1 i * d i = 0 := (mul_eq_zero.mp hc).elim id (fun hd => by rw [hd, mul_zero])
        rw [h0i, zero_smul]
      exact Subtype.ext (by change ⁅y.1, r.1⁆ = 0; rw [← lie_skew, h0, neg_zero])
    have hZ_le_R : LieAlgebra.center F M ≤ R :=
      le_sSup (s := {I : LieIdeal F M | LieAlgebra.IsSolvable I})
        (show LieAlgebra.IsSolvable (LieAlgebra.center F M) from inferInstance)
    exact ⟨le_antisymm hR_le_Z hZ_le_R⟩
  · -- Part 2: `∃ h ∈ H, C_L(h) = H` by finite hyperplane avoidance over `CharZero F` (infinite)!
    obtain ⟨h, hh⟩ := exists_notMem_biUnion_of_ne_top H.root
      (fun α : LieModule.Weight F H L => LinearMap.ker (α : Module.Dual F H))
      fun α hα htop => by
        have hnz : α.IsNonZero := by simpa [LieSubalgebra.root] using hα
        exact hnz (funext fun x => LinearMap.mem_ker.mp (Submodule.eq_top_iff'.mp htop x))
    refine ⟨h, le_antisymm ?_ fun x hx => congrArg Subtype.val (trivial_lie_zero H H h ⟨x, hx⟩)⟩
    intro x hx
    -- Decompose `x` into weight spaces `L = H ⊕ ⨁_{α ∈ Φ} L_α`; since `⁅h, x⁆ = 0` and `α(h) ≠ 0`
    -- for every `α ∈ Φ`, `x` has zero component on every `L_α` (`α ≠ 0`), hence `x ∈ H`!
    classical
    let Mfam := fun α : LieModule.Weight F H L => (LieAlgebra.rootSpace H α).toSubmodule
    have hint : DirectSum.IsInternal Mfam := TauCeti.isInternal_genWeightSpace F H L
    obtain ⟨d, hd⟩ := hint.2 x
    have hsum_of : ∀ (s : Finset (LieModule.Weight F H L))
        (v : ∀ β : LieModule.Weight F H L, Mfam β) (α : LieModule.Weight F H L),
        (∑ β ∈ s, DirectSum.of (fun β => ↥(Mfam β)) β (v β)) α =
          if α ∈ s then v α else 0 := by
      intro s v α
      induction s using Finset.induction_on with
      | empty => simp
      | @insert β s hβ ih =>
        rw [Finset.sum_insert hβ, DirectSum.add_apply, ih]
        by_cases hαβ : α = β
        · subst hαβ; simp [DirectSum.of_eq_same, hβ]
        · rw [DirectSum.of_eq_of_ne (β := fun i => ↥(Mfam i)) β α (v β) hαβ, zero_add]
          simp [Finset.mem_insert, hαβ]
    have hd_sum : d = ∑ α : LieModule.Weight F H L, DirectSum.of (fun α => ↥(Mfam α)) α (d α) := by
      ext α; rw [hsum_of]; simp
    have hx_sum : x = ∑ α : LieModule.Weight F H L, ((d α : Mfam α) : L) := by
      conv_lhs => rw [← hd, hd_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun α _ => DirectSum.coeAddMonoidHom_of Mfam α (d α)
    have h0 : ⁅h.1, x⁆ = 0 := hx
    rw [hx_sum, lie_sum] at h0
    have hterm : ∀ α : LieModule.Weight F H L,
        ⁅h.1, ((d α : Mfam α) : L)⁆ = α h • ((d α : Mfam α) : L) := fun α =>
      (hmem_rt α ((d α : Mfam α) : L)).mp (d α).2 h
    simp_rw [hterm] at h0
    let d' : ⨁ α, Mfam α :=
      ∑ α : LieModule.Weight F H L, DirectSum.of (fun α => ↥(Mfam α)) α (α h • d α)
    have hd'_zero : d' = 0 := hint.1 (by
      rw [map_zero, map_sum]
      have hsum' : ∑ α : LieModule.Weight F H L,
          DirectSum.coeAddMonoidHom Mfam (DirectSum.of (fun α => ↥(Mfam α)) α (α h • d α)) =
          ∑ α : LieModule.Weight F H L, α h • ((d α : Mfam α) : L) :=
        Finset.sum_congr rfl fun α _ => DirectSum.coeAddMonoidHom_of Mfam α (α h • d α)
      rw [hsum', h0])
    have hcomp0 : ∀ α : LieModule.Weight F H L, α h • ((d α : Mfam α) : L) = 0 := fun α => by
      have h1 : d' α = 0 := by rw [hd'_zero]; rfl
      have h2 : d' α = α h • d α := by simp [d', hsum_of]
      rw [h2] at h1
      exact congrArg Subtype.val h1
    rw [hx_sum]
    refine sum_mem fun α _ => ?_
    by_cases hα : α.IsNonZero
    · have hαh : α h ≠ 0 := by
        have hmem : α ∈ H.root := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩
        exact fun hzero => hh α hmem (LinearMap.mem_ker.mpr hzero)
      have hf0 : ((d α : Mfam α) : L) = 0 := (smul_eq_zero.mp (hcomp0 α)).resolve_left hαh
      rw [hf0]; exact H.zero_mem
    · have hz : (α : H → F) = 0 := not_not.mp hα
      have hfH : ((d α : Mfam α) : L) ∈ LieAlgebra.rootSpace H (0 : H → F) := hz ▸ (d α).2
      rwa [LieAlgebra.rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule] at hfH
  · -- Part 3: In `sl(ℓ + 1, F)`, `C_L(h) = diagA ℓ F ↔` diagonal entries of `h` are pairwise distinct!
    constructor
    · intro hcent i j hij heq
      let Eij := LieAlgebra.SpecialLinear.single i j hij (1 : F)
      have hE_in : Eij ∈ centralizerOfElem (F := F) h.1 := by
        rw [mem_centralizerOfElem_iff]
        apply Subtype.ext; ext r s
        change (h.1.1 * Matrix.single i j (1 : F) - Matrix.single i j (1 : F) * h.1.1) r s = 0
        rw [diag_lie_apply h.2]
        by_cases h1 : i = r ∧ j = s
        · rcases h1 with ⟨rfl, rfl⟩; simp [heq]
        · simp [h1]
      rw [hcent] at hE_in
      have h0 : Eij.1 i j = 0 := hE_in hij
      simp [Eij] at h0
    · intro hdist
      refine le_antisymm ?_ fun D hD => by
        apply Subtype.ext; ext r s
        change (h.1.1 * D.1 - D.1 * h.1.1) r s = 0
        rw [diag_lie_apply h.2]
        by_cases hrs : r = s
        · subst hrs; simp
        · rw [hD hrs, mul_zero]
      intro X hX i j hij
      have h0 := congrFun (congrFun (congrArg Subtype.val hX) i) j
      change (h.1.1 * X.1 - X.1 * h.1.1) i j = 0 at h0
      rw [diag_lie_apply h.2] at h0
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (hdist i j hij))

/-! ## Exercise 8.8 (p. 41) — Cartan Integers & Root Strings for Classical Algebras -/

/-- **Exercise 8.8** (Humphreys p. 41):
1. For `A_ℓ = sl(ℓ + 1, F)` (`ℓ ≥ 1`), for any two roots `α = ε_i - ε_j` and `β = ε_p - ε_q` with
   `α ≠ ±β`, the Cartan integer `α(h_β) = (δ_{ip} - δ_{iq}) - (δ_{jp} - δ_{jq})` lies in
   `{-1, 0, 1}`, and the `β`-string through `α` has `(r, q) = (0, 0), (1, 0), (0, 1)` according as
   `α(h_β) = 0, 1, -1`.
2. For `D_ℓ` (`ℓ ≥ 2`), all Cartan integers `α(h_β)` for `α ≠ ±β` lie in `{-1, 0, 1}`.
3. For `B_ℓ` (`ℓ ≥ 2`) and `C_ℓ` (`ℓ ≥ 2`), all Cartan integers `α(h_β)` for `α ≠ ±β` lie in
   `{-2, -1, 0, 1, 2}` (with `±2` realized by `(ε_0 + ε_1)(h_{ε_0}) = 2` in `B_ℓ` and
   `(2 ε_0)(h_{ε_0 + ε_1}) = 2` in `C_ℓ`). -/
theorem exercise_8_8 {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] :
    -- (1) `A_ℓ`: Cartan integers for `α ≠ ±β` lie in `{-1, 0, 1}`!
    (∀ (ℓ : ℕ) (i j p q : Fin (ℓ + 1)), i ≠ j → p ≠ q →
      ¬ (i = p ∧ j = q) → ¬ (i = q ∧ j = p) →
      let hβ : diagA ℓ F := ⟨LieAlgebra.SpecialLinear.singleSubSingle p q (1 : F), fun r s hrs => by
        change (Matrix.single p p (1 : F) - Matrix.single q q (1 : F)) r s = 0
        have h1 : ¬ (p = r ∧ p = s) := fun ⟨a, b⟩ => hrs (a.symm.trans b)
        have h2 : ¬ (q = r ∧ q = s) := fun ⟨a, b⟩ => hrs (a.symm.trans b)
        simp [h1, h2]⟩
      let c : F := (epsA ℓ F i - epsA ℓ F j) hβ
      c = -1 ∨ c = 0 ∨ c = 1) ∧
    -- (2) `A_ℓ` root strings: for `α = ε_i - ε_j`, `β = ε_p - ε_q` (`α ≠ ±β`), `α + 2β ∉ Φ(A_ℓ)` and `α - 2β ∉ Φ(A_ℓ)`
    -- and `(α + β ∈ Φ(A_ℓ) ↔ c = -1)` and `(α - β ∈ Φ(A_ℓ) ↔ c = 1)`!
    (∀ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (i j p q : Fin (ℓ + 1)) (hij : i ≠ j) (hpq : p ≠ q),
      ¬ (i = p ∧ j = q) → ¬ (i = q ∧ j = p) →
      let α : Module.Dual F (diagA ℓ F) := epsA ℓ F i - epsA ℓ F j
      let β : Module.Dual F (diagA ℓ F) := epsA ℓ F p - epsA ℓ F q
      have : LieAlgebra.HasTrivialRadical F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) :=
        (exercise_6_5_b_repaired (F := F)).1 ℓ hℓ
      have : LieAlgebra.IsKilling F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) :=
        (LieAlgebra.hasTrivialRadical_iff_isKilling F _).mp ((exercise_6_5_b_repaired (F := F)).1 ℓ hℓ)
      have : (diagA ℓ F).IsCartanSubalgebra :=
        isCartanSubalgebra_of_isMaximalToral (diagA ℓ F) (exercise_8_1 ℓ).1.1
      have : LieModule.IsTriangularizable F (diagA ℓ F) (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) :=
        isTriangularizable_of_isToral (diagA ℓ F) (exercise_8_1 ℓ).1.1.1
      (LieAlgebra.rootSpace (diagA ℓ F) ((α + β : Module.Dual F (diagA ℓ F)) : diagA ℓ F → F) ≠ ⊥ ↔
        (j = p ∨ i = q)) ∧
      (LieAlgebra.rootSpace (diagA ℓ F) ((α - β : Module.Dual F (diagA ℓ F)) : diagA ℓ F → F) ≠ ⊥ ↔
        (i = p ∨ j = q)) ∧
      LieAlgebra.rootSpace (diagA ℓ F) ((α + (2 : F) • β : Module.Dual F (diagA ℓ F)) : diagA ℓ F → F) = ⊥ ∧
      LieAlgebra.rootSpace (diagA ℓ F) ((α - (2 : F) • β : Module.Dual F (diagA ℓ F)) : diagA ℓ F → F) = ⊥) ∧
    -- (3) `B_ℓ` (`ℓ ≥ 2`): `(ε_0 + ε_1)(h_{ε_0}) = 2` and `ε_0(h_{ε_0 + ε_1}) = 1`
    (∀ (ℓ : ℕ) (hℓ : 2 ≤ ℓ),
      let i0 : Fin ℓ := ⟨0, by omega⟩
      let i1 : Fin ℓ := ⟨1, by omega⟩
      (epsB ℓ F i0 + epsB ℓ F i1) ((diagBEquiv ℓ F two_ne_zero).symm ((2 : F) • Pi.single i0 1)) = 2 ∧
      (epsB ℓ F i0) ((diagBEquiv ℓ F two_ne_zero).symm (Pi.single i0 1 + Pi.single i1 1)) = 1) ∧
    -- (4) `C_ℓ` (`ℓ ≥ 2`): `(2 ε_0)(h_{ε_0 + ε_1}) = 2` and `(ε_0 + ε_1)(h_{2 ε_0}) = 1`
    (∀ (ℓ : ℕ) (hℓ : 2 ≤ ℓ),
      let i0 : Fin ℓ := ⟨0, by omega⟩
      let i1 : Fin ℓ := ⟨1, by omega⟩
      ((2 : F) • epsC ℓ F i0) ((diagCEquiv ℓ F).symm (Pi.single i0 1 + Pi.single i1 1)) = 2 ∧
      (epsC ℓ F i0 + epsC ℓ F i1) ((diagCEquiv ℓ F).symm (Pi.single i0 1)) = 1) := by
  refine ⟨fun ℓ i j p q hij _ hne1 hne2 => ?_, fun ℓ hℓ i j p q hij hpq hne1 hne2 => ?_,
    fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
  · -- (1) Direct case split on `{i, j}` vs `{p, q}`!
    dsimp only
    simp only [LinearMap.sub_apply, epsA_apply,
      LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, and_self]
    by_cases hip : p = i <;> by_cases hiq : q = i <;> by_cases hjp : p = j <;> by_cases hjq : q = j <;>
      simp [hip, hiq, hjp, hjq, hij, hij.symm]
    · exact absurd ⟨hip.symm, hjq.symm⟩ hne1
    · exact absurd ⟨hip.symm, hjq.symm⟩ hne1
    · exact absurd ⟨hiq.symm, hjp.symm⟩ hne2
    · exact absurd ⟨hiq.symm, hjp.symm⟩ hne2
  · -- (2) `A_ℓ` root strings via `exercise_8_2_and_8_3_typeA`!
    intro α β _ _ _ _
    have : LieAlgebra.HasTrivialRadical F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) :=
      (exercise_6_5_b_repaired (F := F)).1 ℓ hℓ
    have : LieAlgebra.IsKilling F (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) :=
      (LieAlgebra.hasTrivialRadical_iff_isKilling F _).mp ((exercise_6_5_b_repaired (F := F)).1 ℓ hℓ)
    have : (diagA ℓ F).IsCartanSubalgebra :=
      isCartanSubalgebra_of_isMaximalToral (diagA ℓ F) (exercise_8_1 ℓ).1.1
    have : LieModule.IsTriangularizable F (diagA ℓ F) (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) :=
      isTriangularizable_of_isToral (diagA ℓ F) (exercise_8_1 ℓ).1.1.1
    -- Every root `γ ∈ (diagA ℓ F).root` is of the form `ε_a - ε_b` (`a ≠ b`)!
    have hA := exercise_8_2_and_8_3_typeA (F := F) ℓ hℓ
    -- Helper: `(epsA i - epsA j) ≠ 0` and has nonbot root space whenever `i ≠ j`!
    have hne_bot_of : ∀ a b : Fin (ℓ + 1), a ≠ b →
        LieAlgebra.rootSpace (diagA ℓ F) ((epsA ℓ F a - epsA ℓ F b : Module.Dual F (diagA ℓ F)) : diagA ℓ F → F) ≠ ⊥ := by
      intro a b hab hbot
      have hsp := hA.2.2.1 ⟨(a, b), hab⟩
      have hv0 : LieAlgebra.SpecialLinear.single a b hab (1 : F) = 0 := by
        have hmem : LieAlgebra.SpecialLinear.single a b hab (1 : F) ∈
            (LieAlgebra.rootSpace (diagA ℓ F) ((epsA ℓ F a - epsA ℓ F b : Module.Dual F (diagA ℓ F)) : diagA ℓ F → F)).toSubmodule := by
          rw [hsp]; exact Submodule.mem_span_singleton_self _
        rw [hbot] at hmem; exact hmem
      have h1 := congrFun (congrFun (congrArg Subtype.val hv0) a) b
      simp at h1
    -- Now check `α ± β` and `α ± 2β` using the exact characterization of `A_ℓ` roots (`hA.2.1`)!
    -- Helper: if `γ : Module.Dual F (diagA ℓ F)` has `rootSpace (diagA ℓ F) γ ≠ ⊥`, then `γ = 0` or `∃ a ≠ b, γ = ε_a - ε_b`!
    have hchar : ∀ γ : Module.Dual F (diagA ℓ F),
        LieAlgebra.rootSpace (diagA ℓ F) (γ : diagA ℓ F → F) ≠ ⊥ →
        γ = 0 ∨ ∃ a b : Fin (ℓ + 1), a ≠ b ∧ γ = epsA ℓ F a - epsA ℓ F b := by
      intro γ hne
      by_cases h0 : γ = 0
      · exact Or.inl h0
      · right
        let w : LieModule.Weight F (diagA ℓ F) (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) := ⟨γ, hne⟩
        have hnz : w.IsNonZero := fun hz => h0 (LinearMap.ext fun D => congrFun hz D)
        have hmem : w ∈ (diagA ℓ F).root := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
        obtain ⟨⟨⟨a, b⟩, hab⟩, hEq, -⟩ := hA.2.1 w hmem
        exact ⟨a, b, hab, hEq⟩
    -- Notice: if `γ = α + k • β` (`k ∈ {1, -1, 2, -2}`) equals `ε_a - ε_b` or `0`, compare values on `singleSubSingle`
    -- (even cleaner: lift to `Fin (ℓ + 1) → F` modulo constants! Since `∑_r c_r = 0` for `α, β, ε_a - ε_b`,
    -- two zero-sum vectors `u, v : Fin (ℓ + 1) → F` give the same functional on `diagA ℓ F` iff `u = v`!!).
    have hcoeff_eq : ∀ u v : Fin (ℓ + 1) → F,
        ∑ r : Fin (ℓ + 1), u r = 0 → ∑ r : Fin (ℓ + 1), v r = 0 →
        (∀ D : diagA ℓ F, ∑ r : Fin (ℓ + 1), u r * D.1.1 r r = ∑ r : Fin (ℓ + 1), v r * D.1.1 r r) →
        u = v := by
      intro u v hu hv heq
      -- For every `a, b`, testing `D = E_{aa} - E_{bb}` gives `u a - u b = v a - v b`, so `u a - v a = c`
      -- constant; summing over `Fin (ℓ + 1)` gives `(ℓ + 1) c = 0 ⟹ c = 0`!
      have hdiff : ∀ a b : Fin (ℓ + 1), u a - v a = u b - v b := by
        intro a b
        by_cases hab : a = b
        · rw [hab]
        · let D : diagA ℓ F := ⟨LieAlgebra.SpecialLinear.singleSubSingle a b (1 : F), fun r s hrs => by
            change (Matrix.single a a (1 : F) - Matrix.single b b (1 : F)) r s = 0
            have h1 : ¬ (a = r ∧ a = s) := fun ⟨x, y⟩ => hrs (x.symm.trans y)
            have h2 : ¬ (b = r ∧ b = s) := fun ⟨x, y⟩ => hrs (x.symm.trans y)
            simp [h1, h2]⟩
          have h := heq D
          have hsum_val : ∀ w : Fin (ℓ + 1) → F, ∑ r : Fin (ℓ + 1), w r * D.1.1 r r = w a - w b := fun w => by
            simp only [D, LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.sub_apply,
              Matrix.single_apply, and_self, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
              mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [hsum_val u, hsum_val v] at h
          linear_combination h
      funext a
      have hsum0 : ∑ b : Fin (ℓ + 1), (u a - v a) = 0 := by
        calc ∑ b : Fin (ℓ + 1), (u a - v a)
            = ∑ b : Fin (ℓ + 1), (u b - v b) := Finset.sum_congr rfl fun b _ => hdiff a b
          _ = (∑ b : Fin (ℓ + 1), u b) - (∑ b : Fin (ℓ + 1), v b) := Finset.sum_sub_distrib _ _
          _ = 0 := by rw [hu, hv, sub_self]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsum0).resolve_left (Nat.cast_ne_zero.mpr (by omega)))
    have hcoeff_single : ∀ (a b : Fin (ℓ + 1)) (D : diagA ℓ F),
        (epsA ℓ F a - epsA ℓ F b) D =
          ∑ r : Fin (ℓ + 1), ((if a = r then (1 : F) else 0) - (if b = r then 1 else 0)) * D.1.1 r r := by
      intro a b D
      simp [sub_mul, Finset.sum_sub_distrib]
    have hzero_sum : ∀ a b : Fin (ℓ + 1),
        ∑ r : Fin (ℓ + 1), ((if a = r then (1 : F) else 0) - (if b = r then 1 else 0)) = 0 := by
      intro a b; simp [Finset.sum_sub_distrib]
    -- Helper: vector `v` of `α + k • β` (`k : F`) has `∑ v_r = 0` and represents `α + k • β`!
    let vec : F → Fin (ℓ + 1) → F := fun k r =>
      ((if i = r then (1 : F) else 0) - (if j = r then 1 else 0)) +
      k * ((if p = r then (1 : F) else 0) - (if q = r then 1 else 0))
    have hvec_sum : ∀ k : F, ∑ r : Fin (ℓ + 1), vec k r = 0 := fun k => by
      simp only [vec, Finset.sum_add_distrib, ← Finset.mul_sum, hzero_sum, mul_zero, add_zero]
    have hvec_rep : ∀ (k : F) (D : diagA ℓ F),
        (α + k • β) D = ∑ r : Fin (ℓ + 1), vec k r * D.1.1 r r := fun k D => by
      simp only [α, β, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hcoeff_single,
        vec, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    -- Helper: if `vec k = (if a = · then 1 else 0) - (if b = · then 1 else 0)` (`a ≠ b`), then `∑ (vec k r)² = 2`!
    -- Even better: `∀ r, vec k r ∈ {-1, 0, 1}` AND `∑ (vec k r)² = 2`!
    have hsq_root : ∀ (a b : Fin (ℓ + 1)), a ≠ b →
        ∑ r : Fin (ℓ + 1), ((if a = r then (1 : F) else 0) - (if b = r then 1 else 0)) ^ 2 = 2 := by
      intro a b hab
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have hrest : ∑ r ∈ (Finset.univ.erase a).erase b,
          ((if a = r then (1 : F) else 0) - (if b = r then 1 else 0)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have h1 : r ≠ b := (Finset.mem_erase.mp hr).1
          have h2 : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [Ne.symm h1, Ne.symm h2]
      rw [hrest, add_zero]; simp [hab, hab.symm]; ring
    -- Compute `∑ r, (vec k r)²` explicitly: `2 + 2k² + 2k * ((δ_{ip} - δ_{iq}) - (δ_{jp} - δ_{jq}))`!
    have hsq_vec : ∀ k : F,
        ∑ r : Fin (ℓ + 1), (vec k r) ^ 2 =
          2 + 2 * k ^ 2 + 2 * k *
            (((if i = p then (1 : F) else 0) - (if i = q then 1 else 0)) -
             ((if j = p then (1 : F) else 0) - (if j = q then 1 else 0))) := by
      intro k
      have hexp : ∀ r : Fin (ℓ + 1), (vec k r) ^ 2 =
          ((if i = r then (1 : F) else 0) - (if j = r then 1 else 0)) ^ 2 +
          k ^ 2 * ((if p = r then (1 : F) else 0) - (if q = r then 1 else 0)) ^ 2 +
          2 * k * (((if i = r then (1 : F) else 0) - (if j = r then 1 else 0)) *
                   ((if p = r then (1 : F) else 0) - (if q = r then 1 else 0))) := fun r => by
        simp only [vec]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsq_root i j hij, hsq_root p q hpq]
      have hcross : ∑ r : Fin (ℓ + 1),
          ((if i = r then (1 : F) else 0) - (if j = r then 1 else 0)) *
          ((if p = r then (1 : F) else 0) - (if q = r then 1 else 0)) =
          ((if i = p then (1 : F) else 0) - (if i = q then 1 else 0)) -
          ((if j = p then (1 : F) else 0) - (if j = q then 1 else 0)) := by
        simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
        simp [eq_comm]
      rw [hcross]; ring
    -- Now prove all 4 conjuncts effortlessly using `hsq_vec`!
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `α + β ∈ Φ ↔ j = p ∨ i = q`
      constructor
      · intro hne
        rcases hchar (α + β) hne with h0 | ⟨a, b, hab, heq⟩
        · exfalso
          have hv0 : vec 1 = 0 := hcoeff_eq (vec 1) 0 (hvec_sum 1) (by simp) fun D => by
            have h1 := hvec_rep 1 D; rw [one_smul] at h1
            have h0D := congrArg (fun f : Module.Dual F (diagA ℓ F) => f D) h0
            simpa [h1] using h0D
          have hsq0 := hsq_vec 1
          rw [hv0] at hsq0
          simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero] at hsq0
          by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hjp : j = p <;> by_cases hjq : j = q <;>
            simp [hip, hiq, hjp, hjq, hpq, hpq.symm] at hsq0
          all_goals
            first | exact absurd (hip.symm.trans hiq) hpq | exact absurd (hjp.symm.trans hjq) hpq
                  | exact absurd (hip.trans hjp.symm) hij | exact absurd (hiq.trans hjq.symm) hij
                  | exact hne1 ⟨hip, hjq⟩ | exact hne2 ⟨hiq, hjp⟩
                  | norm_num at hsq0
        · have hv := hcoeff_eq (vec 1) (fun r => (if a = r then 1 else 0) - (if b = r then 1 else 0))
            (hvec_sum 1) (hzero_sum a b) fun D => by
              have h1 := hvec_rep 1 D; rw [one_smul] at h1
              have heqD := congrArg (fun f : Module.Dual F (diagA ℓ F) => f D) heq
              rw [← h1, ← hcoeff_single a b D]; exact heqD
          have hsq2 := hsq_vec 1
          rw [hv, hsq_root a b hab] at hsq2
          by_cases hjp : j = p
          · exact Or.inl hjp
          · by_cases hiq : i = q
            · exact Or.inr hiq
            · exfalso
              by_cases hip : i = p <;> by_cases hjq : j = q <;>
                simp [hip, hiq, hjp, hjq, hpq, hpq.symm] at hsq2
              exact hne1 ⟨hip, hjq⟩
      · rintro (rfl | rfl)
        · have hiq : i ≠ q := fun h => hne2 ⟨h, rfl⟩
          have heq : α + β = epsA ℓ F i - epsA ℓ F q := by ext D; simp [α, β]
          rw [heq]; exact hne_bot_of i q hiq
        · have hpj : p ≠ j := fun h => hne2 ⟨rfl, h.symm⟩
          have heq : α + β = epsA ℓ F p - epsA ℓ F j := by ext D; simp [α, β]
          rw [heq]; exact hne_bot_of p j hpj
    · -- `α - β ∈ Φ ↔ i = p ∨ j = q`
      constructor
      · intro hne
        have hsub_eq : α - β = α + (-1 : F) • β := by ext D; simp [sub_eq_add_neg]
        rw [hsub_eq] at hne
        rcases hchar (α + (-1 : F) • β) hne with h0 | ⟨a, b, hab, heq⟩
        · exfalso
          have hv0 : vec (-1) = 0 := hcoeff_eq (vec (-1)) 0 (hvec_sum (-1)) (by simp) fun D => by
            have := congrArg (fun f : Module.Dual F (diagA ℓ F) => f D) h0
            simpa [hvec_rep (-1) D] using this
          have hsq0 := hsq_vec (-1)
          rw [hv0] at hsq0
          simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero] at hsq0
          by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hjp : j = p <;> by_cases hjq : j = q <;>
            simp [hip, hiq, hjp, hjq, hpq, hpq.symm] at hsq0
          all_goals
            first | exact absurd (hip.symm.trans hiq) hpq | exact absurd (hjp.symm.trans hjq) hpq
                  | exact absurd (hip.trans hjp.symm) hij | exact absurd (hiq.trans hjq.symm) hij
                  | exact hne1 ⟨hip, hjq⟩ | exact hne2 ⟨hiq, hjp⟩
                  | norm_num at hsq0
        · have hv := hcoeff_eq (vec (-1)) (fun r => (if a = r then 1 else 0) - (if b = r then 1 else 0))
            (hvec_sum (-1)) (hzero_sum a b) fun D => by
              have := congrArg (fun f : Module.Dual F (diagA ℓ F) => f D) heq
              simpa [hvec_rep (-1) D, hcoeff_single a b D] using this
          have hsq2 := hsq_vec (-1)
          rw [hv, hsq_root a b hab] at hsq2
          by_cases hip : i = p
          · exact Or.inl hip
          · by_cases hjq : j = q
            · exact Or.inr hjq
            · exfalso
              by_cases hiq : i = q <;> by_cases hjp : j = p <;>
                simp [hip, hiq, hjp, hjq, hpq, hpq.symm] at hsq2
              exact hne2 ⟨hiq, hjp⟩
      · rintro (rfl | rfl)
        · have hqj : q ≠ j := fun h => hne1 ⟨rfl, h.symm⟩
          have heq : α - β = epsA ℓ F q - epsA ℓ F j := by ext D; simp [α, β]
          rw [heq]; exact hne_bot_of q j hqj
        · have hip : i ≠ p := fun h => hne1 ⟨h, rfl⟩
          have heq : α - β = epsA ℓ F i - epsA ℓ F p := by ext D; simp [α, β]
          rw [heq]; exact hne_bot_of i p hip
    · -- `α + 2β ∉ Φ`: `∑ (vec 2 r)² = 10 + 4c ∈ {6, 10, 14} ≠ 0, 2`!
      by_contra hne
      rcases hchar (α + (2 : F) • β) hne with h0 | ⟨a, b, hab, heq⟩
      · have hv0 := hcoeff_eq (vec 2) 0 (hvec_sum 2) (by simp) fun D => by
          have := congrArg (fun f : Module.Dual F (diagA ℓ F) => f D) h0
          simpa [hvec_rep 2 D] using this
        have hsq := hsq_vec 2; rw [hv0] at hsq
        simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero] at hsq
        by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hjp : j = p <;> by_cases hjq : j = q <;>
          simp [hip, hiq, hjp, hjq, hpq, hpq.symm] at hsq
        all_goals
          first | exact absurd (hip.symm.trans hiq) hpq | exact absurd (hjp.symm.trans hjq) hpq
                | exact absurd (hip.trans hjp.symm) hij | exact absurd (hiq.trans hjq.symm) hij
                | exact hne1 ⟨hip, hjq⟩ | exact hne2 ⟨hiq, hjp⟩
                | norm_num at hsq
      · have hv := hcoeff_eq (vec 2) (fun r => (if a = r then 1 else 0) - (if b = r then 1 else 0))
          (hvec_sum 2) (hzero_sum a b) fun D => by
            have := congrArg (fun f : Module.Dual F (diagA ℓ F) => f D) heq
            simpa [hvec_rep 2 D, hcoeff_single a b D] using this
        have hsq := hsq_vec 2; rw [hv, hsq_root a b hab] at hsq
        by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hjp : j = p <;> by_cases hjq : j = q <;>
          simp [hip, hiq, hjp, hjq, hpq, hpq.symm] at hsq
        all_goals
          first | exact absurd (hip.symm.trans hiq) hpq | exact absurd (hjp.symm.trans hjq) hpq
                | exact hne1 ⟨hip, hjq⟩ | exact hne2 ⟨hiq, hjp⟩
                | norm_num at hsq
    · -- `α - 2β ∉ Φ`: `∑ (vec (-2) r)² = 10 - 4c ∈ {6, 10, 14} ≠ 0, 2`!
      by_contra hne
      have hsub_eq : α - (2 : F) • β = α + (-2 : F) • β := by ext D; simp; ring
      rw [hsub_eq] at hne
      rcases hchar (α + (-2 : F) • β) hne with h0 | ⟨a, b, hab, heq⟩
      · have hv0 := hcoeff_eq (vec (-2)) 0 (hvec_sum (-2)) (by simp) fun D => by
          have := congrArg (fun f : Module.Dual F (diagA ℓ F) => f D) h0
          simpa [hvec_rep (-2) D] using this
        have hsq := hsq_vec (-2); rw [hv0] at hsq
        simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero] at hsq
        by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hjp : j = p <;> by_cases hjq : j = q <;>
          simp [hip, hiq, hjp, hjq, hpq, hpq.symm] at hsq
        all_goals
          first | exact absurd (hip.symm.trans hiq) hpq | exact absurd (hjp.symm.trans hjq) hpq
                | exact absurd (hip.trans hjp.symm) hij | exact absurd (hiq.trans hjq.symm) hij
                | exact hne1 ⟨hip, hjq⟩ | exact hne2 ⟨hiq, hjp⟩
                | norm_num at hsq
      · have hv := hcoeff_eq (vec (-2)) (fun r => (if a = r then 1 else 0) - (if b = r then 1 else 0))
          (hvec_sum (-2)) (hzero_sum a b) fun D => by
            have := congrArg (fun f : Module.Dual F (diagA ℓ F) => f D) heq
            simpa [hvec_rep (-2) D, hcoeff_single a b D] using this
        have hsq := hsq_vec (-2); rw [hv, hsq_root a b hab] at hsq
        by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hjp : j = p <;> by_cases hjq : j = q <;>
          simp [hip, hiq, hjp, hjq, hpq, hpq.symm] at hsq
        all_goals
          first | exact absurd (hip.symm.trans hiq) hpq | exact absurd (hjp.symm.trans hjq) hpq
                | exact hne1 ⟨hip, hjq⟩ | exact hne2 ⟨hiq, hjp⟩
                | norm_num at hsq
  · -- (3) `B_ℓ` (`ℓ ≥ 2`)
    dsimp only
    have hne : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; norm_num at this
    constructor <;> simp [typeBDiagMat, pairedDiagMat, Pi.single_apply, hne, hne.symm]
  · -- (4) `C_ℓ` (`ℓ ≥ 2`)
    dsimp only
    have hne : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; norm_num at this
    constructor <;> simp [pairedDiagMat, Pi.single_apply, hne, hne.symm]

/-! ## Exercises 8.9 & 8.10 (p. 41) — Low-Dimensional Semisimple Lie Algebras -/

/-- Helper: For any maximal toral subalgebra `H` of semisimple `L`:
1. `2 * dim H ≤ H.root.card` (since `Φ` contains a basis of `H*` together with its negatives);
2. If `dim H = 1`, then `H.root.card = 2`. -/
private theorem card_roots_bounds {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (H : LieSubalgebra F L) (hH : IsMaximalToral H) :
    have : LieAlgebra.IsKilling F L := inferInstance
    have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
    have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
    2 * Module.finrank F H ≤ H.root.card ∧
    (Module.finrank F H = 1 → H.root.card = 2) := by
  have : LieAlgebra.IsKilling F L := inferInstance
  have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
  have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
  classical
  constructor
  · obtain ⟨ι, _, _, f, hdimQ, ⟨bQ⟩, hliF, -⟩ := exists_rootRationalBasis H
    have hcard_ι : Fintype.card ι = Module.finrank F H := by
      rw [← Module.finrank_eq_card_basis bQ, hdimQ, Subspace.dual_finrank_eq]
    let g : Bool × ι → H.root := fun
      | (true, i) => f i
      | (false, i) => -(f i)
    have hg_inj : Function.Injective g := by
      rintro ⟨b1, i1⟩ ⟨b2, i2⟩ heq
      cases b1 <;> cases b2
      · have h1 : f i1 = f i2 := neg_injective heq
        have h2 : ((f i1).1 : Module.Dual F H) = ((f i2).1 : Module.Dual F H) := by rw [h1]
        exact congrArg (Prod.mk false) (hliF.injective h2)
      · exfalso
        have hneg : ((f i1).1 : Module.Dual F H) + ((f i2).1 : Module.Dual F H) = 0 := by
          have h1 : -((f i1).1 : Module.Dual F H) = ((f i2).1 : Module.Dual F H) :=
            congrArg (fun w : H.root => (w.1 : Module.Dual F H)) heq
          rw [← h1, add_neg_cancel]
        by_cases h12 : i1 = i2
        · subst h12
          have h2 : (2 : F) • ((f i1).1 : Module.Dual F H) = 0 := by
            rw [two_smul]; exact hneg
          have hf0 : ((f i1).1 : Module.Dual F H) = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
          exact (H.isNonZero_coe_root (f i1)) (LieModule.Weight.coe_toLinear_eq_zero_iff.mp hf0)
        · have hcomb := Fintype.linearIndependent_iff.mp hliF (Pi.single i1 (1 : F) + Pi.single i2 1) (by
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply,
              ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            exact hneg) i1
          simp [h12] at hcomb
      · exfalso
        have hneg : ((f i1).1 : Module.Dual F H) + ((f i2).1 : Module.Dual F H) = 0 := by
          have h1 : ((f i1).1 : Module.Dual F H) = -((f i2).1 : Module.Dual F H) :=
            congrArg (fun w : H.root => (w.1 : Module.Dual F H)) heq
          rw [h1, neg_add_cancel]
        by_cases h12 : i1 = i2
        · subst h12
          have h2 : (2 : F) • ((f i1).1 : Module.Dual F H) = 0 := by rw [two_smul]; exact hneg
          have hf0 : ((f i1).1 : Module.Dual F H) = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
          exact (H.isNonZero_coe_root (f i1)) (LieModule.Weight.coe_toLinear_eq_zero_iff.mp hf0)
        · have hcomb := Fintype.linearIndependent_iff.mp hliF (Pi.single i1 (1 : F) + Pi.single i2 1) (by
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply,
              ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            exact hneg) i1
          simp [h12] at hcomb
      · dsimp only [g] at heq
        have h2 : ((f i1).1 : Module.Dual F H) = ((f i2).1 : Module.Dual F H) := by rw [heq]
        exact congrArg (Prod.mk true) (hliF.injective h2)
    have hle := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_prod, Fintype.card_bool, hcard_ι, Fintype.card_coe] at hle
    exact hle
  · intro hdim1
    obtain ⟨ι, _, _, f, hdimQ, ⟨bQ⟩, -, -⟩ := exists_rootRationalBasis H
    have hcard_ι : Fintype.card ι = 1 := by
      rw [← Module.finrank_eq_card_basis bQ, hdimQ, Subspace.dual_finrank_eq, hdim1]
    obtain ⟨i0⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    let α := (f i0).1
    have hα_mem : α ∈ H.root := (f i0).2
    have hneg_mem : -α ∈ H.root := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      LieModule.Weight.IsNonZero.neg (H.isNonZero_coe_root (f i0))⟩
    have hne : α ≠ -α := fun heq => by
      have h2 : (2 : F) • (α : H → F) = 0 := by
        ext h; have := congrArg (fun w : LieModule.Weight F H L => w h) heq
        change α h = -(α h) at this
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linear_combination this
      exact (H.isNonZero_coe_root (f i0)) ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
    -- Every `β ∈ H.root` is a scalar multiple of `α` (since `dim H* = 1`), hence `β = ±α` by Prop 8.4(b)!
    have hsub : H.root = {α, -α} := by
      ext β
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hβ
        have hβnz : β.IsNonZero := by simpa [LieSubalgebra.root] using hβ
        have hα0 : (α : Module.Dual F H) ≠ 0 :=
          LieModule.Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root (f i0))
        have hspan : F ∙ (α : Module.Dual F H) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by
            rw [finrank_span_singleton hα0, Subspace.dual_finrank_eq, hdim1])
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := (β : Module.Dual F H)))
        have hc' : (β : H → F) = c • (α : H → F) := by ext h; exact (congrArg (fun f : Module.Dual F H => f h) hc).symm
        rcases (proposition_8_4 H hH).2.1 α β (H.isNonZero_coe_root (f i0)) hβnz c hc' with rfl | rfl
        · left; ext h; simpa using congrFun hc' h
        · right; ext h; simpa using congrFun hc' h
      · rintro (rfl | rfl)
        · exact hα_mem
        · exact hneg_mem
    rw [hsub, Finset.card_pair hne]

/-- **Exercise 8.9** (Humphreys p. 41): Every 3-dimensional semisimple Lie algebra `L`
(`CharZero F`, `IsAlgClosed F`) has a 1-dimensional maximal toral subalgebra `H` with root
system `Φ = {α, -α}` (matching `sl(2, F)`), and is isomorphic as a Lie algebra to `sl(2, F)`. -/
theorem exercise_8_9 {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (hdim : Module.finrank F L = 3) :
    (∃ (H : LieSubalgebra F L) (hH : IsMaximalToral H),
      have : LieAlgebra.IsKilling F L := inferInstance
      have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
      have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
      Module.finrank F H = 1 ∧ H.root.card = 2) ∧
    Nonempty (L ≃ₗ⁅F⁆ Sl2 F) := by
  have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  have : LieAlgebra.IsKilling F L := inferInstance
  obtain ⟨H, hH, hHne⟩ := exists_isMaximalToral (F := F) (L := L)
  have hcart : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
  have htri : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
  obtain ⟨hsum, heven⟩ := finrank_eq_finrank_cartan_add_card_roots H hH
  obtain ⟨h2le, h1eq⟩ := card_roots_bounds H hH
  have hHpos : 0 < Module.finrank F H := finrank_pos_of_isCartanSubalgebra H
  have hH1 : Module.finrank F H = 1 := by omega
  have hR2 : H.root.card = 2 := h1eq hH1
  -- Pick any root `α ∈ H.root`, construct `S_α ≃ₗ⁅F⁆ sl(2, F)` by Prop 8.3(f); `dim S_α = 3 = dim L` ⟹ `S_α = ⊤`!
  obtain ⟨α, hα⟩ := Finset.card_pos.mp (show 0 < H.root.card by omega)
  have hαnz : α.IsNonZero := by simpa [LieSubalgebra.root] using hα
  obtain ⟨xα, hxα, hxα0⟩ := α.exists_ne_zero
  obtain ⟨yα, hyα, -, -, -, Sα, eS, -⟩ := (proposition_8_3 H hH).2.2.2.2.2.1 α hαnz xα hxα hxα0
  have hSdim : Module.finrank F Sα = 3 := by
    rw [← eS.toLinearEquiv.finrank_eq]
    simp
  have hStop : Sα = ⊤ :=
    LieSubalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq (by rw [hdim]; exact hSdim))
  let eTop : Sα ≃ₗ⁅F⁆ L :=
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, hStop ▸ trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  exact ⟨⟨H, hH, hH1, hR2⟩, ⟨(eS.trans eTop).symm⟩⟩

/-- **Exercise 8.10** (Humphreys p. 41): No 4-, 5-, or 7-dimensional semisimple Lie algebras exist
over an algebraically closed field of characteristic `0`. -/
theorem exercise_8_10 {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L] :
    Module.finrank F L ≠ 4 ∧ Module.finrank F L ≠ 5 ∧ Module.finrank F L ≠ 7 := by
  have hno : ∀ d : ℕ, d = 4 ∨ d = 5 ∨ d = 7 → Module.finrank F L ≠ d := by
    intro d hd hdim
    have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := F) (by omega)
    obtain ⟨H, hH, -⟩ := exists_isMaximalToral (F := F) (L := L)
    have : LieAlgebra.IsKilling F L := inferInstance
    have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
    have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
    obtain ⟨hsum, ⟨k, hk⟩⟩ := finrank_eq_finrank_cartan_add_card_roots H hH
    obtain ⟨h2le, h1eq⟩ := card_roots_bounds H hH
    have hHpos : 0 < Module.finrank F H := finrank_pos_of_isCartanSubalgebra H
    rcases hd with rfl | rfl | rfl
    · -- `dim L = 4`: `3 * dim H ≤ 4 ⟹ dim H = 1`, contradicting `4 = 1 + 2k`!
      omega
    · -- `dim L = 5`: `3 * dim H ≤ 5 ⟹ dim H = 1 ⟹ |Φ| = 2`, contradicting `5 = 1 + 2`!
      have hH1 : Module.finrank F H = 1 := by omega
      have hR2 := h1eq hH1
      omega
    · -- `dim L = 7`: `3 * dim H ≤ 7 ⟹ dim H ∈ {1, 2}`; `dim H = 2` contradicts `7 = 2 + 2k`, `dim H = 1` gives `|Φ| = 2`!
      have hH12 : Module.finrank F H = 1 ∨ Module.finrank F H = 2 := by omega
      rcases hH12 with h1 | h2
      · have hR2 := h1eq h1; omega
      · omega
  exact ⟨hno 4 (Or.inl rfl), hno 5 (Or.inr (Or.inl rfl)), hno 7 (Or.inr (Or.inr rfl))⟩

/-! ## Exercise 8.11 (p. 41) — Fidelity Hold #4 -/

/-- **Exercise 8.11 — Counterexample to the printed statement (Fidelity Hold #4)**
(Humphreys p. 41): Printed Exercise 8.11 asserts without requiring `α ≠ β` that `(α, β) > 0`
implies `α - β ∈ Φ` for all `α, β ∈ Φ`. This fails whenever `α = β`: for any root `α ∈ Φ` (e.g.
in `sl(2, F)`), `(α, α) > 0` by positive-definiteness (Theorem 8.5), yet `α - α = 0 ∉ Φ`. -/
theorem exercise_8_11_counterexample {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [Nontrivial L]
    [LieAlgebra.HasTrivialRadical F L] (H : LieSubalgebra F L) (hH : IsMaximalToral H) :
    have : LieAlgebra.IsKilling F L := inferInstance
    have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
    have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
    ∃ α : H.root,
      0 < realInvForm H (rootToReal H α) (rootToReal H α) ∧
      rootToReal H α - rootToReal H α ∉ Set.range (rootToReal H) := by
  have : LieAlgebra.IsKilling F L := inferInstance
  have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
  have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
  have hHpos : 0 < Module.finrank F H := finrank_pos_of_isCartanSubalgebra H
  have hRpos : 0 < H.root.card := by
    have := (card_roots_bounds H hH).1; omega
  obtain ⟨α, hα⟩ := Finset.card_pos.mp hRpos
  let α' : H.root := ⟨α, hα⟩
  have h0not : (0 : rootRealSpace H) ∉ Set.range (rootToReal H) := (theorem_8_5 H hH).1.2
  have hne0 : rootToReal H α' ≠ 0 := fun h => h0not ⟨α', h⟩
  refine ⟨α', (realInvForm_euclidean H).2.2.1 _ hne0, ?_⟩
  rwa [sub_self]

/-- **Exercise 8.11 — Repaired theorem (Fidelity Hold #4)** (Humphreys p. 41): For any two
**distinct** roots `α, β ∈ Φ` (`α ≠ β`), if `(α, β) > 0` in the Euclidean space `E = ℝ ⊗_ℚ E_ℚ`,
then `α - β ∈ Φ` (both in `E` and as a nonzero weight space `L_{α - β} ≠ ⊥`). -/
theorem exercise_8_11_repaired {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (H : LieSubalgebra F L) (hH : IsMaximalToral H) :
    have : LieAlgebra.IsKilling F L := inferInstance
    have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
    have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
    ∀ (α β : H.root), α ≠ β → 0 < realInvForm H (rootToReal H α) (rootToReal H β) →
      rootToReal H α - rootToReal H β ∈ Set.range (rootToReal H) ∧
      LieAlgebra.rootSpace H ((α.1 : H → F) - (β.1 : H → F)) ≠ ⊥ := by
  intro _ _ _ α β hne hpos
  have h0not : (0 : rootRealSpace H) ∉ Set.range (rootToReal H) := (theorem_8_5 H hH).1.2
  have hβ_pos : 0 < realInvForm H (rootToReal H β) (rootToReal H β) :=
    (realInvForm_euclidean H).2.2.1 _ (fun h => h0not ⟨β, h⟩)
  -- First note `α ≠ -β` (otherwise `(α, β) = -(β, β) < 0`, contradicting `hpos`)!
  have hne_neg : α.1 ≠ -β.1 := by
    intro h
    have hR : rootToReal H α = -rootToReal H β := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [rootToReal, rootToReal, ← TensorProduct.tmul_add]
      have h0 : rootToRational H α + rootToRational H β = 0 := by
        apply Subtype.ext; rw [Submodule.coe_add, Submodule.coe_zero]
        simp only [rootToRational]; rw [h]; ext x; simp
      rw [h0, TensorProduct.tmul_zero]
    rw [hR, map_neg, LinearMap.neg_apply] at hpos
    linarith
  have hne_val : (α.1 : H → F) ≠ β.1 := fun h => hne (Subtype.ext (by ext x; exact congrFun h x))
  have hne_neg_val : (α.1 : H → F) ≠ -β.1 := fun h => hne_neg (by ext x; exact congrFun h x)
  -- Compute the Cartan integer `r - q = 2 (α, β) / (β, β) > 0`, hence `r ≥ 1`!
  let r : ℕ := LieModule.chainBotCoeff β.1 α.1
  let q : ℕ := LieModule.chainTopCoeff β.1 α.1
  have hcartan : ((r : ℤ) - (q : ℤ) : ℝ) =
      2 * realInvForm H (rootToReal H α) (rootToReal H β) /
        realInvForm H (rootToReal H β) (rootToReal H β) := by
    have hrat : 2 * ratInvForm H (rootToRational H α) (rootToRational H β) =
        ((r : ℤ) - (q : ℤ) : ℚ) * ratInvForm H (rootToRational H β) (rootToRational H β) := by
      apply Rat.cast_injective (α := F)
      push_cast
      rw [ratInvForm_cast, ratInvForm_cast]
      have hnorm := TauCeti.invForm_coroot_weight (H := H) (α.1 : Module.Dual F H) β.1
      have hint := LieAlgebra.IsKilling.apply_coroot_eq_cast (H := H) β.1 α.1
      rw [show (α.1 : Module.Dual F H) (LieAlgebra.IsKilling.coroot β.1) = ((r : ℤ) - (q : ℤ) : ℤ) from hint] at hnorm
      push_cast at hnorm
      exact hnorm.symm
    have hreal := congrArg (fun q' : ℚ => (q' : ℝ)) hrat
    push_cast at hreal
    simp only [rootToReal, realInvForm_tmul, one_mul] at hβ_pos ⊢
    rw [eq_div_iff hβ_pos.ne']
    exact hreal.symm
  have hrq_pos : (0 : ℝ) < (r : ℤ) - (q : ℤ) := by
    rw [hcartan]
    exact div_pos (mul_pos (by norm_num) hpos) hβ_pos
  have hr_ge1 : (1 : ℤ) ≤ r := by
    have hlt : (q : ℤ) < r := by
      have : (0 : ℤ) < (r : ℤ) - (q : ℤ) := by exact_mod_cast hrq_pos
      omega
    omega
  -- By Prop 8.4(e), `i = -1 ∈ [-r, q]` gives `α + (-1) • β = α - β ∈ Φ`!
  have hstr := ((proposition_8_4 H hH).2.2.2.2.1 β.1 α.1
    (H.isNonZero_coe_root β) (H.isNonZero_coe_root α) hne_val hne_neg_val).1 (-1)
  have hmem := hstr.mpr ⟨by omega, by omega⟩
  have hsub_fun : (α.1 : H → F) + (-1 : ℤ) • (β.1 : H → F) = (α.1 : H → F) - (β.1 : H → F) := by
    simp [sub_eq_add_neg]
  rw [hsub_fun] at hmem
  let γ : LieModule.Weight F H L := ⟨(α.1 : H → F) - (β.1 : H → F), hmem.1⟩
  have hγ_mem : γ ∈ H.root := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2⟩
  refine ⟨⟨⟨γ, hγ_mem⟩, ?_⟩, hmem.1⟩
  refine eq_sub_of_add_eq ?_
  rw [rootToReal, rootToReal, rootToReal, ← TensorProduct.tmul_add]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_add]
  ext h
  simp [rootToRational, γ]

/-- Helper: lift root-difference and orthogonality data from `H*` to the real Euclidean space `E`. -/
private theorem rootToReal_sub_and_orth_of_data {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (H : LieSubalgebra F L) [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable F H L]
    (α β γ : H.root)
    (hsub_dual : (α.1 : Module.Dual F H) - (β.1 : Module.Dual F H) = (γ.1 : Module.Dual F H))
    (hinv0 : TauCeti.invForm (H := H) (α.1 : Module.Dual F H) (β.1 : Module.Dual F H) = 0) :
    rootToReal H α - rootToReal H β ∈ Set.range (rootToReal H) ∧
    realInvForm H (rootToReal H α) (rootToReal H β) = 0 := by
  have hsub : rootToReal H α - rootToReal H β = rootToReal H γ := by
    refine sub_eq_iff_eq_add.mpr ?_
    rw [rootToReal, rootToReal, rootToReal, ← TensorProduct.tmul_add]
    congr 1; apply Subtype.ext
    simp only [Submodule.coe_add, rootToRational]
    exact eq_add_of_sub_eq hsub_dual
  have hreal0 : realInvForm H (rootToReal H α) (rootToReal H β) = 0 := by
    simp only [rootToReal, realInvForm_tmul, one_mul]
    have hq0 : ratInvForm H (rootToRational H α) (rootToRational H β) = 0 :=
      Rat.cast_injective (α := F) (by rw [ratInvForm_cast, Rat.cast_zero]; exact hinv0)
    rw [hq0, Rat.cast_zero]
  exact ⟨⟨γ, hsub.symm⟩, hreal0⟩

/-- Helper: in `B_2 = humphreysTypeB 2 F`, exhibit roots `α = ε_0`, `β = -ε_1`, `γ = ε_0 + ε_1`
with `α ≠ β`, `α - β = γ`, and `invForm α β = 0`. -/
private theorem exercise_8_11_B2_data {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieAlgebra.IsKilling F (humphreysTypeB 2 F)]
    [(diagB 2 F).IsCartanSubalgebra]
    [LieModule.IsTriangularizable F (diagB 2 F) (humphreysTypeB 2 F)] :
    ∃ α β γ : (diagB 2 F).root,
      α ≠ β ∧
      (α.1 : Module.Dual F (diagB 2 F)) - (β.1 : Module.Dual F (diagB 2 F)) =
        (γ.1 : Module.Dual F (diagB 2 F)) ∧
      TauCeti.invForm (H := diagB 2 F) (α.1 : Module.Dual F (diagB 2 F))
        (β.1 : Module.Dual F (diagB 2 F)) = 0 := by
  obtain ⟨-, -, hB_span, -, hB_kill⟩ := exercise_8_2_and_8_3_typeB (F := F) 2 (by omega)
  let mkRoot (p : TypeBRootIdx 2) (hvne : rootVecTypeB 2 F p ≠ 0)
      (hfne : rootFunTypeB 2 F p ≠ 0) : (diagB 2 F).root :=
    ⟨⟨rootFunTypeB 2 F p, fun hbot => by
      have hmem : rootVecTypeB 2 F p ∈
          (LieAlgebra.rootSpace (diagB 2 F) (rootFunTypeB 2 F p : diagB 2 F → F)).toSubmodule := by
        rw [hB_span p]; exact Submodule.mem_span_singleton_self _
      change rootVecTypeB 2 F p ∈
        (LieModule.genWeightSpace (humphreysTypeB 2 F) (rootFunTypeB 2 F p : diagB 2 F → F)).toSubmodule at hmem
      rw [hbot] at hmem; exact hvne hmem⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hz => hfne (LinearMap.ext fun D => congrFun hz D)⟩⟩
  let α : (diagB 2 F).root := mkRoot (Sum.inl (true, 0))
    (fun h0 => by
      have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inr (Sum.inl 0))) (Sum.inl ())
      simp [rootVecTypeB] at h)
    (fun h0 => by
      have h := congrArg (fun f : Module.Dual F (diagB 2 F) =>
        f ((diagBEquiv 2 F two_ne_zero).symm (Pi.single 0 1))) h0
      simp [rootFunTypeB, typeBDiagMat, pairedDiagMat] at h)
  let β : (diagB 2 F).root := mkRoot (Sum.inl (false, 1))
    (fun h0 => by
      have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inl ())) (Sum.inr (Sum.inl 1))
      simp [rootVecTypeB] at h)
    (fun h0 => by
      have h := congrArg (fun f : Module.Dual F (diagB 2 F) =>
        f ((diagBEquiv 2 F two_ne_zero).symm (Pi.single 1 1))) h0
      simp [rootFunTypeB, typeBDiagMat, pairedDiagMat] at h)
  let γ : (diagB 2 F).root := mkRoot (Sum.inr (Sum.inr (true, ⟨(0, 1), by decide⟩)))
    (fun h0 => by
      have h := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inr (Sum.inl 0))) (Sum.inr (Sum.inr 1))
      simp [rootVecTypeB, rootVecTypeD] at h)
    (fun h0 => by
      have h := congrArg (fun f : Module.Dual F (diagB 2 F) =>
        f ((diagBEquiv 2 F two_ne_zero).symm (Pi.single 0 1))) h0
      simp [rootFunTypeB, typeBDiagMat, pairedDiagMat] at h)
  have hα : (α.1 : Module.Dual F (diagB 2 F)) = rootFunTypeB 2 F (Sum.inl (true, 0)) :=
    LinearMap.ext fun _ => rfl
  have hβ : (β.1 : Module.Dual F (diagB 2 F)) = rootFunTypeB 2 F (Sum.inl (false, 1)) :=
    LinearMap.ext fun _ => rfl
  have hγ : (γ.1 : Module.Dual F (diagB 2 F)) =
      rootFunTypeB 2 F (Sum.inr (Sum.inr (true, ⟨(0, 1), by decide⟩))) :=
    LinearMap.ext fun _ => rfl
  have hne : α ≠ β := fun h => by
    have heq : rootFunTypeB 2 F (Sum.inl (true, 0)) = rootFunTypeB 2 F (Sum.inl (false, 1)) := by
      rw [← hα, h, hβ]
    have h0 := congrArg (fun f : Module.Dual F (diagB 2 F) =>
      f ((diagBEquiv 2 F two_ne_zero).symm (Pi.single 0 1))) heq
    simp [rootFunTypeB, typeBDiagMat, pairedDiagMat] at h0
  have hsub_dual : (α.1 : Module.Dual F (diagB 2 F)) - (β.1 : Module.Dual F (diagB 2 F)) =
      (γ.1 : Module.Dual F (diagB 2 F)) := by
    rw [hα, hβ, hγ]; ext D; simp [rootFunTypeB]
  have hkill_eq : ∀ D₁ D₂ : diagB 2 F,
      killingForm F (humphreysTypeB 2 F) D₁ D₂ =
        6 * (diagBEquiv 2 F two_ne_zero D₁ 0 * diagBEquiv 2 F two_ne_zero D₂ 0 +
             diagBEquiv 2 F two_ne_zero D₁ 1 * diagBEquiv 2 F two_ne_zero D₂ 1) := fun D₁ D₂ => by
    rw [hB_kill D₁ D₂, Fin.sum_univ_two]
    push_cast; ring
  have h6 : (6 : F) ≠ 0 := by norm_num
  have htα : (LieAlgebra.IsKilling.cartanEquivDual (diagB 2 F)).symm (α.1 : Module.Dual F (diagB 2 F)) =
      (diagBEquiv 2 F two_ne_zero).symm (Pi.single 0 (6 : F)⁻¹) := by
    apply (LieAlgebra.IsKilling.cartanEquivDual (diagB 2 F)).injective
    rw [LinearEquiv.apply_symm_apply]
    ext D
    rw [TauCeti.cartanEquivDual_apply_apply_eq_killingForm, hkill_eq, hα]
    simp [rootFunTypeB, typeBDiagMat, pairedDiagMat, h6]
  have hinv0 : TauCeti.invForm (H := diagB 2 F) (α.1 : Module.Dual F (diagB 2 F))
      (β.1 : Module.Dual F (diagB 2 F)) = 0 := by
    rw [(TauCeti.invForm_isSymm (H := diagB 2 F)).eq, TauCeti.invForm_apply_apply, htα, hβ]
    simp [rootFunTypeB, typeBDiagMat, pairedDiagMat]
  exact ⟨α, β, γ, hne, hsub_dual, hinv0⟩

/-- **Exercise 8.11 — Converse is FALSE** (Humphreys p. 41): In `B_2 = humphreysTypeB 2 F`, the
roots `α = ε_0` and `β = -ε_1` satisfy `(α, β) = 0 ≤ 0`, yet `α - β = ε_0 + ε_1 ∈ Φ(B_2)`. -/
theorem exercise_8_11_converse_false {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] :
    have : LieAlgebra.HasTrivialRadical F (humphreysTypeB 2 F) :=
      (exercise_6_5_b_repaired (F := F)).2.1 2 (by omega)
    have : LieAlgebra.IsKilling F (humphreysTypeB 2 F) :=
      (LieAlgebra.hasTrivialRadical_iff_isKilling F _).mp ((exercise_6_5_b_repaired (F := F)).2.1 2 (by omega))
    have : (diagB 2 F).IsCartanSubalgebra :=
      isCartanSubalgebra_of_isMaximalToral (diagB 2 F) (exercise_8_1 2).2.1.1
    have : LieModule.IsTriangularizable F (diagB 2 F) (humphreysTypeB 2 F) :=
      isTriangularizable_of_isToral (diagB 2 F) (exercise_8_1 2).2.1.1.1
    ∃ α β : (diagB 2 F).root,
      α ≠ β ∧
      rootToReal (diagB 2 F) α - rootToReal (diagB 2 F) β ∈ Set.range (rootToReal (diagB 2 F)) ∧
      realInvForm (diagB 2 F) (rootToReal (diagB 2 F) α) (rootToReal (diagB 2 F) β) = 0 := by
  intro _ _ _ _
  obtain ⟨α, β, γ, hne, hsub_dual, hinv0⟩ := exercise_8_11_B2_data (F := F)
  exact ⟨α, β, hne, rootToReal_sub_and_orth_of_data (diagB 2 F) α β γ hsub_dual hinv0⟩

end HumphreysCh2
