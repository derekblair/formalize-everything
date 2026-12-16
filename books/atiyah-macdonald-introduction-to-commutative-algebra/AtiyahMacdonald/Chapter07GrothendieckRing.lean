module

public import AtiyahMacdonald.Chapter07Grothendieck
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Exercise 7.27 · The Grothendieck ring of finitely generated flat modules

`FlatGrothendieck A` is `K₁(A)`, the construction of Exercise 26 applied to the
finitely generated flat modules. A single biadditive pairing
`K₁(A) × K → K` with `γ₁(M) · γ(N) = γ(N ⊗ M)` serves every class closed under
tensoring with finitely generated flat modules. On `K₁(A)` it is the product and
on `K(A)` it is the module structure. Exactness of `N ⊗ −` uses flatness of the
fixed factor. Exactness of `− ⊗ N` on a sequence of flat modules uses flatness
of its last term.
-/

@[expose] public section

namespace AtiyahMacdonald.Chapter07

universe u

open Function TensorProduct

variable {A : Type u} [CommRing A]

/-- The finitely generated flat modules. -/
def flatClass (A : Type u) [CommRing A] : ModuleClass A :=
  ⟨fun M _ _ ↦ Module.Finite A M ∧ Module.Flat A M, ⟨inferInstance, inferInstance⟩⟩

/-- A finitely generated flat `A`-module with carrier in the universe of `A`. -/
abbrev FlatModule (A : Type u) [CommRing A] := ModuleOf (flatClass A)

instance (M : FlatModule A) : Module.Finite A M := M.mem.1

instance (M : FlatModule A) : Module.Flat A M := M.mem.2

/-- A bundled finitely generated flat module. -/
abbrev FlatModule.of (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Flat A M] : FlatModule A :=
  ⟨M, And.intro ‹Module.Finite A M› ‹Module.Flat A M›⟩

/-- `K₁(A)`. A separate type carries the ring structure of part (i). -/
def FlatGrothendieck (A : Type u) [CommRing A] : Type (u + 1) := KGroup (flatClass A)

instance : AddCommGroup (FlatGrothendieck A) :=
  inferInstanceAs (AddCommGroup (KGroup (flatClass A)))

namespace FlatGrothendieck

/-- The class of a bundled module in `K₁(A)`. -/
def ofModule (M : FlatModule A) : FlatGrothendieck A := KGroup.of M

variable (A) in
/-- `γ₁(M)`, the image of `(M)` in `K₁(A)`. -/
abbrev of (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Flat A M] :
    FlatGrothendieck A :=
  ofModule (FlatModule.of M)

theorem ofModule_eq_of_equiv {M N : FlatModule A} (e : M ≃ₗ[A] N) : ofModule M = ofModule N :=
  KGroup.of_eq_of_equiv e

theorem of_eq_of_equiv {M N : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Flat A M] [AddCommGroup N] [Module A N] [Module.Finite A N] [Module.Flat A N]
    (e : M ≃ₗ[A] N) : of A M = of A N :=
  KGroup.of_eq_of_equiv e

theorem of_prod (M N : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Flat A M] [AddCommGroup N] [Module A N] [Module.Finite A N] [Module.Flat A N]
    [Module.Flat A (M × N)] : of A (M × N) = of A M + of A N :=
  KGroup.of_prod (FlatModule.of M) (FlatModule.of N) _

/-- Induction on `K₁(A)` through the classes, sums and negatives. -/
@[elab_as_elim]
theorem induction_on {motive : FlatGrothendieck A → Prop} (x : FlatGrothendieck A)
    (of : ∀ M, motive (ofModule M)) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (neg : ∀ x, motive x → motive (-x)) : motive x :=
  KGroup.induction_on (P := flatClass A) x of zero add neg

/-- The homomorphism induced by an additive function on finitely generated flat modules. -/
def lift {G : Type*} [AddCommGroup G] (l : FlatModule A → G)
    (h : KGroup.Additive (flatClass A) l) : FlatGrothendieck A →+ G :=
  KGroup.lift l h

theorem lift_ofModule {G : Type*} [AddCommGroup G] (l : FlatModule A → G)
    (h : KGroup.Additive (flatClass A) l) (M : FlatModule A) : lift l h (ofModule M) = l M :=
  KGroup.lift_of l h M

theorem hom_ext {G : Type*} [AddCommGroup G] {φ ψ : FlatGrothendieck A →+ G}
    (h : ∀ M : FlatModule A, φ (ofModule M) = ψ (ofModule M)) : φ = ψ :=
  KGroup.hom_ext h

end FlatGrothendieck

open FlatGrothendieck

/-- A class closed under `N ↦ N ⊗ M` for finitely generated flat `M`. -/
def ModuleClass.TensorClosed (P : ModuleClass A) : Prop :=
  ∀ (N M : Type u) [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Flat A M], P.mem N → P.mem (N ⊗[A] M)

theorem finiteClass_tensorClosed : (finiteClass A).TensorClosed := by
  intro N M _ _ _ _ _ _ h
  have : Module.Finite A N := h
  exact (inferInstance : Module.Finite A (N ⊗[A] M))

theorem flatClass_tensorClosed : (flatClass A).TensorClosed := by
  intro N M _ _ _ _ _ _ h
  have : Module.Finite A N := h.1
  have : Module.Flat A N := h.2
  exact And.intro (inferInstance : Module.Finite A (N ⊗[A] M)) inferInstance

namespace Pairing

variable {P : ModuleClass A} (hP : P.TensorClosed)

/-- `N ⊗ M` as a member of `P`. -/
def tensorObj (N : ModuleOf P) (M : FlatModule A) : ModuleOf P := ⟨N ⊗[A] M, hP N M N.mem⟩

/-- `N ↦ γ(N ⊗ M)` for a fixed finitely generated flat `M`. Flatness of `M`
makes `− ⊗ M` exact. -/
noncomputable def tensorRight (M : FlatModule A) : KGroup P →+ KGroup P :=
  KGroup.lift (fun N ↦ KGroup.of (tensorObj hP N M)) (by
    intro N' N N'' f g hf hfg hg
    dsimp only
    rw [KGroup.of_exact (M' := tensorObj hP N' M) (M := tensorObj hP N M)
      (M'' := tensorObj hP N'' M) (f.rTensor M) (g.rTensor M)
      (Module.Flat.rTensor_preserves_injective_linearMap f hf) (rTensor_exact M hfg hg)
      (LinearMap.rTensor_surjective M hg)]
    abel)

/-- The pairing with `γ₁(M) · γ(N) = γ(N ⊗ M)`. Along a short exact sequence of
flat modules, `N ⊗ −` stays exact because the last term is flat. -/
noncomputable def pairing : FlatGrothendieck A →+ KGroup P →+ KGroup P :=
  FlatGrothendieck.lift (fun M ↦ tensorRight hP M) (by
    intro M' M M'' f g hf hfg hg
    apply KGroup.hom_ext
    intro N
    simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.zero_apply,
      tensorRight, KGroup.lift_of]
    rw [KGroup.of_exact (M' := tensorObj hP N M') (M := tensorObj hP N M)
      (M'' := tensorObj hP N M'') (f.lTensor N) (g.lTensor N)
      (LinearMap.lTensor_injective_of_exact_of_flat g hg f hf hfg N) (lTensor_exact N hfg hg)
      (LinearMap.lTensor_surjective N hg)]
    abel)

theorem pairing_of (M : FlatModule A) (N : ModuleOf P) :
    pairing hP (ofModule M) (KGroup.of N) = KGroup.of (tensorObj hP N M) := by
  simp only [pairing, lift_ofModule, tensorRight, KGroup.lift_of]

/-- The unit module `A`. -/
abbrev unit (A : Type u) [CommRing A] : FlatModule A := FlatModule.of A

theorem pairing_unit (y : KGroup P) : pairing hP (ofModule (unit A)) y = y := by
  have : pairing hP (ofModule (unit A)) = AddMonoidHom.id _ := KGroup.hom_ext fun N ↦ by
    rw [pairing_of, AddMonoidHom.id_apply]
    exact KGroup.of_eq_of_equiv (TensorProduct.rid A N)
  exact DFunLike.congr_fun this y

/-- The product on `K₁(A)`. -/
noncomputable def mulHom : FlatGrothendieck A →+ FlatGrothendieck A →+ FlatGrothendieck A :=
  pairing flatClass_tensorClosed

theorem mulHom_of (M N : FlatModule A) :
    mulHom (ofModule M) (ofModule N) = ofModule (tensorObj flatClass_tensorClosed N M) :=
  pairing_of flatClass_tensorClosed M N

theorem pairing_mulHom (x y : FlatGrothendieck A) (z : KGroup P) :
    pairing hP (mulHom x y) z = pairing hP x (pairing hP y z) := by
  induction x using FlatGrothendieck.induction_on generalizing y z with
  | of M =>
    induction y using FlatGrothendieck.induction_on generalizing z with
    | of M' =>
      have : pairing hP (mulHom (ofModule M) (ofModule M')) =
          (pairing hP (ofModule M)).comp (pairing hP (ofModule M')) := KGroup.hom_ext fun N ↦ by
        rw [mulHom_of, AddMonoidHom.comp_apply, pairing_of, pairing_of, pairing_of]
        exact KGroup.of_eq_of_equiv (TensorProduct.assoc A N M' M).symm
      exact DFunLike.congr_fun this z
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | neg y hy => simp [hy]
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | neg x hx => simp [hx]

theorem mulHom_comm (x y : FlatGrothendieck A) : mulHom x y = mulHom y x := by
  have : (mulHom : FlatGrothendieck A →+ _ →+ _) = mulHom.flip :=
    hom_ext fun M ↦ hom_ext fun N ↦ by
      rw [AddMonoidHom.flip_apply, mulHom_of, mulHom_of]
      exact KGroup.of_eq_of_equiv (TensorProduct.comm A N M)
  exact DFunLike.congr_fun (DFunLike.congr_fun this x) y

end Pairing

open Pairing

namespace FlatGrothendieck

/-- Exercise 27(i). The tensor product makes `K₁(A)` a commutative ring. -/
noncomputable instance : CommRing (FlatGrothendieck A) where
  __ := (inferInstance : AddCommGroup (FlatGrothendieck A))
  mul x y := mulHom x y
  one := ofModule (unit A)
  mul_assoc x y z := pairing_mulHom flatClass_tensorClosed x y z
  one_mul y := pairing_unit flatClass_tensorClosed y
  mul_one x := (mulHom_comm x _).trans (pairing_unit flatClass_tensorClosed x)
  left_distrib x y z := map_add (mulHom x) y z
  right_distrib x y z := by
    change mulHom (x + y) z = mulHom x z + mulHom y z
    rw [map_add, AddMonoidHom.add_apply]
  zero_mul x := by
    change mulHom 0 x = 0
    rw [map_zero, AddMonoidHom.zero_apply]
  mul_zero x := map_zero (mulHom x)
  mul_comm x y := mulHom_comm x y

theorem mul_def (x y : FlatGrothendieck A) : x * y = mulHom x y := rfl

theorem one_def : (1 : FlatGrothendieck A) = ofModule (unit A) := rfl

end FlatGrothendieck

/-- Exercise 27(ii). The tensor product makes `K(A)` a `K₁(A)`-module. -/
noncomputable instance : Module (FlatGrothendieck A) (Grothendieck A) where
  smul x y := pairing finiteClass_tensorClosed x y
  one_smul y := pairing_unit finiteClass_tensorClosed y
  mul_smul x y z := pairing_mulHom finiteClass_tensorClosed x y z
  smul_zero x := map_zero (pairing finiteClass_tensorClosed x)
  smul_add x y z := map_add (pairing finiteClass_tensorClosed x) y z
  add_smul x y z := by
    change pairing finiteClass_tensorClosed (x + y) z =
      pairing finiteClass_tensorClosed x z + pairing finiteClass_tensorClosed y z
    rw [map_add, AddMonoidHom.add_apply]
  zero_smul y := by
    change pairing finiteClass_tensorClosed 0 y = 0
    rw [map_zero, AddMonoidHom.zero_apply]

theorem smul_def (x : FlatGrothendieck A) (y : Grothendieck A) :
    x • y = pairing finiteClass_tensorClosed x y := rfl

variable (A) in
/-- Exercise 27(i). The ring structure satisfies `γ₁(M) γ₁(N) = γ₁(M ⊗ N)` and has
identity `γ₁(A)`. Its addition is that of the group `K₁(A)`. -/
theorem exercise27i (M N : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Flat A M] [AddCommGroup N] [Module A N] [Module.Finite A N] [Module.Flat A N] :
    of A M * of A N = of A (M ⊗[A] N) ∧ (1 : FlatGrothendieck A) = of A A := by
  refine ⟨?_, rfl⟩
  rw [mul_def, mulHom_of]
  exact ofModule_eq_of_equiv (TensorProduct.comm A N M)

variable (A) in
/-- Exercise 27(ii). The module structure satisfies `γ₁(M) γ(N) = γ(M ⊗ N)`. -/
theorem exercise27ii (M N : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Flat A M] [AddCommGroup N] [Module A N] [Module.Finite A N] :
    of A M • Grothendieck.of A N = Grothendieck.of A (M ⊗[A] N) := by
  rw [smul_def, pairing_of]
  exact KGroup.of_eq_of_equiv (TensorProduct.comm A N M)

theorem smul_of (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Flat A M]
    (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N] :
    of A M • Grothendieck.of A N = Grothendieck.of A (N ⊗[A] M) := by
  rw [smul_def, pairing_of]
  rfl

/-! ### Part (iii): local rings -/

namespace FlatGrothendieck

variable (A) in
/-- `γ₁(Aⁿ) = n · 1`. -/
theorem of_pi : ∀ n : ℕ, of A (Fin n → A) = n • (1 : FlatGrothendieck A)
  | 0 => by rw [zero_smul]; exact KGroup.of_subsingleton _
  | n + 1 => by
    rw [of_eq_of_equiv (Fin.consLinearEquiv A fun _ : Fin (n + 1) ↦ A).symm,
      of_prod, of_pi n, succ_nsmul', one_def]

section Local

variable [IsLocalRing A]

variable (A) in
/-- Over a local ring the rank is additive on finitely generated flat modules, which
are free. A short exact sequence of them splits because its last term is projective. -/
theorem rank_additive :
    KGroup.Additive (flatClass A) fun M : FlatModule A ↦ (Module.finrank A M : ℤ) := by
  intro M' M M'' f g hf hfg hg
  dsimp only
  have : Module.Free A M' := Module.free_of_flat_of_isLocalRing
  have : Module.Free A M := Module.free_of_flat_of_isLocalRing
  have : Module.Free A M'' := Module.free_of_flat_of_isLocalRing
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g LinearMap.id hg
  rw [((hfg.splitSurjectiveEquiv hf) ⟨l, hl⟩).1.finrank_eq, Module.finrank_prod]
  push_cast
  abel

variable (A) in
/-- The rank homomorphism `K₁(A) → ℤ` of a local ring. -/
noncomputable def rankHom : FlatGrothendieck A →+ ℤ := lift _ (rank_additive A)

theorem rankHom_of (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Flat A M] : rankHom A (of A M) = Module.finrank A M :=
  lift_ofModule _ (rank_additive A) _

/-- Over a local ring `γ₁(M) = rank(M) · 1`. -/
theorem of_eq_finrank_smul (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Flat A M] : of A M = Module.finrank A M • (1 : FlatGrothendieck A) := by
  have : Module.Free A M := Module.free_of_flat_of_isLocalRing
  rw [of_eq_of_equiv (Module.finBasis A M).equivFun, of_pi]

theorem intCast_rankHom (x : FlatGrothendieck A) :
    ((rankHom A x : ℤ) : FlatGrothendieck A) = x := by
  induction x using FlatGrothendieck.induction_on with
  | of M =>
    change ((rankHom A (of A M) : ℤ) : FlatGrothendieck A) = of A M
    rw [rankHom_of, of_eq_finrank_smul, nsmul_one, Int.cast_natCast]
  | zero => simp
  | add x y hx hy => rw [map_add, Int.cast_add, hx, hy]
  | neg x hx => rw [map_neg, Int.cast_neg, hx]

theorem rankHom_intCast (n : ℤ) : rankHom A (n : FlatGrothendieck A) = n := by
  rw [← zsmul_one, map_zsmul, one_def, ← of, rankHom_of, Module.finrank_self, Nat.cast_one,
    smul_eq_mul, mul_one]

end Local

end FlatGrothendieck

variable (A) in
/-- Exercise 27(iii). For a local ring `A`, `K₁(A) ≅ ℤ` as rings, through the rank.
The book's Noetherian hypothesis is not needed: a finitely generated flat module over
any local ring is free. -/
theorem exercise27iii [IsLocalRing A] : ∃ e : FlatGrothendieck A ≃+* ℤ,
    ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Flat A M],
      e (of A M) = Module.finrank A M := by
  refine ⟨
    { toFun := FlatGrothendieck.rankHom A
      invFun := fun n ↦ (n : FlatGrothendieck A)
      left_inv := FlatGrothendieck.intCast_rankHom
      right_inv := FlatGrothendieck.rankHom_intCast
      map_add' := map_add (FlatGrothendieck.rankHom A)
      map_mul' := fun x y ↦ by
        conv_lhs =>
          rw [← FlatGrothendieck.intCast_rankHom x, ← FlatGrothendieck.intCast_rankHom y,
            ← Int.cast_mul]
        exact FlatGrothendieck.rankHom_intCast _ }, fun M _ _ _ _ ↦ FlatGrothendieck.rankHom_of M⟩

/-! ### Part (iv): extension of scalars -/

section Extension

variable (A) (B : Type u) [CommRing B] [Algebra A B]

/-- `B ⊗_A M`, a finitely generated flat `B`-module. -/
noncomputable def extendModule (M : FlatModule A) : FlatModule B := FlatModule.of (B ⊗[A] M)

/-- Base change is exact on short exact sequences of flat modules. -/
theorem extend_additive :
    KGroup.Additive (flatClass A) fun M ↦ KGroup.of (extendModule A B M) := by
  intro M' M M'' f g hf hfg hg
  dsimp only
  rw [KGroup.of_exact (M' := extendModule A B M') (M := extendModule A B M)
    (M'' := extendModule A B M'') (f.baseChange B) (g.baseChange B)
    (LinearMap.lTensor_injective_of_exact_of_flat g hg f hf hfg B) (lTensor_exact B hfg hg)
    (LinearMap.lTensor_surjective B hg)]
  abel

/-- The additive map underlying `f^!`. -/
noncomputable def extendHom : FlatGrothendieck A →+ FlatGrothendieck B :=
  lift _ (extend_additive A B)

theorem extendHom_of (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Flat A M] : extendHom A B (of A M) = of B (B ⊗[A] M) :=
  lift_ofModule _ (extend_additive A B) _

theorem extendHom_one : extendHom A B 1 = 1 := by
  rw [one_def, ← of, extendHom_of, one_def]
  exact of_eq_of_equiv (AlgebraTensorModule.rid A B B)

theorem extendHom_mul (x y : FlatGrothendieck A) :
    extendHom A B (x * y) = extendHom A B x * extendHom A B y := by
  induction x using FlatGrothendieck.induction_on generalizing y with
  | of M =>
    induction y using FlatGrothendieck.induction_on with
    | of N =>
      change extendHom A B (of A M * of A N) = extendHom A B (of A M) * extendHom A B (of A N)
      rw [(exercise27i A M N).1, extendHom_of, extendHom_of, extendHom_of,
        (exercise27i B _ _).1]
      exact of_eq_of_equiv (AlgebraTensorModule.distribBaseChange A B M N)
    | zero => simp
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | neg y hy => rw [mul_neg, map_neg, hy, map_neg, mul_neg]
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
  | neg x hx => rw [neg_mul, map_neg, hx, map_neg, neg_mul]

/-- `f^! : K₁(A) → K₁(B)`, induced by extension of scalars. -/
noncomputable def extend : FlatGrothendieck A →+* FlatGrothendieck B :=
  { extendHom A B with
    map_one' := extendHom_one A B
    map_mul' := extendHom_mul A B }

theorem extend_of (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Flat A M] : extend A B (of A M) = of B (B ⊗[A] M) :=
  extendHom_of A B M

/-- Exercise 27(iv). Extension of scalars gives a ring homomorphism
`f^! : K₁(A) → K₁(B)` with `f^!(γ₁(M)) = γ₁(B ⊗_A M)`, and `(g ∘ f)^! = g^! ∘ f^!`.
The algebra maps encode `f`, `g` and, through the scalar tower, `g ∘ f`. The book's
Noetherian hypotheses only serve to define `K₁` and are not needed here. -/
theorem exercise27iv :
    (∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Flat A M],
      extend A B (of A M) = of B (B ⊗[A] M)) ∧
    ∀ (C : Type u) [CommRing C] [Algebra B C] [Algebra A C] [IsScalarTower A B C],
      extend A C = (extend B C).comp (extend A B) := by
  refine ⟨fun M _ _ _ _ ↦ extend_of A B M, fun C _ _ _ _ ↦ ?_⟩
  ext x
  induction x using FlatGrothendieck.induction_on with
  | of M =>
    change extend A C (of A M) = extend B C (extend A B (of A M))
    rw [extend_of, extend_of, extend_of]
    exact of_eq_of_equiv (AlgebraTensorModule.cancelBaseChange A B C C M).symm
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add]
  | neg x hx => rw [map_neg, hx, map_neg]

/-! ### Part (v): the projection formula -/

variable [Module.Finite A B]

theorem restrict_smul_of (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Flat A M] (N : Type u) [AddCommGroup N] [Module B N] [Module.Finite B N]
    [Module A N] [IsScalarTower A B N] :
    restrict A B (extend A B (of A M) • Grothendieck.of B N) =
      of A M • restrict A B (Grothendieck.of B N) := by
  have := Module.Finite.trans (R := A) B N
  have := Module.Finite.trans (R := A) B (N ⊗[B] (B ⊗[A] M))
  rw [extend_of, smul_of, restrict_of, restrict_of, smul_of]
  exact Grothendieck.of_eq_of_equiv
    ((AlgebraTensorModule.cancelBaseChange A B B N M).restrictScalars A)

/-- Exercise 27(v). For a finite homomorphism `f : A → B`, `f_!(f^!(x) y) = x f_!(y)`
for `x ∈ K₁(A)` and `y ∈ K(B)`: `f_!` is `K₁(A)`-linear when `K(B)` is a
`K₁(A)`-module through `f^!`. -/
theorem exercise27v (x : FlatGrothendieck A) (y : Grothendieck B) :
    restrict A B (extend A B x • y) = x • restrict A B y := by
  induction x using FlatGrothendieck.induction_on generalizing y with
  | of M =>
    induction y using KGroup.induction_on with
    | of N =>
      let : Module A N := Module.compHom N (algebraMap A B)
      have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      exact restrict_smul_of A B M N
    | zero => simp
    | add y y' hy hy' => rw [smul_add, map_add, hy, hy', map_add, smul_add]
    | neg y hy => rw [smul_neg, map_neg, hy, map_neg, smul_neg]
  | zero => simp
  | add x x' hx hx' => rw [map_add, add_smul, map_add, hx, hx', add_smul]
  | neg x hx => rw [map_neg, neg_smul, map_neg, hx, neg_smul]

end Extension

end AtiyahMacdonald.Chapter07
