import Humphreys.Ch1.Definitions1
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Normalizer
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import TauCeti.Algebra.Lie.Quotient
import TauCeti.Algebra.Lie.InnerAutomorphism
import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Borel
import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
import TauCeti.Algebra.Lie.Heisenberg
import TauCeti.Algebra.Lie.Matrix.NegTranspose

/-!
# Humphreys Chapter I, §2: Ideals and Homomorphisms (pp. 6–10)

Formalization of J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*
(Springer GTM 9, 1972; 3rd printing, revised, 1980), Chapter I, §2 (§2.1 Ideals, §2.2
Homomorphisms and representations, §2.3 Automorphisms, Proposition 2.2, and Exercises 2.1–2.12).

## Main contents

* **§2.1 (pp. 6–7):** Ideals, `Z(L)`, `[L, L]`, simple Lie algebras (`LieAlgebra.IsSimple`),
  simplicity of `sl(2, F)` for `char F ≠ 2`, quotient Lie algebras `L ⧸ I`, subspace normalizer
  `subspaceNormalizer` and self-normalizing subalgebras, and the centralizer `centralizer F L X`
  (`D2.1f`, proving `centralizer F L Set.univ = center F L`).
* **§2.2 (pp. 7–8):** Homomorphisms, **Proposition 2.2 (a)–(c)** (First, Second, and Third
  Isomorphism Theorems and universal property of quotients), representations, `Ker ad = Z(L)`,
  and faithful adjoint embedding of simple Lie algebras.
* **§2.3 (pp. 8–9):** Automorphism group `autGroup F L` (`Aut L`), matrix conjugation
  automorphisms, Leibniz divided-power identity, `exp δ ∈ Aut L` for nilpotent derivations
  (`char F = 0`), inner automorphism group `Int L` (`TauCeti.intLieAlgebra` and
  `innerAutSubgroup F L`, normal in `autGroup F L`), the `sl(2, F)` Weyl involution `σ`,
  and the linear conjugation identity `(*) (exp x) y (exp x)⁻¹ = exp(ad x)(y)`.
* **Exercises 2.1–2.12 (pp. 9–10):** Complete literal formalization of all 12 exercises of §2.
-/

open Matrix LieAlgebra LieSubmodule

namespace HumphreysCh1

local instance {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Ring R] :
    LieRing (Matrix n n R) := LieRing.ofAssociativeRing

local instance {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    LieRing (Module.End R M) := LieRing.ofAssociativeRing

/-! ## §2.1 Ideals (pp. 6–7) -/

section Ideals

variable {F : Type*} [Field F] {L : Type*} [LieRing L] [LieAlgebra F L]

/-- §2.1 (p. 6): If `L` is simple, then `Z(L) = 0` and `[L, L] = L`. -/
theorem simple_center_eq_bot_and_derived_eq_top [hS : LieAlgebra.IsSimple F L] :
    LieAlgebra.center F L = ⊥ ∧ LieAlgebra.derivedSeries F L 1 = ⊤ := by
  constructor
  · rcases hS.eq_bot_or_eq_top (LieAlgebra.center F L) with h | h
    · exact h
    · exfalso
      apply hS.non_abelian
      refine ⟨fun x y => ?_⟩
      have hy : y ∈ LieAlgebra.center F L := by rw [h]; trivial
      exact (LieModule.mem_maxTrivSubmodule F L L y).mp hy x
  · rcases hS.eq_bot_or_eq_top (LieAlgebra.derivedSeries F L 1) with h | h
    · exfalso
      apply hS.non_abelian
      refine ⟨fun x y => ?_⟩
      have hxy : ⁅x, y⁆ ∈ LieAlgebra.derivedSeries F L 1 := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieAlgebra.derivedSeriesOfIdeal_zero]
        exact LieSubmodule.lie_mem_lie trivial trivial
      rw [h, LieSubmodule.mem_bot] at hxy
      exact hxy
    · exact h

/-- §2.1 (pp. 6–7): Direct proof (following Humphreys's `ad x`/`ad y` argument) that
`sl(2, F)` is simple whenever `char F ≠ 2`. -/
theorem isSimple_sl2 (h2 : (2 : F) ≠ 0) :
    LieAlgebra.IsSimple F (LieAlgebra.SpecialLinear.sl (Fin 2) F) := by
  let x : LieAlgebra.SpecialLinear.sl (Fin 2) F :=
    LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : F)
  let y : LieAlgebra.SpecialLinear.sl (Fin 2) F :=
    LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (by decide) (1 : F)
  let h : LieAlgebra.SpecialLinear.sl (Fin 2) F :=
    LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : F)
  have hxy : ⁅x, y⁆ = h := TauCeti.lie_single_single_eq_singleSubSingle (by decide) 1
  have hhx : ⁅h, x⁆ = (2 : F) • x := TauCeti.lie_singleSubSingle_single (by decide) 1
  have hhy : ⁅h, y⁆ = -((2 : F) • y) := TauCeti.lie_singleSubSingle_single_swap (by decide) 1
  have hne : h ≠ 0 := TauCeti.singleSubSingle_ne_zero (by decide) one_ne_zero
  -- Helper: any ideal containing `y` equals `⊤`.
  have htop_of_y : ∀ I : LieIdeal F (LieAlgebra.SpecialLinear.sl (Fin 2) F), y ∈ I → I = ⊤ := by
    intro I hyI
    have hhI : h ∈ I := by
      have : ⁅x, y⁆ ∈ I := I.lie_mem hyI
      rwa [hxy] at this
    have hxI : x ∈ I := by
      have h1 : ⁅h, x⁆ ∈ I := by
        rw [← lie_skew]
        exact I.neg_mem (I.lie_mem hhI)
      rw [hhx] at h1
      have h2' : (2 : F)⁻¹ • ((2 : F) • x) ∈ I := I.smul_mem _ h1
      rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h2'
    rw [eq_top_iff]
    intro z _
    have hdecomp : z = z.val 0 1 • x + z.val 1 0 • y + z.val 0 0 • h := by
      apply Subtype.ext
      ext i j
      have htr : z.val 1 1 = -z.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero z
      fin_cases i <;> fin_cases j <;> simp [x, y, h, htr]
    rw [hdecomp]
    exact I.add_mem (I.add_mem (I.smul_mem _ hxI) (I.smul_mem _ hyI)) (I.smul_mem _ hhI)
  refine ⟨fun I => ?_, fun hab => hne (hxy ▸ hab.trivial x y)⟩
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨z, hzI, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hI ((LieSubmodule.eq_bot_iff I).mpr hall)
    set a := z.val 0 1
    set b := z.val 1 0
    set c := z.val 0 0
    have hdecomp : z = a • x + b • y + c • h := by
      apply Subtype.ext
      ext i j
      have htr : z.val 1 1 = -z.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero z
      fin_cases i <;> fin_cases j <;> simp [x, y, h, a, b, c, htr]
    -- Compute `[x, [x, z]] = (-2 b) • x` and `[y, [y, z]] = (-2 a) • y`.
    have hxxz : ⁅x, ⁅x, z⁆⁆ = (-2 * b) • x := by
      have hxx : ⁅x, x⁆ = 0 := lie_self x
      have hxh : ⁅x, h⁆ = -((2 : F) • x) := by rw [← lie_skew, hhx]
      rw [hdecomp]
      simp only [lie_add, lie_smul, lie_neg, hxx, hxy, hxh, smul_zero, zero_add,
        smul_neg, smul_smul]
      module
    have hyyz : ⁅y, ⁅y, z⁆⁆ = (-2 * a) • y := by
      have hyy : ⁅y, y⁆ = 0 := lie_self y
      have hyx : ⁅y, x⁆ = -h := by rw [← lie_skew, hxy]
      have hyh : ⁅y, h⁆ = (2 : F) • y := by rw [← lie_skew, hhy, neg_neg]
      rw [hdecomp]
      simp only [lie_add, lie_smul, lie_neg, hyx, hyy, hyh, smul_zero, add_zero,
        smul_neg, smul_smul]
      module
    by_cases ha : a ≠ 0
    · have hmem : (-2 * a) • y ∈ I := hyyz ▸ I.lie_mem (I.lie_mem hzI)
      have hcoeff : (-2 * a : F) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2) ha
      have hyI : y ∈ I := by
        have := I.smul_mem (-2 * a)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at this
      exact htop_of_y I hyI
    · push Not at ha
      by_cases hb : b ≠ 0
      · have hmem : (-2 * b) • x ∈ I := hxxz ▸ I.lie_mem (I.lie_mem hzI)
        have hcoeff : (-2 * b : F) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2) hb
        have hxI : x ∈ I := by
          have := I.smul_mem (-2 * b)⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at this
        have hhI : h ∈ I := by
          have : ⁅x, y⁆ ∈ I := by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hxI)
          rwa [hxy] at this
        have hyI : y ∈ I := by
          have h1 : ⁅h, y⁆ ∈ I := by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hhI)
          rw [hhy] at h1
          have h2' := I.smul_mem (-(2 : F)⁻¹) h1
          rw [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ h2, one_smul] at h2'
          exact h2'
        exact htop_of_y I hyI
      · push Not at hb
        have hc : c ≠ 0 := by
          intro hc0
          apply hz0
          rw [hdecomp, ha, hb, hc0]
          simp
        have hhI : h ∈ I := by
          have hch : c • h = z := by rw [hdecomp, ha, hb]; simp
          have := I.smul_mem c⁻¹ (hch.symm ▸ hzI)
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
        have hyI : y ∈ I := by
          have h1 : ⁅h, y⁆ ∈ I := by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hhI)
          rw [hhy] at h1
          have h2' := I.smul_mem (-(2 : F)⁻¹) h1
          rw [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ h2, one_smul] at h2'
          exact h2'
        exact htop_of_y I hyI

/-- §2.1 (p. 7): The **normalizer** `N_L(K) = {x ∈ L | [x, k] ∈ K for all k ∈ K}` of an arbitrary
subspace `K ≤ L` is a Lie subalgebra of `L` (by the Jacobi identity). -/
def subspaceNormalizer (F L : Type*) [CommRing F] [LieRing L] [LieAlgebra F L]
    (K : Submodule F L) : LieSubalgebra F L where
  carrier := {x : L | ∀ k ∈ K, ⁅x, k⁆ ∈ K}
  add_mem' {x y} hx hy k hk := by rw [add_lie]; exact K.add_mem (hx k hk) (hy k hk)
  zero_mem' k _ := by rw [zero_lie]; exact K.zero_mem
  smul_mem' c x hx k hk := by rw [smul_lie]; exact K.smul_mem c (hx k hk)
  lie_mem' {x y} hx hy k hk := by
    rw [lie_lie]
    exact K.sub_mem (hx _ (hy k hk)) (hy _ (hx k hk))

@[simp]
theorem mem_subspaceNormalizer_iff {K : Submodule F L} {x : L} :
    x ∈ subspaceNormalizer F L K ↔ ∀ k ∈ K, ⁅x, k⁆ ∈ K :=
  Iff.rfl

/-- For a Lie subalgebra `K`, `subspaceNormalizer F L K.toSubmodule` coincides with Mathlib's
`K.normalizer`. -/
theorem subspaceNormalizer_eq_normalizer (K : LieSubalgebra F L) :
    subspaceNormalizer F L K.toSubmodule = K.normalizer := by
  ext x
  rw [mem_subspaceNormalizer_iff, LieSubalgebra.mem_normalizer_iff]
  constructor
  · intro hx k hk; exact hx k hk
  · intro hx k hk; exact hx k hk

/-- §2.1 (p. 7, `D2.1f`): The **centralizer** `C_L(X) = {x ∈ L | [x, y] = 0 for all y ∈ X}` of an
arbitrary subset `X ⊆ L` is a Lie subalgebra of `L` (by the Jacobi identity). -/
def centralizer (F L : Type*) [CommRing F] [LieRing L] [LieAlgebra F L]
    (X : Set L) : LieSubalgebra F L where
  carrier := {x : L | ∀ y ∈ X, ⁅x, y⁆ = 0}
  add_mem' {x y} hx hy z hz := by rw [add_lie, hx z hz, hy z hz, add_zero]
  zero_mem' z _ := zero_lie z
  smul_mem' c x hx z hz := by rw [smul_lie, hx z hz, smul_zero]
  lie_mem' {x y} hx hy z hz := by rw [lie_lie, hy z hz, hx z hz, lie_zero, lie_zero, sub_self]

@[simp]
theorem mem_centralizer_iff {X : Set L} {x : L} :
    x ∈ centralizer F L X ↔ ∀ y ∈ X, ⁅x, y⁆ = 0 :=
  Iff.rfl

/-- §2.1 (p. 7): The centralizer of all of `L` is the center `Z(L)`. -/
theorem centralizer_univ_eq_center :
    centralizer F L (Set.univ : Set L) = (LieAlgebra.center F L : LieSubalgebra F L) := by
  ext x
  rw [mem_centralizer_iff, LieIdeal.mem_toLieSubalgebra, LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx y
    rw [← lie_skew, hx y trivial, neg_zero]
  · intro hx y _
    rw [← lie_skew, hx y, neg_zero]

/-- `C_L(X)` is antitone in `X`. -/
theorem centralizer_antitone {X Y : Set L} (h : X ⊆ Y) :
    centralizer F L Y ≤ centralizer F L X :=
  fun _ hx z hz => hx z (h hz)

/-- The center `Z(L)` is contained in `C_L(X)` for every subset `X ⊆ L`. -/
theorem center_le_centralizer (X : Set L) :
    (LieAlgebra.center F L : LieSubalgebra F L) ≤ centralizer F L X := by
  rw [← centralizer_univ_eq_center]
  exact centralizer_antitone (Set.subset_univ X)

/-- §2.1 (p. 7): A subalgebra `K` is an ideal of `L` iff `N_L(K) = L`. -/
theorem normalizer_eq_top_iff_ideal (K : LieSubalgebra F L) :
    K.normalizer = ⊤ ↔ ∀ x : L, ∀ k ∈ K, ⁅x, k⁆ ∈ K := by
  rw [eq_top_iff]
  constructor
  · intro h x k hk
    have hx : x ∈ K.normalizer := h trivial
    exact (LieSubalgebra.mem_normalizer_iff K x).mp hx k hk
  · intro h x _
    exact (LieSubalgebra.mem_normalizer_iff K x).mpr (h x)

end Ideals

/-! ## §2.2 Homomorphisms and Representations (pp. 7–8) -/

section Homomorphisms

variable {F : Type*} [Field F]
variable {L L' : Type*} [LieRing L] [LieAlgebra F L] [LieRing L'] [LieAlgebra F L']

/-- **Proposition 2.2(a)** (Humphreys pp. 7–8, First Isomorphism Theorem & universal property of
quotients):
1. `L ⧸ φ.ker ≃ₗ⁅F⁆ φ.range`;
2. If `I` is any ideal of `L` contained in `φ.ker`, then there exists a unique homomorphism
   `ψ : L ⧸ I →ₗ⁅F⁆ L'` with `ψ ∘ π = φ`. -/
noncomputable def proposition_2_2_a_iso (φ : L →ₗ⁅F⁆ L') :
    (L ⧸ φ.ker) ≃ₗ⁅F⁆ φ.range :=
  φ.quotKerEquivRange

theorem proposition_2_2_a_factor (φ : L →ₗ⁅F⁆ L') (I : LieIdeal F L) (hI : I ≤ φ.ker) :
    ∃! ψ : L ⧸ I →ₗ⁅F⁆ L', ψ.comp I.mkQ = φ := by
  refine ⟨I.liftQ φ hI, I.liftQ_mkQ φ hI, fun ψ hψ => ?_⟩
  exact I.eq_liftQ fun x => by
    have := LieHom.congr_fun hψ x
    simpa [LieHom.comp_apply] using this

/-- **Proposition 2.2(b)** (Humphreys pp. 7–8, Second Isomorphism Theorem):
If `I` and `J` are ideals of `L` with `I ≤ J`, then `J / I` (as the ideal `J.map I.mkQ` of `L ⧸ I`)
is an ideal of `L ⧸ I`, and `(L ⧸ I) ⧸ (J / I) ≃ₗ⁅F⁆ L ⧸ J`. -/
noncomputable def proposition_2_2_b (I J : LieIdeal F L) (hIJ : I ≤ J) :
    ((L ⧸ I) ⧸ J.map I.mkQ) ≃ₗ⁅F⁆ (L ⧸ J) := by
  have hker : I ≤ J.mkQ.ker := by rwa [LieIdeal.mkQ_ker]
  let f : L ⧸ I →ₗ⁅F⁆ L ⧸ J := I.liftQ J.mkQ hker
  have hf_surj : Function.Surjective f := I.liftQ_surjective J.mkQ hker J.surjective_mkQ
  have hf_ker : f.ker = J.map I.mkQ := J.ker_liftQ_mkQ hker
  exact LieEquiv.ofBijective ((J.map I.mkQ).liftQ f hf_ker.symm.le)
    ⟨(J.map I.mkQ).liftQ_injective f hf_ker.symm.le hf_ker.le,
     (J.map I.mkQ).liftQ_surjective f hf_ker.symm.le hf_surj⟩

/-- **Proposition 2.2(c)** (Humphreys pp. 7–8, Third Isomorphism Theorem):
If `I` and `J` are ideals of `L`, then `(I + J) / J ≃ₗ⁅F⁆ I / (I ∩ J)`. -/
noncomputable def proposition_2_2_c (I J : LieIdeal F L) :
    (↥(I ⊔ J : LieIdeal F L) ⧸ (J.comap (I ⊔ J).incl)) ≃ₗ⁅F⁆
      (↥I ⧸ ((I ⊓ J).comap I.incl)) := by
  -- Canonical inclusion `I → I ⊔ J` followed by quotient by `J ∩ (I ⊔ J)`.
  let ι : ↥I →ₗ⁅F⁆ ↥(I ⊔ J : LieIdeal F L) :=
    { toFun := fun x => ⟨x.1, (le_sup_left : I ≤ I ⊔ J) x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  let J' : LieIdeal F ↥(I ⊔ J : LieIdeal F L) := J.comap (I ⊔ J).incl
  let φ : ↥I →ₗ⁅F⁆ ↥(I ⊔ J : LieIdeal F L) ⧸ J' := J'.mkQ.comp ι
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨z, rfl⟩ := J'.surjective_mkQ q
    obtain ⟨a, ha, b, hb, hab⟩ :=
      (Submodule.mem_sup).mp ((LieSubmodule.mem_toSubmodule _).mpr z.2)
    refine ⟨⟨a, ha⟩, ?_⟩
    change Submodule.Quotient.mk (⟨a, (le_sup_left : I ≤ I ⊔ J) ha⟩ : ↥(I ⊔ J : LieIdeal F L)) =
      Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    change (a - z.1 : L) ∈ J
    have : a - z.1 = -b := by rw [← hab]; abel
    rw [this]
    exact J.neg_mem hb
  have hφ_ker : φ.ker = (I ⊓ J).comap I.incl := by
    ext x
    simp only [LieHom.mem_ker, LieIdeal.mem_comap, φ, LieHom.comp_apply, LieIdeal.mkQ_apply,
      LieSubmodule.Quotient.mk_eq_zero', J', ι, LieSubmodule.mem_inf]
    exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩
  let IJ : LieIdeal F ↥I := (I ⊓ J).comap I.incl
  let e : (↥I ⧸ IJ) ≃ₗ⁅F⁆ (↥(I ⊔ J : LieIdeal F L) ⧸ J') :=
    LieEquiv.ofBijective (IJ.liftQ φ hφ_ker.symm.le)
      ⟨IJ.liftQ_injective φ hφ_ker.symm.le hφ_ker.le,
       IJ.liftQ_surjective φ hφ_ker.symm.le hφ_surj⟩
  exact e.symm

/-- §2.2 (p. 8): The kernel of the adjoint representation `ad : L → gl(L)` is the center `Z(L)`. -/
theorem ker_ad_eq_center :
    (LieAlgebra.ad F L).ker = LieAlgebra.center F L := by
  rw [LieAlgebra.ad_ker_eq_self_module_ker, LieAlgebra.self_module_ker_eq_center]

/-- §2.2 (p. 8): Any simple Lie algebra `L` is isomorphic to a linear Lie algebra (via `ad`). -/
theorem injective_ad_of_isSimple [LieAlgebra.IsSimple F L] :
    Function.Injective (LieAlgebra.ad F L) := by
  rw [← LieHom.ker_eq_bot, ker_ad_eq_center]
  exact (simple_center_eq_bot_and_derived_eq_top (F := F) (L := L)).1

end Homomorphisms

/-! ## §2.3 Automorphisms (pp. 8–9) -/

section Automorphisms

variable {F : Type*} [Field F]

/-- §2.3 (p. 8): The automorphism group `Aut L` of a Lie algebra `L`, realized as the subgroup of
`GL(L)` consisting of invertible linear maps preserving the Lie bracket. -/
def autGroup (F L : Type*) [CommRing F] [LieRing L] [LieAlgebra F L] :
    Subgroup (LinearMap.GeneralLinearGroup F L) where
  carrier := {g | ∀ x y : L, g • ⁅x, y⁆ = ⁅g • x, g • y⁆}
  mul_mem' {g h} hg hh x y := by rw [mul_smul, mul_smul, mul_smul, hh, hg]
  one_mem' _ _ := rfl
  inv_mem' {g} hg x y := by
    rw [← smul_left_cancel_iff g, smul_inv_smul, hg, smul_inv_smul, smul_inv_smul]

/-- Convert a `LieEquiv` `L ≃ₗ⁅F⁆ L` to an element of `autGroup F L`. -/
def lieEquivToAutGroup {L : Type*} [LieRing L] [LieAlgebra F L] (φ : L ≃ₗ⁅F⁆ L) :
    autGroup F L :=
  ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv φ.toLinearEquiv, fun x y => by
    simpa using φ.map_lie x y⟩

/-- Convert an element of `autGroup F L` to a `LieEquiv` `L ≃ₗ⁅F⁆ L`. -/
def autGroupToLieEquiv {L : Type*} [LieRing L] [LieAlgebra F L] (g : autGroup F L) :
    L ≃ₗ⁅F⁆ L :=
  { (g : LinearMap.GeneralLinearGroup F L).toLinearEquiv with
    map_lie' := g.2 _ _ }

/-- §2.3 (p. 8): Conjugation `x ↦ g x g⁻¹` by an invertible matrix `g ∈ GL(n, F)` is an
automorphism of `gl(n, F)`. -/
def matrixConjLieEquiv {n : Type*} [Fintype n] [DecidableEq n]
    (g : (Matrix n n F)ˣ) : Matrix n n F ≃ₗ⁅F⁆ Matrix n n F where
  toFun x := g.val * x * g.inv
  invFun x := g.inv * x * g.val
  left_inv x := by
    calc g.inv * (g.val * x * g.inv) * g.val
        = (g.inv * g.val) * x * (g.inv * g.val) := by simp only [mul_assoc]
      _ = x := by rw [g.inv_val, one_mul, mul_one]
  right_inv x := by
    calc g.val * (g.inv * x * g.val) * g.inv
        = (g.val * g.inv) * x * (g.val * g.inv) := by simp only [mul_assoc]
      _ = x := by rw [g.val_inv, one_mul, mul_one]
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' c x := by simp
  map_lie' {x y} := by
    simp only [LieRing.of_associative_ring_bracket, mul_sub, sub_mul]
    have h1 : g.val * x * g.inv * (g.val * y * g.inv) = g.val * (x * y) * g.inv := by
      calc g.val * x * g.inv * (g.val * y * g.inv)
          = g.val * x * (g.inv * g.val) * y * g.inv := by simp only [mul_assoc]
        _ = g.val * (x * y) * g.inv := by rw [g.inv_val, mul_one]; simp only [mul_assoc]
    have h2 : g.val * y * g.inv * (g.val * x * g.inv) = g.val * (y * x) * g.inv := by
      calc g.val * y * g.inv * (g.val * x * g.inv)
          = g.val * y * (g.inv * g.val) * x * g.inv := by simp only [mul_assoc]
        _ = g.val * (y * x) * g.inv := by rw [g.inv_val, mul_one]; simp only [mul_assoc]
    rw [h1, h2]

@[simp]
theorem matrixConjLieEquiv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (g : (Matrix n n F)ˣ) (x : Matrix n n F) :
    matrixConjLieEquiv g x = g.val * x * g.inv :=
  rfl

/-- §2.3 (p. 8): Conjugation `x ↦ g x g⁻¹` preserves `sl(n, F)` and defines an automorphism of
`sl(n, F)`. -/
def slConjLieEquiv {n : Type*} [Fintype n] [DecidableEq n]
    (g : (Matrix n n F)ˣ) :
    LieAlgebra.SpecialLinear.sl n F ≃ₗ⁅F⁆ LieAlgebra.SpecialLinear.sl n F :=
  (matrixConjLieEquiv g).ofSubalgebras _ _ (by
    ext A
    simp only [LieSubalgebra.mem_map, LieAlgebra.SpecialLinear.mem_sl_iff]
    constructor
    · rintro ⟨B, hB, rfl⟩
      change (g.val * B * g.inv).trace = 0
      rw [Matrix.trace_mul_cycle, g.inv_val, one_mul, hB]
    · intro hA
      refine ⟨g.inv * A * g.val, ?_, ?_⟩
      · rw [Matrix.trace_mul_cycle, g.val_inv, one_mul, hA]
      · exact (matrixConjLieEquiv g).apply_symm_apply A)

@[simp]
theorem coe_slConjLieEquiv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (g : (Matrix n n F)ˣ) (x : LieAlgebra.SpecialLinear.sl n F) :
    (slConjLieEquiv g x : Matrix n n F) = g.val * (x : Matrix n n F) * g.inv :=
  rfl

/-- §2.3 (pp. 8–9): The divided-power Leibniz rule
`δⁿ([x, y]) / n! = ∑_{i=0}^n [δⁱ(x)/i!, δ^{n-i}(y)/(n-i)!]` in characteristic zero. -/
theorem leibniz_div_factorial [CharZero F] {L : Type*} [LieRing L] [LieAlgebra F L]
    (δ : LieDerivation F L L) (n : ℕ) (x y : L) :
    ((n.factorial : F)⁻¹) • (δ^[n] ⁅x, y⁆) =
      ∑ i ∈ Finset.range (n + 1),
        ⁅((i.factorial : F)⁻¹) • (δ^[i] x), (((n - i).factorial : F)⁻¹) • (δ^[n - i] y)⁆ := by
  rw [LieDerivation.iterate_apply_lie', Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [smul_lie, lie_smul, smul_smul, ← Nat.cast_smul_eq_nsmul F, smul_smul]
  congr 1
  have hfac : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hifac : (i.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hsubfac : ((n - i).factorial : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hchoose : (n.choose i : F) * (i.factorial : F) * ((n - i).factorial : F) =
      (n.factorial : F) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  field_simp [hfac, hifac, hsubfac]
  linear_combination hchoose

/-- §2.3 (pp. 8–9, `char F = 0`): For a nilpotent derivation `δ ∈ Der L`, `exp δ` is an
automorphism of `L` (`LieDerivation.exp`). -/
noncomputable def expDerivation [CharZero F] {L : Type*} [LieRing L] [LieAlgebra F L]
    (δ : LieDerivation F L L) (hδ : IsNilpotent δ.toLinearMap) : L ≃ₗ⁅F⁆ L :=
  letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  δ.exp hδ

/-- §2.3 (p. 9, `char F = 0`): The group of inner automorphisms `Int L` (`TauCeti.intLieAlgebra`)
is contained in `Aut L` (`autGroup F L`). -/
theorem intLieAlgebra_le_autGroup [CharZero F] {L : Type*} [LieRing L] [LieAlgebra F L] :
    letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
    TauCeti.intLieAlgebra F L ≤ autGroup F L := by
  let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  intro g hg x y
  exact TauCeti.map_lie_of_mem_intLieAlgebra hg x y

/-- §2.3 (p. 9, `char F = 0`): `Int L` as a subgroup of `Aut L` (`autGroup F L`). -/
noncomputable def innerAutSubgroup (F L : Type*) [Field F] [CharZero F] [LieRing L] [LieAlgebra F L] :
    Subgroup (autGroup F L) :=
  letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  (TauCeti.intLieAlgebra F L).subgroupOf (autGroup F L)

/-- §2.3 (p. 9, `char F = 0`): `Int L` is a **normal subgroup** of `Aut L`. -/
theorem innerAutSubgroup_normal [CharZero F] (L : Type*) [LieRing L] [LieAlgebra F L] :
    (innerAutSubgroup F L).Normal := by
  let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  refine ⟨fun g hg φ => ?_⟩
  change ((φ * g * φ⁻¹ : autGroup F L) : LinearMap.GeneralLinearGroup F L) ∈
    TauCeti.intLieAlgebra F L
  have hφ : (φ : LinearMap.GeneralLinearGroup F L) =
      LinearMap.GeneralLinearGroup.ofLinearEquiv (autGroupToLieEquiv φ).toLinearEquiv := by
    ext x; rfl
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
  rw [hφ]
  exact (LieEquiv.conj_mem_intLieAlgebra_iff (autGroupToLieEquiv φ)).mpr hg

private lemma sl2_ad_e_nilpotent (F : Type*) [Field F] :
    IsNilpotent (LieAlgebra.ad F (LieAlgebra.SpecialLinear.sl (Fin 2) F)
      (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) 1)) := by
  refine ⟨3, ?_⟩
  ext A i j
  have htr := TauCeti.val_one_one_eq_neg_val_zero_zero A
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket,
      Matrix.mul_apply, Fin.sum_univ_two, htr]

private lemma sl2_ad_f_nilpotent (F : Type*) [Field F] :
    IsNilpotent (LieAlgebra.ad F (LieAlgebra.SpecialLinear.sl (Fin 2) F)
      (LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (by decide) 1)) := by
  refine ⟨3, ?_⟩
  ext A i j
  have htr := TauCeti.val_one_one_eq_neg_val_zero_zero A
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket,
      Matrix.mul_apply, Fin.sum_univ_two, htr]

/-- §2.3 (p. 9, `char F = 0`): The standard inner automorphism
`σ = exp(ad x) ∘ exp(ad (-y)) ∘ exp(ad x)` of `sl(2, F)`. -/
noncomputable def sl2Sigma (F : Type*) [Field F] [CharZero F] :
    LieAlgebra.SpecialLinear.sl (Fin 2) F ≃ₗ⁅F⁆ LieAlgebra.SpecialLinear.sl (Fin 2) F :=
  letI : LieAlgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) F) :=
    TauCeti.ratLieAlgebra F (LieAlgebra.SpecialLinear.sl (Fin 2) F)
  let t := TauCeti.isSl2Triple_single (R := F) (i := (0 : Fin 2)) (j := 1) (by decide)
  TauCeti.weylAut t (sl2_ad_e_nilpotent F).exists_pow_apply_eq_zero
    (sl2_ad_f_nilpotent F).exists_pow_apply_eq_zero

/-- §2.3 (p. 9): `σ ∈ Int(sl(2, F))`. -/
theorem sl2Sigma_mem_intLieAlgebra [CharZero F] :
    letI : LieAlgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) F) :=
      TauCeti.ratLieAlgebra F (LieAlgebra.SpecialLinear.sl (Fin 2) F)
    LinearMap.GeneralLinearGroup.ofLinearEquiv (sl2Sigma F).toLinearEquiv ∈
      TauCeti.intLieAlgebra F (LieAlgebra.SpecialLinear.sl (Fin 2) F) := by
  let _ : LieAlgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) F) :=
    TauCeti.ratLieAlgebra F (LieAlgebra.SpecialLinear.sl (Fin 2) F)
  let t := TauCeti.isSl2Triple_single (R := F) (i := (0 : Fin 2)) (j := 1) (by decide)
  exact t.ofLinearEquiv_weylAut_mem_intLieAlgebra (sl2_ad_e_nilpotent F) (sl2_ad_f_nilpotent F)

/-- **Exercise 2.10** (Humphreys §2.3, pp. 9–10, `[CharZero F]`):
The automorphism `σ = exp(ad x) ∘ exp(ad (-y)) ∘ exp(ad x)` of `sl(2, F)` acts on the standard
basis `(x, y, h)` by `σ(x) = -y`, `σ(y) = -x`, `σ(h) = -h`. -/
theorem exercise_2_10 [CharZero F] :
    let x := LieAlgebra.SpecialLinear.single (R := F) (0 : Fin 2) 1 (by decide) 1
    let y := LieAlgebra.SpecialLinear.single (R := F) (1 : Fin 2) 0 (by decide) 1
    let h := LieAlgebra.SpecialLinear.singleSubSingle (R := F) (0 : Fin 2) 1 1
    sl2Sigma F x = -y ∧ sl2Sigma F y = -x ∧ sl2Sigma F h = -h := by
  let _ : LieAlgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) F) :=
    TauCeti.ratLieAlgebra F (LieAlgebra.SpecialLinear.sl (Fin 2) F)
  let t := TauCeti.isSl2Triple_single (R := F) (i := (0 : Fin 2)) (j := 1) (by decide)
  exact ⟨TauCeti.weylAut_apply_e (t := t) (sl2_ad_e_nilpotent F).exists_pow_apply_eq_zero
      (sl2_ad_f_nilpotent F).exists_pow_apply_eq_zero,
    TauCeti.weylAut_apply_f (t := t) (sl2_ad_e_nilpotent F).exists_pow_apply_eq_zero
      (sl2_ad_f_nilpotent F).exists_pow_apply_eq_zero,
    TauCeti.weylAut_apply_h (t := t) (sl2_ad_e_nilpotent F).exists_pow_apply_eq_zero
      (sl2_ad_f_nilpotent F).exists_pow_apply_eq_zero⟩

/-- §2.3 (p. 9): `σ` has order `2` (`σ ∘ σ = id` and `σ ≠ id`). -/
theorem sl2Sigma_involutive [CharZero F] :
    (∀ z, sl2Sigma F (sl2Sigma F z) = z) ∧ sl2Sigma F ≠ LieEquiv.refl := by
  have ⟨hx, hy, hh⟩ := exercise_2_10 (F := F)
  set x := LieAlgebra.SpecialLinear.single (R := F) (0 : Fin 2) 1 (by decide) 1
  set y := LieAlgebra.SpecialLinear.single (R := F) (1 : Fin 2) 0 (by decide) 1
  set h := LieAlgebra.SpecialLinear.singleSubSingle (R := F) (0 : Fin 2) 1 1
  constructor
  · intro z
    have hdecomp : z = z.val 0 1 • x + z.val 1 0 • y + z.val 0 0 • h := by
      apply Subtype.ext; ext i j
      have htr := TauCeti.val_one_one_eq_neg_val_zero_zero z
      fin_cases i <;> fin_cases j <;> simp [x, y, h, htr]
    rw [hdecomp]
    simp [map_add, map_smul, map_neg, hx, hy, hh]
  · intro heq
    have h1 : sl2Sigma F h = h := by rw [heq]; rfl
    rw [hh] at h1
    have h2 : (2 : F) • h = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h1.symm
    have hh0 : h = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    exact TauCeti.singleSubSingle_ne_zero (R := F) (i := (0 : Fin 2)) (j := 1)
      (by decide) one_ne_zero hh0

/-- §2.3 (p. 9): Conjugation by `s = !![0, 1; -1, 0] ∈ SL(2, F)` has the exact same effect on
`sl(2, F)` as `σ`. -/
theorem sl2Sigma_eq_conj_s [CharZero F] :
    let s : (Matrix (Fin 2) (Fin 2) F)ˣ :=
      ⟨!![(0 : F), 1; -1, 0], !![(0 : F), -1; 1, 0],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    sl2Sigma F = slConjLieEquiv s := by
  intro s
  have ⟨hx, hy, hh⟩ := exercise_2_10 (F := F)
  set x := LieAlgebra.SpecialLinear.single (R := F) (0 : Fin 2) 1 (by decide) 1
  set y := LieAlgebra.SpecialLinear.single (R := F) (1 : Fin 2) 0 (by decide) 1
  set h := LieAlgebra.SpecialLinear.singleSubSingle (R := F) (0 : Fin 2) 1 1
  have hsx : slConjLieEquiv s x = -y := by
    apply Subtype.ext; ext i j
    simp only [coe_slConjLieEquiv_apply, NegMemClass.coe_neg, Matrix.neg_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [s, x, y, Fin.sum_univ_two]
  have hsy : slConjLieEquiv s y = -x := by
    apply Subtype.ext; ext i j
    simp only [coe_slConjLieEquiv_apply, NegMemClass.coe_neg, Matrix.neg_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [s, x, y, Fin.sum_univ_two]
  have hsh : slConjLieEquiv s h = -h := by
    apply Subtype.ext; ext i j
    simp only [coe_slConjLieEquiv_apply, NegMemClass.coe_neg, Matrix.neg_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [s, h, Fin.sum_univ_two]
  ext z
  have hdecomp : z = z.val 0 1 • x + z.val 1 0 • y + z.val 0 0 • h := by
    apply Subtype.ext; ext i j
    have htr := TauCeti.val_one_one_eq_neg_val_zero_zero z
    fin_cases i <;> fin_cases j <;> simp [x, y, h, htr]
  rw [hdecomp]
  simp only [map_add, map_smul, hx, hy, hh, hsx, hsy, hsh]

section ExpConj

attribute [local instance 100] LieRing.ofAssociativeRing

/-- §2.3 (p. 9, equation `(*)`): For any associative `F`-algebra `A` (`char F = 0`, in particular
`gl(V) = Module.End F V` or `Matrix n n F`) and any nilpotent `x ∈ A`,
`(exp x) * y * (exp (-x)) = exp(ad x)(y)` for all `y ∈ A`. -/
theorem exp_conj_eq_expAd [CharZero F] {A : Type*} [Ring A] [Algebra F A]
    {x : A} (hx : IsNilpotent x) (y : A) :
    letI : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ F)
    letI : LieAlgebra ℚ A := TauCeti.ratLieAlgebra F A
    IsNilpotent.exp x * y * IsNilpotent.exp (-x) =
      TauCeti.expAd (K := F) x
        (LieAlgebra.ad_nilpotent_of_nilpotent (R := F) hx).exists_pow_apply_eq_zero y := by
  let _ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ F)
  let _ : LieAlgebra ℚ A := TauCeti.ratLieAlgebra F A
  exact (TauCeti.expAd_apply_eq_exp_mul_exp_neg (K := F) hx).symm

end ExpConj

end Automorphisms

/-! ## §2 Exercises (pp. 9–10) -/

section Exercises2

variable {F : Type*} [Field F]

/-- **Exercise 2.1** (Humphreys p. 9): The set of all inner derivations `ad x` (`x ∈ L`) is an
ideal of `Der L` (`LieDerivation F L L`). -/
theorem exercise_2_1 {L : Type*} [LieRing L] [LieAlgebra F L] :
    (LieDerivation.ad F L).IsIdealMorphism ∧
      ∀ δ : LieDerivation F L L, δ ∈ (LieDerivation.ad F L).idealRange ↔ IsInnerDerivation δ := by
  refine ⟨LieDerivation.ad_isIdealMorphism F L, fun δ => ?_⟩
  rw [LieDerivation.mem_ad_idealRange_iff, IsInnerDerivation]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩; exact ⟨x, hx.symm⟩

/-- **Exercise 2.2** (Humphreys p. 9): `sl(n, F)` is precisely the derived algebra
`[gl(n, F), gl(n, F)]` of `gl(n, F)`. -/
theorem exercise_2_2 (n : ℕ) :
    (LieAlgebra.derivedSeries F (Matrix (Fin n) (Fin n) F) 1 :
        LieSubalgebra F (Matrix (Fin n) (Fin n) F)) =
      LieAlgebra.SpecialLinear.sl (Fin n) F :=
  TauCeti.derivedSeries_one_toLieSubalgebra_eq_sl F (Fin n)

/-- Scalar matrices `s(n, F) = F · I_n` as a Lie ideal of `gl(n, F)`. -/
def scalarMatrices (n : ℕ) (F : Type*) [CommRing F] : LieIdeal F (Matrix (Fin n) (Fin n) F) where
  carrier := {A | ∃ r : F, A = r • (1 : Matrix (Fin n) (Fin n) F)}
  add_mem' := by rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩; exact ⟨r + s, (add_smul r s 1).symm⟩
  zero_mem' := ⟨0, (zero_smul F _).symm⟩
  smul_mem' := by rintro c _ ⟨r, rfl⟩; exact ⟨c * r, (mul_smul c r 1).symm⟩
  lie_mem := by
    rintro X _ ⟨r, rfl⟩
    refine ⟨0, ?_⟩
    rw [zero_smul, lie_smul, LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self,
      smul_zero]

@[simp]
theorem mem_scalarMatrices_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) F} :
    A ∈ scalarMatrices n F ↔ ∃ r : F, A = r • (1 : Matrix (Fin n) (Fin n) F) :=
  Iff.rfl

/-- **Exercise 2.3 (Part 1)** (Humphreys p. 10): The center of `gl(n, F)` equals `s(n, F)`. -/
theorem exercise_2_3_gl (n : ℕ) :
    LieAlgebra.center F (Matrix (Fin n) (Fin n) F) = scalarMatrices n F := by
  ext A
  exact TauCeti.mem_center_matrix_iff

/-- **Exercise 2.3 (Part 2)** (Humphreys p. 10): The center of `sl(n, F)` is `0` unless
`char F ∣ n`, in which case the center is the scalar matrices `s(n, F)` (all of which lie in
`sl(n, F)`). -/
theorem exercise_2_3_sl (n : ℕ) :
    (¬ ringChar F ∣ n → LieAlgebra.center F (LieAlgebra.SpecialLinear.sl (Fin n) F) = ⊥) ∧
    (ringChar F ∣ n → ∀ A : LieAlgebra.SpecialLinear.sl (Fin n) F,
      A ∈ LieAlgebra.center F (LieAlgebra.SpecialLinear.sl (Fin n) F) ↔
        (A : Matrix (Fin n) (Fin n) F) ∈ scalarMatrices n F) ∧
    (ringChar F ∣ n → (scalarMatrices n F : Submodule F (Matrix (Fin n) (Fin n) F)) ≤
      (LieAlgebra.SpecialLinear.sl (Fin n) F).toSubmodule) := by
  -- Helper: every element of `Z(sl(n, F))` is a scalar matrix.
  have hcent_scalar : ∀ A : LieAlgebra.SpecialLinear.sl (Fin n) F,
      A ∈ LieAlgebra.center F (LieAlgebra.SpecialLinear.sl (Fin n) F) →
        (A : Matrix (Fin n) (Fin n) F) ∈ scalarMatrices n F := by
    intro A hA
    rw [LieModule.mem_maxTrivSubmodule] at hA
    rw [← exercise_2_3_gl n, LieModule.mem_maxTrivSubmodule]
    intro B
    -- Suffices to check `⁅E_{ij}, A⁆ = 0` for all `i, j`; in fact check entrywise.
    have hoff : ∀ i j : Fin n, i ≠ j → A.val i j = 0 := by
      intro i j hij
      have h1 := hA (LieAlgebra.SpecialLinear.single j i hij.symm (1 : F))
      have h2 := congrArg (fun M : LieAlgebra.SpecialLinear.sl (Fin n) F => M.val j j) h1
      simp only [LieSubalgebra.coe_bracket, LieAlgebra.SpecialLinear.val_single,
        LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.single_apply, ZeroMemClass.coe_zero, Matrix.zero_apply] at h2
      simpa [hij] using h2
    have hdiag : ∀ i j : Fin n, A.val i i = A.val j j := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      · have h1 := hA (LieAlgebra.SpecialLinear.single i j hij (1 : F))
        have h2 := congrArg (fun M : LieAlgebra.SpecialLinear.sl (Fin n) F => M.val i j) h1
        simp only [LieSubalgebra.coe_bracket, LieAlgebra.SpecialLinear.val_single,
          LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.single_apply, ZeroMemClass.coe_zero, Matrix.zero_apply] at h2
        have h2' : A.val j j - A.val i i = 0 := by simpa using h2
        exact (sub_eq_zero.mp h2').symm
    rcases isEmpty_or_nonempty (Fin n) with hE | hne
    · ext i; exact hE.elim i
    · obtain ⟨i₀⟩ := hne
      have hAeq : A.val = A.val i₀ i₀ • (1 : Matrix (Fin n) (Fin n) F) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [hdiag i i₀]
        · simp [hij, hoff i j hij]
      rw [hAeq, lie_smul, LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self,
        smul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro hndiv
    rw [LieSubmodule.eq_bot_iff]
    intro A hA
    obtain ⟨r, hr⟩ := hcent_scalar A hA
    have htr : A.val.trace = 0 := A.2
    rw [hr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
    have hn0 : (n : F) ≠ 0 := by
      intro h0
      exact hndiv ((CharP.cast_eq_zero_iff F (ringChar F) n).mp h0)
    have hr0 : r = 0 := (mul_eq_zero.mp htr).resolve_right hn0
    apply Subtype.ext
    rw [hr, hr0, zero_smul]
    rfl
  · intro hdiv A
    refine ⟨hcent_scalar A, fun hS => ?_⟩
    obtain ⟨r, hr⟩ := hS
    rw [LieModule.mem_maxTrivSubmodule]
    intro B
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, hr, lie_smul, LieRing.of_associative_ring_bracket,
      mul_one, one_mul, sub_self, smul_zero]
    rfl
  · intro hdiv A hA
    obtain ⟨r, rfl⟩ := hA
    rw [LieSubalgebra.mem_toSubmodule, LieAlgebra.SpecialLinear.mem_sl_iff,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hn0 : (n : F) = 0 := (CharP.cast_eq_zero_iff F (ringChar F) n).mpr hdiv
    rw [hn0, mul_zero]

/-- **Exercise 2.4** (Humphreys p. 10): There exists a unique (up to isomorphism) 3-dimensional
Lie algebra over `F` whose derived algebra has dimension 1 and lies in `Z(L)` — namely the
Heisenberg algebra `n(3, F) = TauCeti.heisenberg F`. -/
theorem exercise_2_4_exists :
    Module.finrank F (TauCeti.heisenberg F) = 3 ∧
      Module.finrank F (LieAlgebra.derivedSeries F (TauCeti.heisenberg F) 1) = 1 ∧
      LieAlgebra.derivedSeries F (TauCeti.heisenberg F) 1 ≤
        LieAlgebra.center F (TauCeti.heisenberg F) := by
  have hd : LieAlgebra.derivedSeries F (TauCeti.heisenberg F) 1 =
      LieModule.lowerCentralSeries F (TauCeti.heisenberg F) (TauCeti.heisenberg F) 1 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieModule.lowerCentralSeries_succ,
      LieModule.lowerCentralSeries_zero]
  refine ⟨TauCeti.finrank_heisenberg F, ?_, ?_⟩
  · rw [hd]
    change Module.finrank F
      (LieModule.lowerCentralSeries F (TauCeti.heisenberg F) (TauCeti.heisenberg F) 1).toSubmodule = 1
    rw [TauCeti.lowerCentralSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ]
    exact finrank_span_singleton (TauCeti.heisenbergZ_ne_zero (R := F))
  · rw [hd, ← LieSubmodule.toSubmodule_le_toSubmodule,
      TauCeti.lowerCentralSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ,
      TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ]

theorem exercise_2_4_unique {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (hdim : Module.finrank F L = 3)
    (hder : Module.finrank F (LieAlgebra.derivedSeries F L 1) = 1)
    (hcent : LieAlgebra.derivedSeries F L 1 ≤ LieAlgebra.center F L) :
    Nonempty (L ≃ₗ⁅F⁆ TauCeti.heisenberg F) := by
  -- Pick a nonzero vector `z` spanning `[L, L]`.
  have hder_ne : (LieAlgebra.derivedSeries F L 1).toSubmodule ≠ ⊥ := by
    intro hbot
    have : Module.finrank F (LieAlgebra.derivedSeries F L 1).toSubmodule = 0 := by
      rw [hbot, finrank_bot]
    exact one_ne_zero (hder.symm.trans this)
  obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hder_ne
  have hz_span : (LieAlgebra.derivedSeries F L 1).toSubmodule = F ∙ z := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem z _).mpr hz_mem
    · rw [finrank_span_singleton hz0]
      exact hder.symm
  have hz_cent : z ∈ LieAlgebra.center F L := hcent hz_mem
  have hlie_z : ∀ w : L, ⁅w, z⁆ = 0 := (LieModule.mem_maxTrivSubmodule F L L z).mp hz_cent
  have hz_lie : ∀ w : L, ⁅z, w⁆ = 0 := fun w => by rw [← lie_skew, hlie_z w, neg_zero]
  -- Pick a 2-dimensional vector-space complement `W` of `F ∙ z` in `L`.
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (F ∙ z)
  have hWdim : Module.finrank F W = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_singleton hz0, hdim] at hsum
    omega
  let bW : Module.Basis (Fin 2) F W := Module.finBasisOfFinrankEq F W hWdim
  let u : L := (bW 0 : L)
  let v : L := (bW 1 : L)
  -- Every element of `L` is `a • u + b • v + c • z`.
  have hdecomp : ∀ x : L, ∃ a b c : F, x = a • u + b • v + c • z := by
    intro x
    have hmem : x ∈ (F ∙ z) ⊔ W := by rw [hW.sup_eq_top]; trivial
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    have hw2 := (bW.sum_repr ⟨w₂, hw₂⟩).symm
    rw [Fin.sum_univ_two] at hw2
    have hw2' : w₂ = bW.repr ⟨w₂, hw₂⟩ 0 • u + bW.repr ⟨w₂, hw₂⟩ 1 • v := by
      simpa [u, v] using congrArg Subtype.val hw2
    exact ⟨bW.repr ⟨w₂, hw₂⟩ 0, bW.repr ⟨w₂, hw₂⟩ 1, c, by
      conv_lhs => rw [hw2']
      rw [add_comm]⟩
  -- `[u, v]` lies in `F ∙ z` and must be nonzero, else `L` would be abelian.
  have huv_mem : ⁅u, v⁆ ∈ F ∙ z := by
    rw [← hz_span, LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp huv_mem
  have hlam0 : lam ≠ 0 := by
    intro h0
    have huv0 : ⁅u, v⁆ = 0 := by rw [← hlam, h0, zero_smul]
    have hvu0 : ⁅v, u⁆ = 0 := by rw [← lie_skew, huv0, neg_zero]
    have hab : ∀ x y : L, ⁅x, y⁆ = 0 := by
      intro x y
      obtain ⟨a₁, b₁, c₁, rfl⟩ := hdecomp x
      obtain ⟨a₂, b₂, c₂, rfl⟩ := hdecomp y
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, huv0, hvu0, hlie_z, hz_lie,
        smul_zero, add_zero]
    have hbot : (LieAlgebra.derivedSeries F L 1).toSubmodule = ⊥ := by
      rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
        Submodule.span_eq_bot]
      rintro _ ⟨x, y, rfl⟩
      exact hab x y
    exact hder_ne hbot
  -- Rescale `x₀ := lam⁻¹ • u`, `y₀ := v`, `z₀ := z` so `[x₀, y₀] = z₀`.
  let x₀ : L := lam⁻¹ • u
  have hxy0 : ⁅x₀, v⁆ = z := by
    rw [smul_lie, ← hlam, smul_smul, inv_mul_cancel₀ hlam0, one_smul]
  -- Linear independence and spanning of `![x₀, v, z]`.
  let vecs : Fin 3 → L := ![x₀, v, z]
  have hli : LinearIndependent F vecs := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [vecs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hg
    have hWmem : (g 0 * lam⁻¹) • u + g 1 • v ∈ W := by
      exact W.add_mem (W.smul_mem _ (bW 0).2) (W.smul_mem _ (bW 1).2)
    have hZmem : g 2 • z ∈ F ∙ z := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)
    have hsum0 : g 2 • z + ((g 0 * lam⁻¹) • u + g 1 • v) = 0 := by
      rw [mul_smul]
      change g 2 • z + (g 0 • x₀ + g 1 • v) = 0
      rw [add_comm]
      exact hg
    have hZ0 : g 2 • z = 0 := by
      have hmem_neg : g 2 • z ∈ W := by
        have : g 2 • z = -((g 0 * lam⁻¹) • u + g 1 • v) := eq_neg_of_add_eq_zero_left hsum0
        rw [this]; exact W.neg_mem hWmem
      exact (Submodule.disjoint_def.mp hW.disjoint) _ hZmem hmem_neg
    have hW0 : (g 0 * lam⁻¹) • u + g 1 • v = 0 := by
      rw [hZ0, zero_add] at hsum0; exact hsum0
    have hW0' : (g 0 * lam⁻¹) • bW 0 + g 1 • bW 1 = 0 := Subtype.ext hW0
    have hcoeff := Fintype.linearIndependent_iff.mp bW.linearIndependent
      ![g 0 * lam⁻¹, g 1] (by simpa [Fin.sum_univ_two] using hW0')
    have hg0 : g 0 = 0 := by
      have h0 : g 0 * lam⁻¹ = 0 := hcoeff 0
      exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hlam0)
    have hg1 : g 1 = 0 := hcoeff 1
    have hg2 : g 2 = 0 := (smul_eq_zero.mp hZ0).resolve_right hz0
    intro i; fin_cases i <;> assumption
  let bL : Module.Basis (Fin 3) F L := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  let linEquiv : L ≃ₗ[F] TauCeti.heisenberg F := bL.equiv (TauCeti.heisenbergBasis F) (Equiv.refl _)
  have hlin0 : linEquiv x₀ = TauCeti.heisenbergX F := by
    have : bL 0 = x₀ := by simp [bL, vecs]
    rw [← this]; simp [linEquiv]
  have hlin1 : linEquiv v = TauCeti.heisenbergY F := by
    have : bL 1 = v := by simp [bL, vecs]
    rw [← this]; simp [linEquiv]
  have hlin2 : linEquiv z = TauCeti.heisenbergZ F := by
    have : bL 2 = z := by simp [bL, vecs]
    rw [← this]; simp [linEquiv]
  refine ⟨{ linEquiv with map_lie' := fun {a b} => ?_ }⟩
  change linEquiv ⁅a, b⁆ = ⁅linEquiv a, linEquiv b⁆
  have hda := (bL.sum_repr a).symm
  have hdb := (bL.sum_repr b).symm
  rw [Fin.sum_univ_three] at hda hdb
  have hb0 : bL 0 = x₀ := by simp [bL, vecs]
  have hb1 : bL 1 = v := by simp [bL, vecs]
  have hb2 : bL 2 = z := by simp [bL, vecs]
  rw [hb0, hb1, hb2] at hda hdb
  set a0 := bL.repr a 0; set a1 := bL.repr a 1; set a2 := bL.repr a 2
  set b0 := bL.repr b 0; set b1 := bL.repr b 1; set b2 := bL.repr b 2
  rw [hda, hdb]
  have hvx0 : ⁅v, x₀⁆ = -z := by rw [← lie_skew, hxy0]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hxy0, hvx0, hlie_z, hz_lie,
    smul_zero, add_zero, zero_add, map_add, map_smul, map_neg, hlin0, hlin1, hlin2,
    TauCeti.lie_heisenbergX_heisenbergY, TauCeti.lie_heisenbergY_heisenbergX,
    TauCeti.heisenbergZ_lie, TauCeti.lie_heisenbergZ]

/-- **Exercise 2.5 (helper)** (Humphreys p. 10): Any homomorphic image of a perfect Lie algebra
(`L = [L, L]`) is also perfect. -/
theorem exercise_2_5_hom_image {L L' : Type*} [LieRing L] [LieAlgebra F L]
    [LieRing L'] [LieAlgebra F L'] (φ : L →ₗ⁅F⁆ L') (hsurj : Function.Surjective φ)
    (hperf : LieAlgebra.derivedSeries F L 1 = ⊤) :
    LieAlgebra.derivedSeries F L' 1 = ⊤ := by
  rw [← LieIdeal.derivedSeries_map_eq 1 hsurj, hperf]
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := hsurj y
  exact LieIdeal.mem_map trivial

/-- **Exercise 2.5** (Humphreys p. 10): If `dim L = 3` and `L = [L, L]`, then `L` is simple. -/
theorem exercise_2_5 {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (hdim : Module.finrank F L = 3) (hperf : LieAlgebra.derivedSeries F L 1 = ⊤) :
    LieAlgebra.IsSimple F L := by
  have hnonab : ¬ IsLieAbelian L := by
    intro hab
    have hbot : LieAlgebra.derivedSeries F L 1 = ⊥ := by
      rw [← LieSubmodule.toSubmodule_eq_bot, ← LieIdeal.toLieSubalgebra_toSubmodule,
        LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_eq_bot]
      rintro _ ⟨x, y, rfl⟩
      exact hab.trivial x y
    rw [hbot] at hperf
    have h0 : Module.finrank F L = 0 := by
      have : (⊤ : LieIdeal F L).toSubmodule = (⊥ : LieIdeal F L).toSubmodule := by
        rw [← hperf]
      rw [LieSubmodule.top_toSubmodule, LieSubmodule.bot_toSubmodule] at this
      have h1 := congrArg (fun S : Submodule F L => Module.finrank F S) this
      simpa using h1
    omega
  refine ⟨fun I => ?_, hnonab⟩
  by_cases hI0 : I = ⊥
  · exact Or.inl hI0
  by_cases hI1 : I = ⊤
  · exact Or.inr hI1
  exfalso
  -- `Q = L ⧸ I` is a nonzero proper quotient, so `dim Q ∈ {1, 2}` and `[Q, Q] = Q`.
  have hQperf : LieAlgebra.derivedSeries F (L ⧸ I) 1 = ⊤ :=
    exercise_2_5_hom_image I.mkQ I.surjective_mkQ hperf
  have hIpos : 0 < Module.finrank F I.toSubmodule := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((LieSubmodule.toSubmodule_eq_bot I).not.mpr hI0)
    exact ⟨⟨x, hx⟩, by simpa using hx0⟩
  have hIlt : Module.finrank F I.toSubmodule < 3 := by
    have hle := Submodule.finrank_le I.toSubmodule
    rw [hdim] at hle
    refine lt_of_le_of_ne hle fun heq => hI1 ?_
    rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.top_toSubmodule]
    exact Submodule.eq_top_of_finrank_eq (heq.trans hdim.symm)
  have hQdim_add := Submodule.finrank_quotient_add_finrank I.toSubmodule
  rw [hdim] at hQdim_add
  have hQdim_cases : Module.finrank F (L ⧸ I) = 1 ∨ Module.finrank F (L ⧸ I) = 2 := by
    change Module.finrank F (L ⧸ I.toSubmodule) = 1 ∨ Module.finrank F (L ⧸ I.toSubmodule) = 2
    omega
  have hnot_ab : ¬ IsLieAbelian (L ⧸ I) := by
    intro hab
    have hbot : LieAlgebra.derivedSeries F (L ⧸ I) 1 = ⊥ := by
      rw [← LieSubmodule.toSubmodule_eq_bot, ← LieIdeal.toLieSubalgebra_toSubmodule,
        LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_eq_bot]
      rintro _ ⟨x, y, rfl⟩
      exact hab.trivial x y
    rw [hbot] at hQperf
    have : Module.finrank F (L ⧸ I) = 0 := by
      have h1 : (⊤ : LieIdeal F (L ⧸ I)).toSubmodule = (⊥ : LieIdeal F (L ⧸ I)).toSubmodule := by
        rw [← hQperf]
      rw [LieSubmodule.top_toSubmodule, LieSubmodule.bot_toSubmodule] at h1
      simpa using congrArg (fun S : Submodule F (L ⧸ I) => Module.finrank F S) h1
    omega
  rcases hQdim_cases with h1 | h2
  · exact hnot_ab (isLieAbelian_of_finrank_eq_one h1)
  · rcases dim_two_classification (F := F) (L := L ⧸ I) h2 with hab | hne
    · exact hnot_ab hab
    · obtain ⟨e⟩ := hne
      -- `nonabelianDim2 F` is NOT perfect (`(1, 0)` has nonzero first coordinate, all brackets have `fst = 0`).
      have hperf2 : LieAlgebra.derivedSeries F (nonabelianDim2 F) 1 = ⊤ :=
        exercise_2_5_hom_image e.toLieHom e.surjective hQperf
      have hmem : ((1 : F), (0 : F)) ∈ (LieAlgebra.derivedSeries F (nonabelianDim2 F) 1).toSubmodule := by
        rw [hperf2]; trivial
      rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq] at hmem
      have hfst0 : ∀ u ∈ Submodule.span F
          {⁅x, y⁆ | (x : nonabelianDim2 F) (y : nonabelianDim2 F)}, u.1 = 0 := by
        intro u hu
        refine Submodule.span_induction (p := fun u _ => u.1 = 0) ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨x, y, rfl⟩; rfl
        · rfl
        · intro x y _ _ hx hy; simp [hx, hy]
        · intro r x _ hx; simp [hx]
      exact one_ne_zero (hfst0 _ hmem)

/-- **Exercise 2.5 (corollary)** (Humphreys p. 10): Recovery of simplicity of `sl(2, F)` for
`char F ≠ 2` from `exercise_2_5`. -/
theorem exercise_2_5_sl2_simple (h2 : (2 : F) ≠ 0) :
    LieAlgebra.IsSimple F (LieAlgebra.SpecialLinear.sl (Fin 2) F) := by
  apply exercise_2_5
  · simp
  · rw [eq_top_iff]
    intro z _
    let x := LieAlgebra.SpecialLinear.single (R := F) (0 : Fin 2) 1 (by decide) 1
    let y := LieAlgebra.SpecialLinear.single (R := F) (1 : Fin 2) 0 (by decide) 1
    let h := LieAlgebra.SpecialLinear.singleSubSingle (R := F) (0 : Fin 2) 1 1
    have hmem : ∀ a b : LieAlgebra.SpecialLinear.sl (Fin 2) F,
        ⁅a, b⁆ ∈ LieAlgebra.derivedSeries F (LieAlgebra.SpecialLinear.sl (Fin 2) F) 1 := by
      intro a b
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie trivial trivial
    have hh : h ∈ LieAlgebra.derivedSeries F (LieAlgebra.SpecialLinear.sl (Fin 2) F) 1 := by
      have hxy : ⁅x, y⁆ = h :=
        TauCeti.lie_single_single_eq_singleSubSingle (R := F) (i := (0 : Fin 2)) (j := 1)
          (by decide) 1
      rw [← hxy]
      exact hmem x y
    have hx : x ∈ LieAlgebra.derivedSeries F (LieAlgebra.SpecialLinear.sl (Fin 2) F) 1 := by
      have h1 := hmem h x
      rw [TauCeti.lie_singleSubSingle_single (by decide) 1] at h1
      have h2' := (LieAlgebra.derivedSeries F _ 1).smul_mem (2 : F)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h2'
    have hy : y ∈ LieAlgebra.derivedSeries F (LieAlgebra.SpecialLinear.sl (Fin 2) F) 1 := by
      have h1 := hmem h y
      rw [TauCeti.lie_singleSubSingle_single_swap (by decide) 1] at h1
      have h2' := (LieAlgebra.derivedSeries F _ 1).smul_mem (-(2 : F)⁻¹) h1
      rw [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ h2, one_smul] at h2'
      exact h2'
    have hdecomp : z = z.val 0 1 • x + z.val 1 0 • y + z.val 0 0 • h := by
      apply Subtype.ext; ext i j
      have htr := TauCeti.val_one_one_eq_neg_val_zero_zero z
      fin_cases i <;> fin_cases j <;> simp [x, y, h, htr]
    rw [hdecomp]
    exact (LieAlgebra.derivedSeries F _ 1).add_mem
      ((LieAlgebra.derivedSeries F _ 1).add_mem
        ((LieAlgebra.derivedSeries F _ 1).smul_mem _ hx)
        ((LieAlgebra.derivedSeries F _ 1).smul_mem _ hy))
      ((LieAlgebra.derivedSeries F _ 1).smul_mem _ hh)

private lemma fin3_exists_third {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact absurd rfl hij
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact absurd rfl hij

private lemma fin3_exhaustive {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (p : Fin 3) : p = i ∨ p = j ∨ p = k := by
  have hp := p.isLt; have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
  have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
  by_cases h1 : p.val = i.val
  · exact Or.inl (Fin.ext h1)
  · by_cases h2 : p.val = j.val
    · exact Or.inr (Or.inl (Fin.ext h2))
    · exact Or.inr (Or.inr (Fin.ext (by omega)))

/-- **Exercise 2.6** (Humphreys p. 10): `sl(3, F)` is simple if and only if `char F ≠ 3`
(holds in all characteristics, including `char F = 2`). -/
theorem exercise_2_6 :
    LieAlgebra.IsSimple F (LieAlgebra.SpecialLinear.sl (Fin 3) F) ↔ ringChar F ≠ 3 := by
  have h3_iff : (3 : F) ≠ 0 ↔ ringChar F ≠ 3 := by
    have h3c : ((3 : ℕ) : F) = (3 : F) := by norm_num
    rw [← h3c, ne_eq, CharP.cast_eq_zero_iff F (ringChar F) 3]
    constructor
    · intro h h3; exact h (by rw [h3])
    · intro h hdvd
      rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
      · exact h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
      · rw [h0, zero_dvd_iff] at hdvd; omega
  rw [← h3_iff]
  constructor
  · intro hS h3
    have hdiv : ringChar F ∣ 3 := (CharP.cast_eq_zero_iff F (ringChar F) 3).mp h3
    have hI : (1 : Matrix (Fin 3) (Fin 3) F) ∈ LieAlgebra.SpecialLinear.sl (Fin 3) F := by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_one, Fintype.card_fin]
      exact h3
    let u : LieAlgebra.SpecialLinear.sl (Fin 3) F := ⟨1, hI⟩
    have hu_cent : u ∈ LieAlgebra.center F (LieAlgebra.SpecialLinear.sl (Fin 3) F) :=
      ((exercise_2_3_sl (F := F) 3).2.1 hdiv u).mpr ⟨1, (one_smul F _).symm⟩
    have hu0 : u = 0 := by
      have hbot := (simple_center_eq_bot_and_derived_eq_top (F := F)
        (L := LieAlgebra.SpecialLinear.sl (Fin 3) F)).1
      rwa [hbot, LieSubmodule.mem_bot] at hu_cent
    have := congrArg (fun M : LieAlgebra.SpecialLinear.sl (Fin 3) F => M.val 0 0) hu0
    simp [u] at this
  · intro h3
    -- Non-abelian: `[E₀₁, E₁₀] = E₀₀ - E₁₁ ≠ 0`.
    have hnonab : ¬ IsLieAbelian (LieAlgebra.SpecialLinear.sl (Fin 3) F) := by
      intro hab
      have h0 := hab.trivial
        (LieAlgebra.SpecialLinear.single (0 : Fin 3) 1 (by decide) (1 : F))
        (LieAlgebra.SpecialLinear.single (1 : Fin 3) 0 (by decide) (1 : F))
      rw [TauCeti.lie_single_single_eq_singleSubSingle (by decide) 1] at h0
      exact TauCeti.singleSubSingle_ne_zero (R := F) (i := (0 : Fin 3)) (j := 1)
        (by decide) one_ne_zero h0
    -- Helper 1: if an ideal `I` contains any off-diagonal matrix unit `E_{ij}` (`i ≠ j`), then `I = ⊤`.
    have htop_of_single : ∀ (I : LieIdeal F (LieAlgebra.SpecialLinear.sl (Fin 3) F))
        {i j : Fin 3} (hij : i ≠ j),
        LieAlgebra.SpecialLinear.single i j hij (1 : F) ∈ I → I = ⊤ := by
      intro I i j hij hEij
      obtain ⟨k, hki, hkj⟩ := fin3_exists_third hij
      have hstep : ∀ {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
          LieAlgebra.SpecialLinear.single a b hab (1 : F) ∈ I →
            LieAlgebra.SpecialLinear.single a c hac (1 : F) ∈ I := by
        intro a b c hab hbc hac hmem
        have hbr : ⁅LieAlgebra.SpecialLinear.single b c hbc (1 : F),
            LieAlgebra.SpecialLinear.single a b hab (1 : F)⁆ =
            -(LieAlgebra.SpecialLinear.single a c hac (1 : F)) := by
          apply Subtype.ext
          rw [LieSubalgebra.coe_bracket, NegMemClass.coe_neg,
            LieAlgebra.SpecialLinear.val_single, LieAlgebra.SpecialLinear.val_single,
            LieAlgebra.SpecialLinear.val_single, Matrix.lie_single_single]
          simp [hac.symm]
        have hmem' : ⁅LieAlgebra.SpecialLinear.single b c hbc (1 : F),
            LieAlgebra.SpecialLinear.single a b hab (1 : F)⁆ ∈ I := I.lie_mem hmem
        rw [hbr] at hmem'
        simpa using I.neg_mem hmem'
      have hstepL : ∀ {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
          LieAlgebra.SpecialLinear.single b c hbc (1 : F) ∈ I →
            LieAlgebra.SpecialLinear.single a c hac (1 : F) ∈ I := by
        intro a b c hab hbc hac hmem
        have hbr : ⁅LieAlgebra.SpecialLinear.single a b hab (1 : F),
            LieAlgebra.SpecialLinear.single b c hbc (1 : F)⁆ =
            LieAlgebra.SpecialLinear.single a c hac (1 : F) := by
          apply Subtype.ext
          rw [LieSubalgebra.coe_bracket, LieAlgebra.SpecialLinear.val_single,
            LieAlgebra.SpecialLinear.val_single, LieAlgebra.SpecialLinear.val_single,
            Matrix.lie_single_single]
          simp [hac.symm]
        exact hbr ▸ I.lie_mem hmem
      -- From `E_{ij}` generate all 6 off-diagonal units: `ik`, `kj`, `ji`, `jk`, `ki`.
      have hEik : LieAlgebra.SpecialLinear.single i k hki.symm (1 : F) ∈ I :=
        hstep hij hkj.symm hki.symm hEij
      have hEkj : LieAlgebra.SpecialLinear.single k j hkj (1 : F) ∈ I :=
        hstepL hki hij hkj hEij
      have hEjk : LieAlgebra.SpecialLinear.single j k hkj.symm (1 : F) ∈ I :=
        hstepL hij.symm hki.symm hkj.symm hEik
      have hEji : LieAlgebra.SpecialLinear.single j i hij.symm (1 : F) ∈ I :=
        hstep hkj.symm hki hij.symm hEjk
      have hEki : LieAlgebra.SpecialLinear.single k i hki (1 : F) ∈ I :=
        hstep hkj hij.symm hki hEkj
      have hall_off : ∀ (p q : Fin 3) (hpq : p ≠ q),
          LieAlgebra.SpecialLinear.single p q hpq (1 : F) ∈ I := by
        intro p q hpq
        have hp := fin3_exhaustive hij hki hkj p
        have hq := fin3_exhaustive hij hki hkj q
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact absurd rfl hpq
        · exact hEij
        · exact hEik
        · exact hEji
        · exact absurd rfl hpq
        · exact hEjk
        · exact hEki
        · exact hEkj
        · exact absurd rfl hpq
      -- Now all diagonal differences `E_{pp} - E_{qq}` are brackets `[E_{pq}, E_{qp}] ∈ I`.
      have hall_diag : ∀ p q : Fin 3,
          LieAlgebra.SpecialLinear.singleSubSingle p q (1 : F) ∈ I := by
        intro p q
        by_cases hpq : p = q
        · subst hpq
          have : LieAlgebra.SpecialLinear.singleSubSingle p p (1 : F) = 0 := by
            apply Subtype.ext; simp
          rw [this]; exact I.zero_mem
        · rw [← TauCeti.lie_single_single_eq_singleSubSingle hpq 1]
          exact I.lie_mem (hall_off q p (Ne.symm hpq))
      -- Use `TauCeti.mem_of_trace_eq_zero_of_single_mem` on the image of `I` in `Matrix (Fin 3) (Fin 3) F`.
      rw [eq_top_iff]
      intro A _
      let N : Submodule F (Matrix (Fin 3) (Fin 3) F) :=
        I.toSubmodule.map (LieAlgebra.SpecialLinear.sl (Fin 3) F).toSubmodule.subtype
      have hAN : A.val ∈ N := by
        refine TauCeti.mem_of_trace_eq_zero_of_single_mem ?_ ?_ A.2
        · intro p q hpq c
          refine ⟨c • LieAlgebra.SpecialLinear.single p q hpq 1, I.smul_mem c (hall_off p q hpq), ?_⟩
          simp [Matrix.smul_single]
        · intro p q c
          refine ⟨c • LieAlgebra.SpecialLinear.singleSubSingle p q 1, I.smul_mem c (hall_diag p q), ?_⟩
          simp [Matrix.smul_single, smul_sub]
      obtain ⟨B, hBI, hBA⟩ := hAN
      have hBeq : B = A := Subtype.ext hBA
      exact hBeq ▸ hBI
    -- Now prove `IsSimple`.
    refine ⟨fun I => ?_, hnonab⟩
    by_cases hI : I = ⊥
    · exact Or.inl hI
    right
    obtain ⟨X, hXI, hX0⟩ : ∃ X ∈ I, X ≠ 0 := by
      by_contra hall; push Not at hall
      exact hI ((LieSubmodule.eq_bot_iff I).mpr hall)
    -- Case A: `X` has a nonzero off-diagonal entry `X.val i j ≠ 0` (`i ≠ j`).
    by_cases hoff : ∃ i j : Fin 3, i ≠ j ∧ X.val i j ≠ 0
    · obtain ⟨i, j, hij, hXij⟩ := hoff
      by_cases h2 : (2 : F) ≠ 0
      · -- In `char ≠ 2`: `[E_{ji}, [E_{ji}, X]] = (-2 * X_{ij}) • E_{ji} ∈ I`.
        have hbr : ⁅LieAlgebra.SpecialLinear.single j i hij.symm (1 : F),
            ⁅LieAlgebra.SpecialLinear.single j i hij.symm (1 : F), X⁆⁆ =
            (-2 * X.val i j) • LieAlgebra.SpecialLinear.single j i hij.symm (1 : F) := by
          apply Subtype.ext
          have hEsq : Matrix.single j i (1 : F) * Matrix.single j i (1 : F) = 0 := by
            ext p q; rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun r _ => ?_
            by_cases hr : i = r
            · subst hr; simp [Matrix.single_apply, hij.symm]
            · simp [Matrix.single_apply, hr]
          have hEXE : Matrix.single j i (1 : F) * X.val * Matrix.single j i (1 : F) =
              X.val i j • Matrix.single j i (1 : F) := by
            ext p q
            simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single i]
              · by_cases hp : j = p <;> by_cases hq : i = q <;> simp [hp, hq]
              · intro r _ hri; simp [Ne.symm hri]
              · intro h; exact absurd (Finset.mem_univ i) h
            · intro r _ hrj; simp [Ne.symm hrj]
            · intro h; exact absurd (Finset.mem_univ j) h
          change Matrix.single j i (1 : F) *
              (Matrix.single j i (1 : F) * X.val - X.val * Matrix.single j i (1 : F)) -
              (Matrix.single j i (1 : F) * X.val - X.val * Matrix.single j i (1 : F)) *
              Matrix.single j i (1 : F) =
              (-2 * X.val i j) • Matrix.single j i (1 : F)
          rw [mul_sub, sub_mul, ← Matrix.mul_assoc, hEsq, Matrix.zero_mul,
            Matrix.mul_assoc X.val, hEsq, Matrix.mul_zero, zero_sub, sub_zero,
            ← Matrix.mul_assoc, hEXE]
          ext p q
          simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        have hmem := hbr ▸ I.lie_mem (I.lie_mem hXI)
        have hcoeff : (-2 * X.val i j : F) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2) hXij
        have hunit : LieAlgebra.SpecialLinear.single j i hij.symm (1 : F) ∈ I := by
          have := I.smul_mem (-2 * X.val i j)⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at this
        exact htop_of_single I hij.symm hunit
      · -- In `char = 2`: pick third index `k`; then `[h_{jk}, [h_{ik}, X]] = X_{ij} E_{ij} + X_{ji} E_{ji}`,
        -- and bracketing with `E_{jk}` gives `X_{ij} • E_{ik} ∈ I`.
        push Not at h2
        obtain ⟨k, hki, hkj⟩ := fin3_exists_third hij
        let hik := LieAlgebra.SpecialLinear.singleSubSingle i k (1 : F)
        let hjk := LieAlgebra.SpecialLinear.singleSubSingle j k (1 : F)
        let Z := ⁅hjk, ⁅hik, X⁆⁆
        have hZI : Z ∈ I := I.lie_mem (I.lie_mem hXI)
        have hZval : ∀ p q : Fin 3, Z.val p q =
            if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then X.val p q else 0 := by
          have hhik_diag : (hik : Matrix (Fin 3) (Fin 3) F) ∈ TauCeti.diagonalCartan F (Fin 3) := by
            intro a b hab
            simp only [hik, LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.sub_apply,
              Matrix.single_apply]
            have h1 : ¬ (i = a ∧ i = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
            have h2' : ¬ (k = a ∧ k = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
            simp [h1, h2']
          have hhjk_diag : (hjk : Matrix (Fin 3) (Fin 3) F) ∈ TauCeti.diagonalCartan F (Fin 3) := by
            intro a b hab
            simp only [hjk, LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.sub_apply,
              Matrix.single_apply]
            have h1 : ¬ (j = a ∧ j = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
            have h2' : ¬ (k = a ∧ k = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
            simp [h1, h2']
          intro p q
          simp only [Z, LieSubalgebra.coe_bracket]
          rw [TauCeti.lie_apply_of_mem_diagonalCartan hhjk_diag,
            TauCeti.lie_apply_of_mem_diagonalCartan hhik_diag]
          have hp_cases := fin3_exhaustive hij hki hkj p
          have hq_cases := fin3_exhaustive hij hki hkj q
          have hneg1 : (-1 : F) = 1 := by linear_combination -h2
          rcases hp_cases with rfl | rfl | rfl <;> rcases hq_cases with rfl | rfl | rfl <;>
            simp [hik, hjk, hij, hij.symm, hki, hki.symm, hkj, hkj.symm, hneg1]
        have hbr : ⁅LieAlgebra.SpecialLinear.single j k hkj.symm (1 : F), Z⁆ =
            X.val i j • LieAlgebra.SpecialLinear.single i k hki.symm (1 : F) := by
          apply Subtype.ext; ext p q
          simp only [LieSubalgebra.coe_bracket, LieAlgebra.SpecialLinear.val_single,
            LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply,
            Matrix.single_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
          have h1 : ∑ r : Fin 3, (if j = p ∧ k = r then (1 : F) else 0) * Z.val r q = 0 := by
            rw [Finset.sum_eq_single k]
            · simp only [and_true, hZval k q, hki, hkj, false_and, or_self, ↓reduceIte, mul_zero]
            · intro r _ hrk; simp [Ne.symm hrk]
            · intro h; exact absurd (Finset.mem_univ k) h
          have h2' : ∑ r : Fin 3, Z.val p r * (if j = r ∧ k = q then (1 : F) else 0) =
              if i = p ∧ k = q then X.val i j else 0 := by
            rw [Finset.sum_eq_single j]
            · simp only [true_and, hZval p j]
              by_cases hp : i = p
              · subst hp; by_cases hq : k = q <;> simp [hq]
              · have hp' : p ≠ i := Ne.symm hp
                simp [hp, hp', hij.symm]
            · intro r _ hrj; simp [Ne.symm hrj]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [h1, h2', zero_sub]
          by_cases h : i = p ∧ k = q
          · rcases h with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte, mul_one]
            linear_combination -(X.val i j * h2)
          · simp [h]
        have hmem := hbr ▸ I.lie_mem hZI
        have hunit : LieAlgebra.SpecialLinear.single i k hki.symm (1 : F) ∈ I := by
          have := I.smul_mem (X.val i j)⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ hXij, one_smul] at this
        exact htop_of_single I hki.symm hunit
    · -- Case B: `X` is diagonal and nonzero; since `char F ≠ 3` and `tr X = 0`, two diagonal
      -- entries differ, so `[X, E_{ij}] = (X_{ii} - X_{jj}) • E_{ij} ∈ I`.
      push Not at hoff
      have hXdiag : X.val.IsDiag := fun i j hij => hoff i j hij
      have hdiff : ∃ i j : Fin 3, i ≠ j ∧ X.val i i - X.val j j ≠ 0 := by
        by_contra hall
        push Not at hall
        have h01 : X.val 0 0 = X.val 1 1 := sub_eq_zero.mp (hall 0 1 (by decide))
        have h02 : X.val 0 0 = X.val 2 2 := sub_eq_zero.mp (hall 0 2 (by decide))
        have htr : X.val 0 0 + X.val 1 1 + X.val 2 2 = 0 := by
          have hXtr : X.val.trace = 0 := LieAlgebra.SpecialLinear.mem_sl_iff.mp X.2
          simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, add_assoc] using hXtr
        have h3x : (3 : F) * X.val 0 0 = 0 := by
          rw [← h01, ← h02] at htr
          linear_combination htr
        have hx00 : X.val 0 0 = 0 := (mul_eq_zero.mp h3x).resolve_left h3
        apply hX0
        apply Subtype.ext; ext p q
        fin_cases p <;> fin_cases q <;>
          simp [hx00, ← h01, ← h02, hoff]
      obtain ⟨i, j, hij, hne⟩ := hdiff
      have hbr : ⁅X, LieAlgebra.SpecialLinear.single i j hij (1 : F)⁆ =
          (X.val i i - X.val j j) • LieAlgebra.SpecialLinear.single i j hij (1 : F) := by
        apply Subtype.ext; ext p q
        rw [LieSubalgebra.coe_bracket,
          TauCeti.lie_apply_of_mem_diagonalCartan
            (TauCeti.mem_diagonalCartan_iff_isDiag.mpr hXdiag)]
        by_cases hpq : i = p ∧ j = q
        · rcases hpq with ⟨rfl, rfl⟩; simp
        · simp [hpq]
      have hmem : (X.val i i - X.val j j) • LieAlgebra.SpecialLinear.single i j hij (1 : F) ∈ I := by
        rw [← hbr, ← lie_skew]
        exact I.neg_mem (I.lie_mem hXI)
      have hunit : LieAlgebra.SpecialLinear.single i j hij (1 : F) ∈ I := by
        have := I.smul_mem (X.val i i - X.val j j)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      exact htop_of_single I hij hunit

/-- **Exercise 2.7** (Humphreys p. 10): In `gl(n, F)`, `t(n, F)` and `d(n, F)` are
self-normalizing, whereas `n(n, F)` has normalizer `t(n, F)`. -/
theorem exercise_2_7 (n : ℕ) :
    (upperTriangularLie n F).normalizer = upperTriangularLie n F ∧
      (diagonalLie n F).normalizer = diagonalLie n F ∧
      (strictUpperTriangularLie n F).normalizer = upperTriangularLie n F := by
  refine ⟨TauCeti.upperTriangular_normalizer_eq_self F (Fin n),
    TauCeti.diagonalCartan_normalizer_eq_self F (Fin n), ?_⟩
  apply le_antisymm
  · intro X hX
    rw [TauCeti.mem_upperTriangular_iff]
    intro i j hji
    have hEji : Matrix.single j i (1 : F) ∈ strictUpperTriangularLie n F :=
      TauCeti.single_mem_strictUpperTriangular hji 1
    have hbr := (LieSubalgebra.mem_normalizer_iff _ X).mp hX _ hEji
    have hdiag := TauCeti.apply_diag_eq_zero_of_mem_strictUpperTriangular hbr i
    have hcalc : ⁅X, Matrix.single j i (1 : F)⁆ i i = X i j := by
      simp only [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.single_apply]
      simp [hji.ne]
    rwa [hcalc] at hdiag
  · intro X hX
    rw [LieSubalgebra.mem_normalizer_iff]
    intro Y hY
    exact TauCeti.lie_mem_strictUpperTriangular hX
      (TauCeti.strictUpperTriangular_le_upperTriangular hY)

/-- The diagonal subalgebra of any matrix Lie subalgebra `L ≤ gl(n, F)`. -/
def classicalDiagonal {n : Type*} [Fintype n] [DecidableEq n]
    (L : LieSubalgebra F (Matrix n n F)) : LieSubalgebra F L :=
  (TauCeti.diagonalCartan F n).comap L.incl

@[simp]
theorem mem_classicalDiagonal_iff {n : Type*} [Fintype n] [DecidableEq n]
    {L : LieSubalgebra F (Matrix n n F)} {X : L} :
    X ∈ classicalDiagonal L ↔ (X : Matrix n n F).IsDiag :=
  Iff.rfl

/-- **Exercise 2.8** (Humphreys p. 10, `char F = 0`, in fact `char F ≠ 2`):
In each classical linear Lie algebra `A_ℓ, B_ℓ, C_ℓ, D_ℓ` (`ℓ ≥ 1`), the diagonal matrices form a
self-normalizing Lie subalgebra. -/
theorem exercise_2_8_typeA {ℓ : ℕ} (h2 : (2 : F) ≠ 0) :
    (classicalDiagonal (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F)).normalizer =
      classicalDiagonal (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) := by
  refine le_antisymm (fun X hX => ?_) (classicalDiagonal _).le_normalizer
  rw [mem_classicalDiagonal_iff]
  intro i j hij
  let H : LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F :=
    LieAlgebra.SpecialLinear.singleSubSingle i j (1 : F)
  have hHdiag : H ∈ classicalDiagonal (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) := by
    rw [mem_classicalDiagonal_iff]
    intro a b hab
    simp only [H, LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.sub_apply,
      Matrix.single_apply]
    have h1 : ¬ (i = a ∧ i = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
    have h2' : ¬ (j = a ∧ j = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
    simp [h1, h2']
  have hbr := (LieSubalgebra.mem_normalizer_iff' _ X).mp hX H hHdiag
  have hbr0 : (⁅H, X⁆).val i j = 0 := hbr hij
  have hcalc : (⁅H, X⁆).val i j = 2 * X.val i j := by
    have hHmem : H.val ∈ TauCeti.diagonalCartan F (Fin (ℓ + 1)) := hHdiag
    rw [LieSubalgebra.coe_bracket, TauCeti.lie_apply_of_mem_diagonalCartan hHmem]
    have hHval : H.val i i - H.val j j = 2 := by
      simp [H, hij, hij.symm]; ring
    rw [hHval]
  rw [hcalc] at hbr0
  exact (mul_eq_zero.mp hbr0).resolve_left h2

theorem exercise_2_8_typeC {ℓ : ℕ} (h2 : (2 : F) ≠ 0) :
    (classicalDiagonal (LieAlgebra.Symplectic.sp (Fin ℓ) F)).normalizer =
      classicalDiagonal (LieAlgebra.Symplectic.sp (Fin ℓ) F) := by
  refine le_antisymm (fun X hX => ?_) (classicalDiagonal _).le_normalizer
  rw [mem_classicalDiagonal_iff]
  have hdiagH : ∀ i : Fin ℓ,
      let M : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) F :=
        Matrix.fromBlocks (Matrix.single i i 1) 0 0 (-Matrix.single i i 1)
      M ∈ LieAlgebra.Symplectic.sp (Fin ℓ) F ∧ M.IsDiag := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [mem_sp_fromBlocks_iff]
      refine ⟨by simp, by simp, ?_⟩
      ext a b; simp [Matrix.single_apply, and_comm]
    · intro a b hab
      cases a <;> cases b <;> simp [Matrix.single_apply] at hab ⊢
      · intro h1 h2'; exact absurd (h1.symm.trans h2') hab
      · intro h1 h2'; exact absurd (h1.symm.trans h2') hab
  intro a b hab
  cases a with
  | inl i =>
    let H : LieAlgebra.Symplectic.sp (Fin ℓ) F := ⟨_, (hdiagH i).1⟩
    have hbr := (LieSubalgebra.mem_normalizer_iff' _ X).mp hX H (hdiagH i).2
    have hbr0 : (⁅H, X⁆).val (Sum.inl i) b = 0 := hbr hab
    rw [LieSubalgebra.coe_bracket,
      TauCeti.lie_apply_of_mem_diagonalCartan
        (TauCeti.mem_diagonalCartan_iff_isDiag.mpr (hdiagH i).2)] at hbr0
    cases b with
    | inl j =>
      have hij : i ≠ j := fun h => hab (congrArg Sum.inl h)
      have hHval : H.val (Sum.inl i) (Sum.inl i) - H.val (Sum.inl j) (Sum.inl j) = 1 := by
        simp [H, hij]
      rw [hHval, one_mul] at hbr0; exact hbr0
    | inr j =>
      by_cases hij : i = j
      · subst hij
        have hHval : H.val (Sum.inl i) (Sum.inl i) - H.val (Sum.inr i) (Sum.inr i) = 2 := by
          simp [H]; ring
        rw [hHval] at hbr0
        exact (mul_eq_zero.mp hbr0).resolve_left h2
      · have hHval : H.val (Sum.inl i) (Sum.inl i) - H.val (Sum.inr j) (Sum.inr j) = 1 := by
          simp [H, hij]
        rw [hHval, one_mul] at hbr0; exact hbr0
  | inr i =>
    let H : LieAlgebra.Symplectic.sp (Fin ℓ) F := ⟨_, (hdiagH i).1⟩
    have hbr := (LieSubalgebra.mem_normalizer_iff' _ X).mp hX H (hdiagH i).2
    have hbr0 : (⁅H, X⁆).val (Sum.inr i) b = 0 := hbr hab
    rw [LieSubalgebra.coe_bracket,
      TauCeti.lie_apply_of_mem_diagonalCartan
        (TauCeti.mem_diagonalCartan_iff_isDiag.mpr (hdiagH i).2)] at hbr0
    cases b with
    | inl j =>
      by_cases hij : i = j
      · subst hij
        have hHval : H.val (Sum.inr i) (Sum.inr i) - H.val (Sum.inl i) (Sum.inl i) = -2 := by
          simp [H]; ring
        rw [hHval] at hbr0
        exact (mul_eq_zero.mp hbr0).resolve_left (neg_ne_zero.mpr h2)
      · have hHval : H.val (Sum.inr i) (Sum.inr i) - H.val (Sum.inl j) (Sum.inl j) = -1 := by
          simp [H, hij]
        rw [hHval, neg_one_mul, neg_eq_zero] at hbr0; exact hbr0
    | inr j =>
      have hij : i ≠ j := fun h => hab (congrArg Sum.inr h)
      have hHval : H.val (Sum.inr i) (Sum.inr i) - H.val (Sum.inr j) (Sum.inr j) = -1 := by
        simp [H, hij]
      rw [hHval, neg_one_mul, neg_eq_zero] at hbr0; exact hbr0

theorem exercise_2_8_typeD {ℓ : ℕ} (h2 : (2 : F) ≠ 0) :
    (classicalDiagonal (LieAlgebra.Orthogonal.typeD (Fin ℓ) F)).normalizer =
      classicalDiagonal (LieAlgebra.Orthogonal.typeD (Fin ℓ) F) := by
  refine le_antisymm (fun X hX => ?_) (classicalDiagonal _).le_normalizer
  rw [mem_classicalDiagonal_iff]
  have hdiagH : ∀ i : Fin ℓ,
      let M : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) F :=
        Matrix.fromBlocks (Matrix.single i i 1) 0 0 (-Matrix.single i i 1)
      M ∈ LieAlgebra.Orthogonal.typeD (Fin ℓ) F ∧ M.IsDiag := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [mem_typeD_fromBlocks_iff]
      refine ⟨by simp, by simp, by simp⟩
    · intro a b hab
      cases a <;> cases b <;> simp [Matrix.single_apply] at hab ⊢
      · intro h1 h2'; exact absurd (h1.symm.trans h2') hab
      · intro h1 h2'; exact absurd (h1.symm.trans h2') hab
  intro a b hab
  cases a with
  | inl i =>
    let H : LieAlgebra.Orthogonal.typeD (Fin ℓ) F := ⟨_, (hdiagH i).1⟩
    have hbr := (LieSubalgebra.mem_normalizer_iff' _ X).mp hX H (hdiagH i).2
    have hbr0 : (⁅H, X⁆).val (Sum.inl i) b = 0 := hbr hab
    rw [LieSubalgebra.coe_bracket,
      TauCeti.lie_apply_of_mem_diagonalCartan
        (TauCeti.mem_diagonalCartan_iff_isDiag.mpr (hdiagH i).2)] at hbr0
    cases b with
    | inl j =>
      have hij : i ≠ j := fun h => hab (congrArg Sum.inl h)
      have hHval : H.val (Sum.inl i) (Sum.inl i) - H.val (Sum.inl j) (Sum.inl j) = 1 := by
        simp [H, hij]
      rw [hHval, one_mul] at hbr0; exact hbr0
    | inr j =>
      by_cases hij : i = j
      · subst hij
        have hHval : H.val (Sum.inl i) (Sum.inl i) - H.val (Sum.inr i) (Sum.inr i) = 2 := by
          simp [H]; ring
        rw [hHval] at hbr0
        exact (mul_eq_zero.mp hbr0).resolve_left h2
      · have hHval : H.val (Sum.inl i) (Sum.inl i) - H.val (Sum.inr j) (Sum.inr j) = 1 := by
          simp [H, hij]
        rw [hHval, one_mul] at hbr0; exact hbr0
  | inr i =>
    let H : LieAlgebra.Orthogonal.typeD (Fin ℓ) F := ⟨_, (hdiagH i).1⟩
    have hbr := (LieSubalgebra.mem_normalizer_iff' _ X).mp hX H (hdiagH i).2
    have hbr0 : (⁅H, X⁆).val (Sum.inr i) b = 0 := hbr hab
    rw [LieSubalgebra.coe_bracket,
      TauCeti.lie_apply_of_mem_diagonalCartan
        (TauCeti.mem_diagonalCartan_iff_isDiag.mpr (hdiagH i).2)] at hbr0
    cases b with
    | inl j =>
      by_cases hij : i = j
      · subst hij
        have hHval : H.val (Sum.inr i) (Sum.inr i) - H.val (Sum.inl i) (Sum.inl i) = -2 := by
          simp [H]; ring
        rw [hHval] at hbr0
        exact (mul_eq_zero.mp hbr0).resolve_left (neg_ne_zero.mpr h2)
      · have hHval : H.val (Sum.inr i) (Sum.inr i) - H.val (Sum.inl j) (Sum.inl j) = -1 := by
          simp [H, hij]
        rw [hHval, neg_one_mul, neg_eq_zero] at hbr0; exact hbr0
    | inr j =>
      have hij : i ≠ j := fun h => hab (congrArg Sum.inr h)
      have hHval : H.val (Sum.inr i) (Sum.inr i) - H.val (Sum.inr j) (Sum.inr j) = -1 := by
        simp [H, hij]
      rw [hHval, neg_one_mul, neg_eq_zero] at hbr0; exact hbr0

theorem exercise_2_8_typeB {ℓ : ℕ} (h2 : (2 : F) ≠ 0) :
    (classicalDiagonal (humphreysTypeB ℓ F)).normalizer =
      classicalDiagonal (humphreysTypeB ℓ F) := by
  refine le_antisymm (fun X hX => ?_) (classicalDiagonal _).le_normalizer
  rw [mem_classicalDiagonal_iff]
  have hdiagH : ∀ i : Fin ℓ,
      let D : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) F :=
        Matrix.fromBlocks (Matrix.single i i 1) 0 0 (-Matrix.single i i 1)
      let M : Matrix (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) F :=
        Matrix.fromBlocks 0 0 0 D
      M ∈ humphreysTypeB ℓ F ∧ M.IsDiag := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [mem_humphreysTypeB_fromBlocks_iff]
      refine ⟨by simp, by simp, ?_⟩
      rw [mem_typeD_fromBlocks_iff]
      refine ⟨by simp, by simp, by simp⟩
    · intro a b hab
      cases a with
      | inl _ => cases b with
        | inl _ => exact absurd rfl hab
        | inr _ => simp
      | inr a' => cases b with
        | inl _ => simp
        | inr b' =>
          have hab' : a' ≠ b' := fun h => hab (congrArg Sum.inr h)
          cases a' <;> cases b' <;> simp [Matrix.single_apply] at hab' ⊢
          · intro h1 h2'; exact absurd (h1.symm.trans h2') hab'
          · intro h1 h2'; exact absurd (h1.symm.trans h2') hab'
  intro a b hab
  cases a with
  | inl u =>
    cases b with
    | inl v => exact absurd (Subsingleton.elim u v ▸ rfl) hab
    | inr b' =>
      cases b' with
      | inl i =>
        let H : humphreysTypeB ℓ F := ⟨_, (hdiagH i).1⟩
        have hbr := (LieSubalgebra.mem_normalizer_iff' _ X).mp hX H (hdiagH i).2
        have hbr0 : (⁅H, X⁆).val (Sum.inl u) (Sum.inr (Sum.inl i)) = 0 := hbr hab
        rw [LieSubalgebra.coe_bracket,
          TauCeti.lie_apply_of_mem_diagonalCartan
            (TauCeti.mem_diagonalCartan_iff_isDiag.mpr (hdiagH i).2)] at hbr0
        have hHval : H.val (Sum.inl u) (Sum.inl u) -
            H.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) = -1 := by
          simp [H]
        rw [hHval, neg_one_mul, neg_eq_zero] at hbr0; exact hbr0
      | inr i =>
        let H : humphreysTypeB ℓ F := ⟨_, (hdiagH i).1⟩
        have hbr := (LieSubalgebra.mem_normalizer_iff' _ X).mp hX H (hdiagH i).2
        have hbr0 : (⁅H, X⁆).val (Sum.inl u) (Sum.inr (Sum.inr i)) = 0 := hbr hab
        rw [LieSubalgebra.coe_bracket,
          TauCeti.lie_apply_of_mem_diagonalCartan
            (TauCeti.mem_diagonalCartan_iff_isDiag.mpr (hdiagH i).2)] at hbr0
        have hHval : H.val (Sum.inl u) (Sum.inl u) -
            H.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) = 1 := by
          simp [H]
        rw [hHval, one_mul] at hbr0; exact hbr0
  | inr a' =>
    cases a' with
    | inl i =>
      let H : humphreysTypeB ℓ F := ⟨_, (hdiagH i).1⟩
      have hbr := (LieSubalgebra.mem_normalizer_iff' _ X).mp hX H (hdiagH i).2
      have hbr0 : (⁅H, X⁆).val (Sum.inr (Sum.inl i)) b = 0 := hbr hab
      rw [LieSubalgebra.coe_bracket,
        TauCeti.lie_apply_of_mem_diagonalCartan
          (TauCeti.mem_diagonalCartan_iff_isDiag.mpr (hdiagH i).2)] at hbr0
      cases b with
      | inl u =>
        have hHval : H.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) -
            H.val (Sum.inl u) (Sum.inl u) = 1 := by simp [H]
        rw [hHval, one_mul] at hbr0; exact hbr0
      | inr b' =>
        cases b' with
        | inl j =>
          have hij : i ≠ j := fun h => hab (congrArg (Sum.inr ∘ Sum.inl) h)
          have hHval : H.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) -
              H.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) = 1 := by
            simp [H, hij]
          rw [hHval, one_mul] at hbr0; exact hbr0
        | inr j =>
          by_cases hij : i = j
          · subst hij
            have hHval : H.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) -
                H.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) = 2 := by
              simp [H]; ring
            rw [hHval] at hbr0; exact (mul_eq_zero.mp hbr0).resolve_left h2
          · have hHval : H.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) -
                H.val (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j)) = 1 := by
              simp [H, hij]
            rw [hHval, one_mul] at hbr0; exact hbr0
    | inr i =>
      let H : humphreysTypeB ℓ F := ⟨_, (hdiagH i).1⟩
      have hbr := (LieSubalgebra.mem_normalizer_iff' _ X).mp hX H (hdiagH i).2
      have hbr0 : (⁅H, X⁆).val (Sum.inr (Sum.inr i)) b = 0 := hbr hab
      rw [LieSubalgebra.coe_bracket,
        TauCeti.lie_apply_of_mem_diagonalCartan
          (TauCeti.mem_diagonalCartan_iff_isDiag.mpr (hdiagH i).2)] at hbr0
      cases b with
      | inl u =>
        have hHval : H.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) -
            H.val (Sum.inl u) (Sum.inl u) = -1 := by simp [H]
        rw [hHval, neg_one_mul, neg_eq_zero] at hbr0; exact hbr0
      | inr b' =>
        cases b' with
        | inl j =>
          by_cases hij : i = j
          · subst hij
            have hHval : H.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) -
                H.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) = -2 := by
              simp [H]; ring
            rw [hHval] at hbr0
            exact (mul_eq_zero.mp hbr0).resolve_left (neg_ne_zero.mpr h2)
          · have hHval : H.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) -
                H.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) = -1 := by
              simp [H, hij]
            rw [hHval, neg_one_mul, neg_eq_zero] at hbr0; exact hbr0
        | inr j =>
          have hij : i ≠ j := fun h => hab (congrArg (Sum.inr ∘ Sum.inr) h)
          have hHval : H.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) -
              H.val (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j)) = -1 := by
            simp [H, hij]
          rw [hHval, neg_one_mul, neg_eq_zero] at hbr0; exact hbr0

/-- **Exercise 2.8** (combined characteristic-zero statement for all four classical families). -/
theorem exercise_2_8 [CharZero F] (ℓ : ℕ) :
    (classicalDiagonal (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F)).normalizer =
        classicalDiagonal (LieAlgebra.SpecialLinear.sl (Fin (ℓ + 1)) F) ∧
      (classicalDiagonal (humphreysTypeB ℓ F)).normalizer =
        classicalDiagonal (humphreysTypeB ℓ F) ∧
      (classicalDiagonal (LieAlgebra.Symplectic.sp (Fin ℓ) F)).normalizer =
        classicalDiagonal (LieAlgebra.Symplectic.sp (Fin ℓ) F) ∧
      (classicalDiagonal (LieAlgebra.Orthogonal.typeD (Fin ℓ) F)).normalizer =
        classicalDiagonal (LieAlgebra.Orthogonal.typeD (Fin ℓ) F) :=
  ⟨exercise_2_8_typeA two_ne_zero, exercise_2_8_typeB two_ne_zero,
    exercise_2_8_typeC two_ne_zero, exercise_2_8_typeD two_ne_zero⟩

/-- **Exercise 2.9** (Humphreys p. 10): "Prove Proposition 2.2" — satisfied by
`proposition_2_2_a_iso`, `proposition_2_2_a_factor`, `proposition_2_2_b`, and
`proposition_2_2_c` above. -/
theorem exercise_2_9 {L L' : Type*} [LieRing L] [LieAlgebra F L] [LieRing L'] [LieAlgebra F L']
    (φ : L →ₗ⁅F⁆ L') (I J : LieIdeal F L) (hIφ : I ≤ φ.ker) (hIJ : I ≤ J) :
    Nonempty ((L ⧸ φ.ker) ≃ₗ⁅F⁆ φ.range) ∧
      (∃! ψ : L ⧸ I →ₗ⁅F⁆ L', ψ.comp I.mkQ = φ) ∧
      Nonempty (((L ⧸ I) ⧸ J.map I.mkQ) ≃ₗ⁅F⁆ (L ⧸ J)) ∧
      Nonempty ((↥(I ⊔ J : LieIdeal F L) ⧸ (J.comap (I ⊔ J).incl)) ≃ₗ⁅F⁆
        (↥I ⧸ ((I ⊓ J).comap I.incl))) :=
  ⟨⟨proposition_2_2_a_iso φ⟩, proposition_2_2_a_factor φ I hIφ,
    ⟨proposition_2_2_b I J hIJ⟩, ⟨proposition_2_2_c I J⟩⟩

/-- **Exercise 2.11 (Part 1)** (Humphreys p. 10): For `L = sl(n, F)` and `g ∈ GL(n, F)`,
the map `x ↦ -g xᵀ g⁻¹` is an automorphism of `L`. -/
def exercise_2_11_aut {n : ℕ} (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    LieAlgebra.SpecialLinear.sl (Fin n) F ≃ₗ⁅F⁆ LieAlgebra.SpecialLinear.sl (Fin n) F :=
  let negTrSl : LieAlgebra.SpecialLinear.sl (Fin n) F ≃ₗ⁅F⁆
      LieAlgebra.SpecialLinear.sl (Fin n) F :=
    (TauCeti.negTransposeLieEquiv (Fin n) F).ofSubalgebras _ _ (by
      ext A
      simp only [LieSubalgebra.mem_map, LieAlgebra.SpecialLinear.mem_sl_iff]
      constructor
      · rintro ⟨B, hB, rfl⟩
        change (-(Bᵀ)).trace = 0
        rw [Matrix.trace_neg, Matrix.trace_transpose, hB, neg_zero]
      · intro hA
        refine ⟨-Aᵀ, ?_, ?_⟩
        · rw [Matrix.trace_neg, Matrix.trace_transpose, hA, neg_zero]
        · change -((-Aᵀ)ᵀ) = A; simp)
  negTrSl.trans (slConjLieEquiv g)

@[simp]
theorem coe_exercise_2_11_aut_apply {n : ℕ} (g : (Matrix (Fin n) (Fin n) F)ˣ)
    (x : LieAlgebra.SpecialLinear.sl (Fin n) F) :
    (exercise_2_11_aut g x : Matrix (Fin n) (Fin n) F) =
      -(g.val * (x : Matrix (Fin n) (Fin n) F)ᵀ * g.inv) := by
  change g.val * (-(x : Matrix (Fin n) (Fin n) F)ᵀ) * g.inv = _
  simp

/-- **Exercise 2.11 (Part 2)** (Humphreys p. 10, `[CharZero F]`): When `n = 2` and `g = 1`,
the automorphism `x ↦ -xᵀ` of `sl(2, F)` equals `σ` and is therefore inner (`∈ Int(sl(2, F))`). -/
theorem exercise_2_11_inner [CharZero F] :
    letI : LieAlgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) F) :=
      TauCeti.ratLieAlgebra F (LieAlgebra.SpecialLinear.sl (Fin 2) F)
    exercise_2_11_aut (1 : (Matrix (Fin 2) (Fin 2) F)ˣ) = sl2Sigma F ∧
      LinearMap.GeneralLinearGroup.ofLinearEquiv
          (exercise_2_11_aut (1 : (Matrix (Fin 2) (Fin 2) F)ˣ)).toLinearEquiv ∈
        TauCeti.intLieAlgebra F (LieAlgebra.SpecialLinear.sl (Fin 2) F) := by
  let _ : LieAlgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) F) :=
    TauCeti.ratLieAlgebra F (LieAlgebra.SpecialLinear.sl (Fin 2) F)
  have heq : exercise_2_11_aut (1 : (Matrix (Fin 2) (Fin 2) F)ˣ) = sl2Sigma F := by
    have ⟨hx, hy, hh⟩ := exercise_2_10 (F := F)
    set x := LieAlgebra.SpecialLinear.single (R := F) (0 : Fin 2) 1 (by decide) 1
    set y := LieAlgebra.SpecialLinear.single (R := F) (1 : Fin 2) 0 (by decide) 1
    set h := LieAlgebra.SpecialLinear.singleSubSingle (R := F) (0 : Fin 2) 1 1
    have h1x : exercise_2_11_aut (1 : (Matrix (Fin 2) (Fin 2) F)ˣ) x = -y := by
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [x, y]
    have h1y : exercise_2_11_aut (1 : (Matrix (Fin 2) (Fin 2) F)ˣ) y = -x := by
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [x, y]
    have h1h : exercise_2_11_aut (1 : (Matrix (Fin 2) (Fin 2) F)ˣ) h = -h := by
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [h]
    ext z
    have hdecomp : z = z.val 0 1 • x + z.val 1 0 • y + z.val 0 0 • h := by
      apply Subtype.ext; ext i j
      have htr := TauCeti.val_one_one_eq_neg_val_zero_zero z
      fin_cases i <;> fin_cases j <;> simp [x, y, h, htr]
    rw [hdecomp]
    simp only [map_add, map_smul, hx, hy, hh, h1x, h1y, h1h]
  exact ⟨heq, heq.symm ▸ sl2Sigma_mem_intLieAlgebra (F := F)⟩

/-- Helper for Exercise 2.12: conjugation by an `s`-orthogonal unit `g` (`gᵀ s g = s`) preserves
the skew-adjoint subalgebra `skewAdjointMatricesLieSubalgebra s`. -/
def skewAdjointConjLieEquiv {n : Type*} [Fintype n] [DecidableEq n]
    (s : Matrix n n F) (g : (Matrix n n F)ˣ)
    (horth : g.valᵀ * s * g.val = s) :
    skewAdjointMatricesLieSubalgebra s ≃ₗ⁅F⁆ skewAdjointMatricesLieSubalgebra s := by
  have hgs : g.valᵀ * s = s * g.inv := by
    calc g.valᵀ * s
        = g.valᵀ * s * (g.val * g.inv) := by rw [g.val_inv, mul_one]
      _ = (g.valᵀ * s * g.val) * g.inv := by simp only [mul_assoc]
      _ = s * g.inv := by rw [horth]
  have hsg : s * g.val = g.invᵀ * s := by
    calc s * g.val
        = (g.val * g.inv)ᵀ * s * g.val := by rw [g.val_inv, Matrix.transpose_one, one_mul]
      _ = g.invᵀ * (g.valᵀ * s * g.val) := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = g.invᵀ * s := by rw [horth]
  have hinv_orth : g.invᵀ * s * g.inv = s := by
    calc g.invᵀ * s * g.inv
        = s * g.val * g.inv := by rw [hsg]
      _ = s * (g.val * g.inv) := by simp only [mul_assoc]
      _ = s := by rw [g.val_inv, mul_one]
  have hpres : ∀ (h : (Matrix n n F)ˣ), h.valᵀ * s * h.val = s →
      ∀ x ∈ skewAdjointMatricesLieSubalgebra s,
        h.val * x * h.inv ∈ skewAdjointMatricesLieSubalgebra s := by
    intro h hh x hx
    have h1 : h.valᵀ * s = s * h.inv := by
      calc h.valᵀ * s
          = h.valᵀ * s * (h.val * h.inv) := by rw [h.val_inv, mul_one]
        _ = (h.valᵀ * s * h.val) * h.inv := by simp only [mul_assoc]
        _ = s * h.inv := by rw [hh]
    have h2 : s * h.val = h.invᵀ * s := by
      calc s * h.val
          = (h.val * h.inv)ᵀ * s * h.val := by rw [h.val_inv, Matrix.transpose_one, one_mul]
        _ = h.invᵀ * (h.valᵀ * s * h.val) := by simp only [Matrix.transpose_mul, mul_assoc]
        _ = h.invᵀ * s := by rw [hh]
    have hx' : xᵀ * s + s * x = 0 := by
      rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
        Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hx
      rw [hx, Matrix.mul_neg, neg_add_cancel]
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg]
    apply eq_neg_of_add_eq_zero_left
    calc (h.val * x * h.inv)ᵀ * s + s * (h.val * x * h.inv)
        = h.invᵀ * xᵀ * (h.valᵀ * s) + (s * h.val) * x * h.inv := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = h.invᵀ * xᵀ * (s * h.inv) + (h.invᵀ * s) * x * h.inv := by
            rw [h1, h2]
      _ = h.invᵀ * (xᵀ * s + s * x) * h.inv := by
            simp only [mul_add, add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hx', Matrix.mul_zero, Matrix.zero_mul]
  exact (matrixConjLieEquiv g).ofSubalgebras _ _ (by
    ext A
    simp only [LieSubalgebra.mem_map]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact hpres g horth B hB
    · intro hA
      refine ⟨g.inv * A * g.val, ?_, ?_⟩
      · exact hpres g⁻¹ hinv_orth A hA
      · exact (matrixConjLieEquiv g).apply_symm_apply A)

/-- **Exercise 2.12 (Type `B_ℓ`)** (Humphreys p. 10): If `g` is `s_B`-orthogonal (`gᵀ s_B g = s_B`),
then `x ↦ g x g⁻¹` defines an automorphism of `B_ℓ = humphreysTypeB ℓ F`. -/
def exercise_2_12_typeB {ℓ : ℕ}
    (g : (Matrix (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) F)ˣ)
    (horth : g.valᵀ * humphreysSB ℓ F * g.val = humphreysSB ℓ F) :
    humphreysTypeB ℓ F ≃ₗ⁅F⁆ humphreysTypeB ℓ F :=
  skewAdjointConjLieEquiv (humphreysSB ℓ F) g horth

/-- **Exercise 2.12 (Type `D_ℓ`)** (Humphreys p. 10): If `g` is `s_D`-orthogonal (`gᵀ s_D g = s_D`),
then `x ↦ g x g⁻¹` defines an automorphism of `D_ℓ = typeD (Fin ℓ) F`. -/
def exercise_2_12_typeD {ℓ : ℕ}
    (g : (Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) F)ˣ)
    (horth : g.valᵀ * LieAlgebra.Orthogonal.JD (Fin ℓ) F * g.val =
      LieAlgebra.Orthogonal.JD (Fin ℓ) F) :
    LieAlgebra.Orthogonal.typeD (Fin ℓ) F ≃ₗ⁅F⁆ LieAlgebra.Orthogonal.typeD (Fin ℓ) F :=
  skewAdjointConjLieEquiv (LieAlgebra.Orthogonal.JD (Fin ℓ) F) g horth

end Exercises2

end HumphreysCh1
