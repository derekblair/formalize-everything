module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Sections on principal opens (Exercises 23–24) -/

public noncomputable section

namespace AtiyahMacdonald.Chapter03.Sections

open PrimeSpectrum IsLocalization

variable {A : Type*} [CommRing A] {f g h : A}

def res (e : basicOpen g ≤ basicOpen f) : Localization.Away f →+* Localization.Away g :=
  Away.lift f ((basicOpen_le_basicOpen_iff_algebraMap_isUnit (S := Localization.Away g)).mp e)

theorem res_base (e : basicOpen g ≤ basicOpen f) (x : A) :
    res e (algebraMap A _ x) = algebraMap A _ x := Away.lift_eq _ _ _

theorem res_unique (e : basicOpen g ≤ basicOpen f) (φ : Localization.Away f →+* Localization.Away g)
    (hφ : ∀ a : A, φ (algebraMap A _ a) = algebraMap A _ a) : φ = res e :=
  IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun a =>
    (hφ a).trans (res_base e a).symm)

theorem res_id (f : A) : res (le_refl (basicOpen f)) = RingHom.id _ :=
  (res_unique _ _ fun _ => rfl).symm

theorem res_comp (e : basicOpen g ≤ basicOpen f) (d : basicOpen h ≤ basicOpen g) :
    (res d).comp (res e) = res (d.trans e) :=
  res_unique _ _ fun x => by rw [RingHom.comp_apply, res_base, res_base]

def sameOpen (e : basicOpen f = basicOpen g) : Localization.Away f ≃+* Localization.Away g :=
  { res e.ge with
    invFun := res e.le
    left_inv := fun x => DFunLike.congr_fun ((res_comp e.ge e.le).trans (res_id f)) x
    right_inv := fun x => DFunLike.congr_fun ((res_comp e.le e.ge).trans (res_id g)) x }

theorem exercise23Power (e : basicOpen g ≤ basicOpen f) :
    ∃ n : ℕ, 0 < n ∧ ∃ u : A, g ^ n = u * f := by
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ((basicOpen_le_basicOpen_iff _ _).mp e)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hn
  exact ⟨n + 1, Nat.succ_pos _, u * g, by rw [pow_succ, hu]; ring⟩

def frac (f a : A) (m : ℕ) : Localization.Away f :=
  mk' _ a (⟨f ^ m, m, rfl⟩ : Submonoid.powers f)

theorem exercise23Fraction (e : basicOpen g ≤ basicOpen f) {n : ℕ} {u : A}
    (hu : g ^ n = u * f) (a : A) (m : ℕ) :
    res e (frac f a m) = frac g (a * u ^ m) (n * m) := by
  have he : frac f a m * algebraMap A _ (f ^ m) = algebraMap A _ a :=
    mk'_spec _ a (⟨f ^ m, m, rfl⟩ : Submonoid.powers f)
  apply eq_mk'_iff_mul_eq.mpr
  change res e (frac f a m) * algebraMap A _ (g ^ (n * m)) = _
  rw [pow_mul, hu, mul_pow, mul_comm (u ^ m), map_mul, ← mul_assoc,
    ← res_base e (f ^ m), ← map_mul, he, res_base, map_mul]

variable (p : PrimeSpectrum A)

def germ (f : p.asIdeal.primeCompl) : Localization.Away f.val →+* Localization.AtPrime p.asIdeal :=
  Away.lift f.val (map_units _ f)

theorem germ_base (f : p.asIdeal.primeCompl) (a : A) :
    germ p f (algebraMap A _ a) = algebraMap A _ a := Away.lift_eq _ _ _

theorem germ_compat (f g : p.asIdeal.primeCompl) (e : basicOpen g.val ≤ basicOpen f.val) :
    (germ p g).comp (res e) = germ p f := by
  apply IsLocalization.ringHom_ext (Submonoid.powers f.val)
  ext a
  simp only [RingHom.comp_apply, res_base, germ_base]

/-- The local ring satisfies the direct limit universal property, in rings,
for all basic neighborhoods. The open D(1) supplies the base map. -/
theorem exercise23Stalk {B : Type*} [CommRing B]
    (φ : ∀ f : p.asIdeal.primeCompl, Localization.Away f.val →+* B)
    (compat : ∀ f g (e : basicOpen g.val ≤ basicOpen f.val),
      (φ g).comp (res e) = φ f) :
    ∃! ψ : Localization.AtPrime p.asIdeal →+* B, ∀ f, ψ.comp (germ p f) = φ f := by
  let b := (φ 1).comp (algebraMap A _)
  have hb (f : p.asIdeal.primeCompl) (a : A) : b a = φ f (algebraMap A _ a) := by
    have e : basicOpen f.val ≤ basicOpen (1 : p.asIdeal.primeCompl).val := by simp
    unfold b
    rw [← compat 1 f e, RingHom.comp_apply, RingHom.comp_apply, res_base]
  have hu (f : p.asIdeal.primeCompl) : IsUnit (b f.val) := by
    rw [hb f]
    exact (Away.algebraMap_isUnit f.val).map (φ f)
  refine ⟨lift hu, fun f => ?_, fun ψ hψ => ?_⟩
  · apply IsLocalization.ringHom_ext (Submonoid.powers f.val)
    ext a
    simp only [RingHom.comp_apply, germ_base, lift_eq, hb f]
  · apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, lift_eq, hb 1, ← hψ 1,
      RingHom.comp_apply, germ_base]

theorem exercise24 (s : Set A) (cover : (⨆ i : s, basicOpen i.val) = ⊤)
    (t : ∀ i : s, Localization.Away i.val)
    (agree : ∀ i j : s, res (show basicOpen (i.val * j.val) ≤ basicOpen i.val by
      rw [basicOpen_mul]; exact inf_le_left) (t i) =
      res (show basicOpen (i.val * j.val) ≤ basicOpen j.val by
        rw [basicOpen_mul]; exact inf_le_right) (t j)) :
    ∃! a : A, ∀ i : s, algebraMap A _ a = t i := by
  have hs : Ideal.span s = ⊤ := by simpa using iSup_basicOpen_eq_top_iff.mp cover
  apply Localization.existsUnique_algebraMap_eq_of_span_eq_top s hs t
  intro i j
  rw [res_unique (show basicOpen (i.val * j.val) ≤ basicOpen i.val by
      rw [basicOpen_mul]; exact inf_le_left) _ (Away.awayToAwayRight_eq _ _),
    res_unique (show basicOpen (i.val * j.val) ≤ basicOpen j.val by
      rw [basicOpen_mul]; exact inf_le_right) _ (Away.awayToAwayLeft_eq _ _)]
  exact agree i j

end AtiyahMacdonald.Chapter03.Sections
