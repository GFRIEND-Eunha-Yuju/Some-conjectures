import TestTop60Compare
import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler

/-! Replace differentials over the stalk of Spec K by actual Kähler
  differentials over K. Keep the formula for every decomposable form. -/
noncomputable section
namespace Q478.Top60
open AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open KaehlerDifferential
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 4000

private lemma base_change {A R K : Type} [CommRing A] [CommRing R] [Field K]
    [Algebra K R] {P : Prelog A} {Q : Prelog R} {f : A →+* R} {φ : P.Hom Q f}
    (hs : φ.IsStrict) (hr : Set.range f = Set.range (algebraMap K R)) :
    ∃ e : Ω[R⁄K] ≃ₗ[R] (Diff.rel φ).Omega, ∀ r, e (D K R r) = (Diff.rel φ).dx r := by
  have h (c : K) : (Diff.rel φ).dx (algebraMap K R c) = 0 := by
    apply Diff.dx_const
    change algebraMap K R c ∈ Set.range f
    rw [hr]
    exact Set.mem_range_self c
  obtain ⟨L,hL⟩ := Diff.exists_ofKaehler h
  have hh : (Diff.rel φ).IsOrd (RingHom.id R) (D K R) := by
    refine ⟨map_add _, (D K R).leibniz, ?_, False.elim⟩
    intro r hr'
    obtain ⟨c,rfl⟩ := (show r ∈ Set.range (algebraMap K R) from hr ▸ hr')
    simp
  obtain ⟨τ,hτ⟩ := hh.rel_lift hs
  refine ⟨.ofLinearMap L hτ.lift ?_ ?_,hL⟩
  · exact Diff.omega_ext_strict hs (by simp [hL]) (by simp)
  · apply Derivation.liftKaehlerDifferential_unique
    ext x
    change hτ.lift (L (D K R x)) = _
    rw [hL, hτ.lift_dx]; rfl

variable {K : Type} [Field K]

private lemma raw_surjective (x : Sp K) : Surjective (fun c : K ↦ Sp.raw c x) := by
  intro t
  obtain ⟨U,hx,a,rfl⟩ := (Sp K).presheaf.exists_germ_eq t
  have e : U = ⊤ := by
    ext y
    rw [Subsingleton.elim y x]
    exact iff_of_true hx trivial
  subst U
  obtain ⟨c,rfl⟩ := Sp.global.surjective a
  exact ⟨c,Sp.raw_eq_germ c x⟩

/-- Scalar map in the global-section convention used for rational forms. -/
def scalar {X : Scheme.{0}} (π : X ⟶ Sp K) (x : X) : K →+* X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ π.appTop ≫
    X.presheaf.germ ⊤ x (by trivial)).hom

lemma scalar_range {X : Scheme.{0}} (π : X ⟶ Sp K) (x : X) :
    Set.range (π.mapOs x) = Set.range (scalar π x) := by
  have e (c : K) : π.mapOs x (Sp.raw c (π x)) = scalar π x c := by
    rw [Sp.raw_eq_germ]
    exact π.mapOs_germOs ⊤ x trivial (Sp.global c)
  ext r
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨c,rfl⟩ := raw_surjective (π x) v
    exact ⟨c,(e c).symm⟩
  · rintro ⟨c,rfl⟩
    exact ⟨_,e c⟩

private lemma lift_wedge {R : Type} [CommRing R] [Algebra K R] {P : Prelog R}
    (E : Diff P) (d : ℕ) (b : Ω[R⁄K] ≃ₗ[R] E.Omega) (hb : ∀ r, b (D K R r) = E.dx r) :
    ∃ e : (⋀[R]^d Ω[R⁄K]) ≃ₗ[R] E.cdga.Piece d, ∀ t : Fin d → R,
      e (exteriorPower.ιMulti R d (D K R ∘ t)) = E.wedge d (E.dx ∘ t) := by
  refine ⟨(Wedge.equiv R Ω[R⁄K] d).symm.trans
    ((Wedge.congr d b).trans (E.wedgePiece d)), fun t ↦ ?_⟩
  have e : b ∘ (D K R ∘ t) = E.dx ∘ t := funext fun i ↦ hb (t i)
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Wedge.equiv_symm_ιMulti,
    Wedge.congr_wedge, e]
  rfl

variable (B : SNC K) (x : B.bar.X)

/-- This equivalence uses the ground field, not the base local ring. -/
theorem kaehler_stalk :
    letI : Algebra K (B.bar.X.𝒪 x) := (scalar B.bar.π x).toAlgebra
    ∃ e : Ω[(B.bar.X.𝒪 x)⁄K] ≃ₗ[(B.bar.X.𝒪 x)] ((plainFam B).diff.stalk x).Omega,
      ∀ r, e (D K (B.bar.X.𝒪 x) r) = ((plainFam B).diff.stalk x).dx r := by
  let : Algebra K (B.bar.X.𝒪 x) := (scalar B.bar.π x).toAlgebra
  exact base_change (R := B.bar.X.𝒪 x) (K := K) (LogSch.unitsMap_strict B.bar.π x) (scalar_range B.bar.π x)

/-- The map on the exterior power agrees with `dr₁ ∧ ... ∧ dr_d` on all
symbols, in all degrees, before passing to the generic field. -/
theorem kaehler_wedge (d : ℕ) :
    letI : Algebra K (B.bar.X.𝒪 x) := (scalar B.bar.π x).toAlgebra
    ∃ e : (⋀[(B.bar.X.𝒪 x)]^d Ω[(B.bar.X.𝒪 x)⁄K]) ≃ₗ[(B.bar.X.𝒪 x)] plainForms B d x, ∀ t : Fin d → (B.bar.X.𝒪 x),
      e (exteriorPower.ιMulti (B.bar.X.𝒪 x) d (D K (B.bar.X.𝒪 x) ∘ t)) =
        ((plainFam B).diff.stalk x).wedge d (((plainFam B).diff.stalk x).dx ∘ t) := by
  let : Algebra K (B.bar.X.𝒪 x) := (scalar B.bar.π x).toAlgebra
  obtain ⟨b,hb⟩ := kaehler_stalk B x
  exact lift_wedge (K := K) (R := B.bar.X.𝒪 x) ((plainFam B).diff.stalk x) d b hb

end Q478.Top60
