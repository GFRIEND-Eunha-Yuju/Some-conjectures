import OAI.NumberTheory.Transcendence.Geo.Point.Local
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Integral evaluation on an affine closed stratum is inherited from
the full torus, with the very same test on the ambient point. -/

open AlgebraicGeometry CategoryTheory Filter

namespace Q474.Geometry

variable {R : Type} [CommRing R] {W : Scheme.{0}} [IsAffine W]

theorem closed_stratum_coordinate (i : W ⟶ Sp R) [IsClosedImmersion i]
    (a : Γ(W, ⊤)) :
    ∃ r : R, ∀ {L : Type} [Field L] (z : W.pt L),
      (W.isoSpec.hom.pt z).toRingHom a = (i.pt z).toRingHom r := by
  obtain ⟨_, hs⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i
  obtain ⟨b, rfl⟩ := hs a
  obtain ⟨r, rfl⟩ := Sp.global.surjective b
  refine ⟨r, ?_⟩
  intro L _ z
  change (W.toSpecΓ.pt z).toRingHom (i.appTop (Sp.global r)) = _
  rw [← Scheme.Hom.eval_spCoord, ← Scheme.Hom.eval_spCoord]
  apply congrArg z.eval
  funext x
  erw [Scheme.Hom.spCoord_toSpecΓ, Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply,
    Sp.raw_eq_germ, Scheme.Hom.mapOs_germOs]
  rfl

theorem closed_stratum_test (i : W ⟶ Sp R) [IsClosedImmersion i] {L υ : Type}
    [Field L] (test : υ → (Sp R).pt L → Prop) (integral : υ → L → Prop)
    (h : ∀ r : R, ∀ᶠ v in cofinite, ∀ z, test v z → integral v (z.toRingHom r)) :
    ∀ a : Γ(W, ⊤), ∀ᶠ v in cofinite, ∀ z : W.pt L, test v (i.pt z) →
      integral v ((W.isoSpec.hom.pt z).toRingHom a) := by
  intro a
  obtain ⟨r, he⟩ := closed_stratum_coordinate i a
  filter_upwards [h r] with v hv
  intro z hz
  rw [he]
  exact hv _ hz

end Q474.Geometry
