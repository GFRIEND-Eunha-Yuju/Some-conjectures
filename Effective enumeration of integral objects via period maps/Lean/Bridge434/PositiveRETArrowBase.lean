import PositiveChartFinite
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import Mathlib.Analysis.Complex.Basic

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech ZeroJoin

namespace Positive
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S}

theorem chart_separated {U A B : Type} [CommRing U] [CommRing A] [CommRing B]
    [Algebra U A] {d w k : ℕ} (T : Chart D U A B d w k) : IsSeparated D.t := by
  have h : D.t = T.r.hom ≫ Spec.map (CommRingCat.ofHom (pull T.r T.u D.t)) ≫ T.u.inv := by
    rw [pull_spec]
    simp
  rw [h]
  infer_instance

theorem ret_arrow_base (D : Atlas S) [IsSeparated D.t] [QuasiCompact D.t]
    {X : SchFT ℂ} [Smooth X.π] (a : X.X ⟶ D.U) :
    ∃ (P : SchFT ℂ) (e : pullback D.t a ≅ P.X) (l : P ⟶ X),
      e.hom ≫ l.hom = pullback.snd D.t a ∧ AlgebraicGeometry.IsReduced P.X := by
  have : IsSFT D.t := {
    toIsSeparated := inferInstance
    toQuasiCompact := inferInstance
    toLocallyOfFiniteType := inferInstance }
  let P : SchFT ℂ := ⟨pullback D.t a, pullback.snd D.t a ≫ X.π⟩
  have : Smooth P.π := inferInstanceAs (Smooth (pullback.snd D.t a ≫ X.π))
  exact ⟨P, Iso.refl _, ⟨pullback.snd D.t a, rfl⟩, Category.id_comp _,
    Smooth.isReduced P.π⟩

#print axioms chart_separated
#print axioms ret_arrow_base
end Positive
