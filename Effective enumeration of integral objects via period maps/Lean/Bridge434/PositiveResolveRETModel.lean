import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import Mathlib.Analysis.Complex.Basic

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace Positive

set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

theorem positiveResolveRETModel [Resolution] (X : SFT (Sp ℂ))
    [IsQuasiProjective X.π] {U : Scheme.{0}} (g : U ⟶ X.X)
    [IsOpenImmersion g] (hs : Smooth (g ≫ X.π)) :
    ∃ (Y : SFT (Sp ℂ)) (p : Y ⟶ X) (j : U ⟶ Y.X),
      Smooth Y.π ∧ IsProper p.hom ∧ IsOpenImmersion j ∧ DenseRange j ∧
      j ≫ p.hom = g ∧ IsPullback j (𝟙 U) p.hom g := by
  obtain ⟨M, p, r⟩ := Resolution.resolve g X.π hs
  have := r.projective
  have : IsSFT M.π := {
    toIsSeparated := IsQuasiProjective.isSeparated M.π
    toQuasiCompact := M.quasiProjective.quasiCompact
    toLocallyOfFiniteType := IsQuasiProjective.locallyOfFiniteType M.π }
  let Y : SFT (Sp ℂ) := ⟨M.Y, M.π⟩
  exact ⟨Y, ⟨p, r.over⟩, M.j, inferInstanceAs (Smooth M.π),
    IsProjective.isProper p, M.openImm, M.dense, r.comm, r.isPullback⟩

#print axioms positiveResolveRETModel

end Positive
