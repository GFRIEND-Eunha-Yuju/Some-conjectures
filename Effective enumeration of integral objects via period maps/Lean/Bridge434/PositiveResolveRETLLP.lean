import IntegralFraction
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace Positive
universe u
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

theorem resolveLLP_of_comp {U Y X : Scheme.{u}} (j : U ⟶ Y) (r : Y ⟶ X)
    [IsSchemeTheoreticallyDominant j] (h : IntegralLLP (j ≫ r)) : IntegralLLP r := by
  apply IntegralLLP.mk
  intro Z i hi a ha
  obtain ⟨g, hg, hg'⟩ := h.lift (i := i) (a := j ≫ a) (b := 𝟙 X)
    (by rw [Category.assoc, ha, Category.comp_id])
  refine ⟨g, AlgebraicGeometry.ext_of_dense i ?_ j ?_, hg'⟩
  · rw [Category.assoc, hg', Category.comp_id, ha]
  · rw [← Category.assoc, hg]

theorem resolveLLP_normalization {U Y X : Scheme.{u}} (f : U ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] (j : U ⟶ Y) [IsReduced Y] [IsDominant j]
    (r : Y ⟶ f.normalization) (h : j ≫ r = f.toNormalization) : IntegralLLP r := by
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  apply resolveLLP_of_comp j r
  rw [h]
  exact IntegralLLP.toNormalization f

theorem resolveLLP_affine (R K : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] {Y : Scheme.{u}} [IsReduced Y]
    (j : Sp K ⟶ Y) [IsDominant j] (r : Y ⟶ Sp R)
    (h : j ≫ r = Sp.map (algebraMap R K)) : IntegralLLP r := by
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  apply resolveLLP_of_comp j r
  rw [h]
  exact Bridge434.fraction_llp R K

#print axioms resolveLLP_normalization
#print axioms resolveLLP_affine
end Positive
