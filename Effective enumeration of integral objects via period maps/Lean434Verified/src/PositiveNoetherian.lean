import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import OAI.NumberTheory.Transcendence.Geo.Point.Local

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Positive

theorem noetherian_of_open_finite {R : Type} [CommRing R] [IsNoetherianRing R]
    {X V : Scheme.{0}} (j : X ⟶ V) [IsOpenImmersion j]
    (i₀ : V ⟶ Sp R) [IsFinite i₀] : NoetherianSpace X := by
  have hR : AlgebraicGeometry.IsNoetherian (Sp R) := by
    change AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of R))
    infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian i₀
  have := QuasiCompact.compactSpace_of_compactSpace i₀
  have hV : AlgebraicGeometry.IsNoetherian V := by exact ⟨⟩

  exact j.isOpenEmbedding.isInducing.noetherianSpace

end Positive

