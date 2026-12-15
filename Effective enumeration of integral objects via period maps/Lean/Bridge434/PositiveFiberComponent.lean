import OAI.NumberTheory.Transcendence.Geo.An.GeomTest
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

open AlgebraicGeometry CategoryTheory
namespace Positive
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}

theorem smooth_geom_irred (ρ : Z ⟶ Sp K) [Smooth ρ] [QuasiCompact ρ]
    [ConnectedSpace Z] : GeometricallyIrreducible ρ := by
  have hc : GeometricallyConnected ρ :=
    (ρ.geometricallyConnected_iff_of_algClosed).mpr inferInstance
  constructor
  intro L _ y W a p sq
  have hs : Smooth p := MorphismProperty.of_isPullback (P := @Smooth) sq inferInstance
  have hw : ConnectedSpace W :=
    GeometricallyConnected.geometrically_connectedSpace y a p sq
  have hi : IsIntegral W := p.isIntegral_of_smooth
  infer_instance

theorem fiber_component (ρ : Z ⟶ Sp K) [Smooth ρ] [IsProjective ρ] (x : Z) :
    ∃ U : Z.Opens, x ∈ U ∧ IsClosedImmersion U.ι ∧ IsIntegral U ∧
      GeometricallyIrreducible (U.ι ≫ ρ) ∧ IsProjective (U.ι ≫ ρ) := by
  have h := ρ.isClopen_component_of_smooth (irreducibleComponent_mem_irreducibleComponents x)
  let U : Z.Opens := ⟨irreducibleComponent x, h.isOpen⟩
  have hu : IsClosedImmersion U.ι := .of_isPreimmersion _ (U.range_ι.symm ▸ h.isClosed)
  have hi : IrreducibleSpace U :=
    isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent
  have hj : IsProjective U.ι := IsProjective.of_isClosedImmersion _
  have hp : IsProjective (U.ι ≫ ρ) := inferInstance
  have hproper := IsProjective.isProper (U.ι ≫ ρ)
  exact ⟨U,mem_irreducibleComponent,hu,(U.ι ≫ ρ).isIntegral_of_smooth,
    smooth_geom_irred (U.ι ≫ ρ),hp⟩

end Positive
