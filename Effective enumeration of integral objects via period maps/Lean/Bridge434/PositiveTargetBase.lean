import PositiveSectionFixed
import PositiveIntegral
import OAI.NumberTheory.Vojta.Geometry.LineBundle.BaseChange
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SmoothDifferentials
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry

namespace Positive
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2600
set_option backward.isDefEq.respectTransparency false

variable {F M : IntermediateField ℚ ℂ} {σ : F →+* M}
    {X Y : Scheme.{0}} {π : X ⟶ Sp F} {π' : Y ⟶ Sp M} {b : Y ⟶ X}

theorem target_dimension_baseChange [IsIntegral X] [Smooth π] [IsIntegral Y] [Smooth π']
    (sq : IsPullback b π' π (Sp.map σ)) :
    topologicalKrullDim Y = topologicalKrullDim X := by
  let y : Y := Classical.ofNonempty
  rw [← π'.rdim_eq_dim y, ← π.rdim_eq_dim (b y), Scheme.Hom.rdim_baseChange sq]

theorem hasSection_baseChange [IsIntegral X] [Smooth π] [IsProper π]
    [IsIntegral Y] [Smooth π'] [IsProper π']
    (sq : IsPullback b π' π (Sp.map σ)) (hs : HasSection π) : HasSection π' := by
  have hb : Big (canonical π') :=
    (canonical_baseChange sq (constRdim π)).big_iff.mpr
      ((big_canonical_of_hasSection hs).baseChange sq)
  obtain ⟨H,hH,_⟩ := hs
  have : IsAffineHom b := MorphismProperty.of_isPullback sq.flip (by infer_instance)
  have ha := hH.pull_affine b
  have := ha.compactSpace
  have := ha.isSeparated
  obtain ⟨m,hm,he⟩ := hb.exists_eff_div (b.lineMap H)
  exact ⟨b.lineMap H,ha,m,hm,nonzero_section_of_eff π' _ he⟩

theorem target_base [IsIntegral X] [Smooth π] [IsProper π] [GeometricallyIrreducible π]
    (sq : IsPullback b π' π (Sp.map σ)) (hd : 0 < topologicalKrullDim X) (hs : HasSection π) :
    ∃ (_ : IsProper π') (_ : Smooth π') (_ : GeometricallyIrreducible π') (_ : IsIntegral Y),
      0 < topologicalKrullDim Y ∧ HasSection π' := by
  have hp : IsProper π' := MorphismProperty.of_isPullback sq (by infer_instance)
  have hsm : Smooth π' := MorphismProperty.of_isPullback sq (by infer_instance)
  have hg : GeometricallyIrreducible π' := MorphismProperty.of_isPullback sq (by infer_instance)
  have : IrreducibleSpace Y := GeometricallyIrreducible.irreducibleSpace_of_subsingleton π'
  have hi : IsIntegral Y := integral_of_connected π'
  refine ⟨hp,hsm,hg,hi,?_,hasSection_baseChange sq hs⟩
  rwa [target_dimension_baseChange sq]

#print axioms target_base
end Positive
