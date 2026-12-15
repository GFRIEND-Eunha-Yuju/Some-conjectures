import PositiveSpreadTarget
import PositiveDescendIrred
import PositiveTargetBase
import PositiveBigTarget

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.EffectiveVojta
namespace Positive
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 3000
set_option backward.isDefEq.respectTransparency false

theorem descend_target (W : SchFT qbar) [Smooth W.π] [IsProjective W.π]
    [GeometricallyIrreducible W.π] [IsIntegral W.X]
    (hd : 0 < topologicalKrullDim W.X) (hb : Big (canonical W.π)) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (Y : SchFT F)
      (_ : Smooth Y.π) (_ : IsProper Y.π) (_ : GeometricallyIrreducible Y.π)
      (_ : IsIntegral Y.X) (_ : ProjectiveEmbedding Y.π) (b : W.X ⟶ Y.X) (_ : Surjective b),
      IsPullback b W.π Y.π (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) ∧
      0 < topologicalKrullDim Y.X ∧ Big (canonical Y.π) := by
  obtain ⟨F,hF,Y,hs,hp,b,sq⟩ := spread_target W inferInstance inferInstance
  have hg := descend_irred sq
  have : IrreducibleSpace Y.X := GeometricallyIrreducible.irreducibleSpace_of_subsingleton Y.π
  have hi : IsIntegral Y.X := integral_of_connected Y.π
  have hu : Surjective (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) :=
    ⟨fun z => ⟨IsLocalRing.closedPoint qbar, Subsingleton.elim _ z⟩⟩
  have hu' : Surjective b := MorphismProperty.of_isPullback sq.flip hu
  obtain ⟨ι,hι,j,hj⟩ := hp.embedding
  letI := Fintype.ofFinite ι
  refine ⟨F,hF,Y,hs,IsProjective.isProper Y.π,hg,hi,⟨ι,_,(Fintype.equivFin ι).symm,j,hj⟩,b,hu',sq,?_,?_⟩
  · rwa [← target_dimension_baseChange sq]
  · exact (big_baseChange_iff (canonical Y.π) sq).mp
      ((canonical_baseChange sq (constRdim Y.π)).big_iff.mp hb)

#print axioms descend_target
end Positive
