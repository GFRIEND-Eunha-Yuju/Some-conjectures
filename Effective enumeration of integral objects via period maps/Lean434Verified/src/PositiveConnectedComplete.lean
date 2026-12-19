import PositiveConnectedRule
import PositivePatchGeometric
open AlgebraicGeometry CategoryTheory
open NumberField OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {a k r n m l : ℕ}
theorem connected_test_complete {test : TargetRule}
    {M : IntermediateField ℚ ℂ} [NumberField M] {α : M} {c : Coeff} {q : EqProjective}
    {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp M} [Smooth π] [GeometricallyIrreducible π]
    {e : ProjectiveEmbedding π} (hc : c.Represents α) (hq : q.Encodes α e)
    (hd : 0 < topologicalKrullDim X) (ht : test M α c e.n q) :
    RealizedRule (ConnectedTest test) M α c e.n q :=
  realized_rule_complete hc hq hd ⟨(topology_iff hq).mpr (fun i => patch_geometric (e.patch i)),
    overlap_of_irreducible hq,ht⟩

#print axioms connected_test_complete
end
end Positive
