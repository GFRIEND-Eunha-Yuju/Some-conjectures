
import PositiveProjectionEff

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 9500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sa_qe
theorem Transfers.equations {X Y ι : Type} [SACoord X] (i : Y → X)
    (l : List (MvPolynomial ι qbar)) (f : X → ι → ℂ) (g : Y → ι → qbar)
    (hf : SA ∅ f) (hg : ∀ y j, f (i y) j = (g y j : ℂ)) :
    Transfers i (fun x => ∀ p ∈ l, aeval (f x) p = 0)
      (fun y => ∀ p ∈ l, aeval (g y) p = 0) := by
  induction l with
  | nil =>
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true]
    exact ⟨SA.prop_const, fun _ _ => Iff.rfl⟩
  | cons p l ih =>
    simp only [List.forall_mem_cons]
    exact (Transfers.polynomial i p f g hf hg).conj ih

#print axioms Transfers.equations
end
end Positive
