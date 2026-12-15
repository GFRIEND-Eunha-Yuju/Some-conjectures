import PositiveLocalRegular
import JacRep

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta Bridge434.Jac
namespace Positive
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp k}
  (e : ProjectiveEmbedding π)

def genericCoords (i : Fin e.n) : X.Fn := X.atGen (pullCoords e i)

theorem generic_rep : e.Rep X.ptFn (genericCoords e) := by
  letI := π.spFn.toAlgebra
  obtain ⟨P,hP,hx⟩ := e.patches_cover X.ptFn.support
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hP
  have h := pullCoords_rep e i X.ptFn π.pt_ptFn_sp hx
  simp only [X.eval_ptFn] at h
  exact h

theorem generic_mem (i : Fin e.n) : Nonempty (e.patch i).U ↔ genericCoords e i ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← (generic_rep e).mem_patch_iff]
  rw [X.support_ptFn]
  exact (show genericPoint X ∈ (e.patch i).U ↔ Nonempty (e.patch i).U from by
    simpa using (genericPoint_spec X).mem_open_set_iff (e.patch i).U.isOpen).symm

theorem generic_ratio (i : Fin e.n) (hi : Nonempty (e.patch i).U) :
    (e.patch i).ev X.ptFn = fun j => genericCoords e j / genericCoords e i := by
  have hn := (generic_mem e i).mp hi
  have hx := ((generic_rep e).mem_patch_iff i).mpr (isUnit_iff_ne_zero.mpr hn)
  funext j
  apply (eq_div_iff hn).mpr
  rw [mul_comm]
  exact (generic_rep e).mul_patch_ev hx j

#print axioms generic_ratio
end
end Positive


