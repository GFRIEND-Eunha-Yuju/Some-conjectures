import SplitRows
import FieldCodeBase
open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def jointList {k n d : ℕ} (x : Fin k → qbar) (r : Fin n → Fin d → qbar) :=
  List.ofFn x ++ (List.ofFn (fun j => List.ofFn (r j))).flatten

theorem jointList_left {k n d : ℕ} (x : Fin k → qbar) (r : Fin n → Fin d → qbar)
    (i : Fin k) : x i ∈ jointList x r :=
  List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem jointList_right {k n d : ℕ} (x : Fin k → qbar) (r : Fin n → Fin d → qbar)
    (j : Fin n) (i : Fin d) : r j i ∈ jointList x r :=
  List.mem_append_right _ (List.mem_flatten.mpr
    ⟨List.ofFn (r j),List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_ofFn.mpr ⟨i,rfl⟩⟩)

@[effect] theorem can_joint_list :
    Can (INPUT k n d : ℕ, INPUT x : Fin k → qbar, INPUT r : Fin n → Fin d → qbar,
      getE (jointList x r)) := by
  eff_intro k n d x r
  unfold jointList
  eff

#print axioms can_joint_list
end
end ZeroJoin
