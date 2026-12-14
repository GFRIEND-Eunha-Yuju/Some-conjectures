import Mathlib

/-! The index of a weight stabilizer is the number of its distinct conjugate weights. -/

namespace Q473.GroupTheory

variable {G K : Type*} [Group G]

/-- Pullback by inverse conjugation gives a left action on functions on a normal subgroup. -/
private def conjugationOnWeights (A : Subgroup G) [A.Normal] (K : Type*) :
    MulAction G (A → K) where
  smul g χ a := χ (MulAut.conjNormal g⁻¹ a)
  one_smul χ := by
    funext a
    change χ (MulAut.conjNormal (1 : G)⁻¹ a) = χ a
    rw [inv_one, map_one] <;> rfl
  mul_smul g h χ := by
    funext a
    change χ (MulAut.conjNormal (g * h)⁻¹ a) =
      χ (MulAut.conjNormal h⁻¹ (MulAut.conjNormal g⁻¹ a))
    rw [mul_inv_rev, map_mul] <;> rfl

/-- The elements preserving the weight under conjugation. -/
def weightStabilizer (A : Subgroup G) [A.Normal] (χ : A → K) : Subgroup G :=
  letI := conjugationOnWeights A K
  MulAction.stabilizer G χ

theorem mem_weightStabilizer_iff {A : Subgroup G} [A.Normal] {χ : A → K} {g : G} :
    g ∈ weightStabilizer A χ ↔ ∀ a : A, χ (MulAut.conjNormal g⁻¹ a) = χ a := by
  change (fun a : A => χ (MulAut.conjNormal g⁻¹ a)) = χ ↔ _
  exact ⟨fun h => congrFun h, fun h => funext h⟩

/-- Orbit-stabilizer needs no finiteness assumption for this equality of natural cardinals. -/
theorem weightStabilizer_index_eq (A : Subgroup G) [A.Normal] (χ : A → K) :
    (weightStabilizer A χ).index =
      Nat.card (Set.range (fun g : G => fun a : A => χ (MulAut.conjNormal g⁻¹ a))) := by
  letI := conjugationOnWeights A K
  exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G χ).symm

end Q473.GroupTheory
