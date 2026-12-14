import Q476.GeomDynamics

/-! The two axes of a graph have projection multiplicities one and
the degree of the underlying extension of function fields. -/
namespace Q476.GenericAxes

open GeomProjection GeomFinitePowers GeomDynamics GeomFunctionField
open scoped Pointwise

theorem bounds {L E : Type*} [Field L] [Field E] [Algebra L E]
    (A : Submodule L E) [FiniteDimensional L A] (one : (1 : E) ∈ A)
    (generates : functionField A = ⊤) (φ : E →ₐ[L] E)
    (b : ℕ) (hb : 1 ≤ b) (rank : Module.finrank φ.fieldRange E = b) :
    GeomFaces.FaceBounds (fun n : ℕ => Module.finrank L ↥(A ^ n))
      (fun t n : ℕ => Module.finrank L ↥(A ^ n * (A.map φ.toLinearMap) ^ t)) 1 ∧
    GeomFaces.FaceBounds (fun n : ℕ => Module.finrank L ↥(A ^ n))
      (fun t n : ℕ => Module.finrank L ↥(A ^ t * (A.map φ.toLinearMap) ^ n)) b := by
  let B := A.map φ.toLinearMap
  have oneB : (1 : E) ∈ B := GeomMappedField.one_mem_map A φ one
  have rA := top_rank A generates
  have rB : Module.finrank (functionField B) E = b := by
    unfold B
    rw [rank_image, rA, rank, one_mul]
  letI : FiniteDimensional L B := finite_map A φ
  letI : ∀ n : ℕ, FiniteDimensional L ↥(A ^ n) := finite_pow A
  letI : ∀ n : ℕ, FiniteDimensional L ↥(B ^ n) := finite_pow B
  letI := finite_of_finrank_pos (functionField A) (lt_of_lt_of_eq Nat.zero_lt_one rA.symm)
  letI := finite_of_finrank_pos (functionField B) (lt_of_lt_of_eq hb rB.symm)
  constructor
  · have h := projection_of_products A B one oneB
      ((generates_iff A B).mpr (by rw [generates, top_sup_eq]))
    rw [rA] at h
    exact h
  · have h := projection_of_products B A oneB one
      ((generates_iff B A).mpr (by rw [generates, sup_top_eq]))
    have eq : (fun n : ℕ => Module.finrank L ↥(B ^ n)) =
        (fun n : ℕ => Module.finrank L ↥(A ^ n)) := funext (equal_dimensions A φ)
    have flip : (fun t n : ℕ => Module.finrank L ↥(B ^ n * A ^ t)) =
        (fun t n : ℕ => Module.finrank L ↥(A ^ t * B ^ n)) := by
      funext t n
      rw [mul_comm]
    rw [rB, eq, flip] at h
    exact h

end Q476.GenericAxes
