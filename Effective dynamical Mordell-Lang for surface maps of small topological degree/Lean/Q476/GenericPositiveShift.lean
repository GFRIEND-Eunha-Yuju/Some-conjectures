import Q476.GeomProjection
import Q476.GeomFinitePowers

namespace Q476.GenericPositiveShift

open GeomProjection GeomFinitePowers
open scoped Pointwise

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

private theorem rank (W B V : Submodule L E) [FiniteDimensional L ↥(W * V)]
    (u : E) (hu : u ≠ 0) (le : B ≤ V.comap (LinearMap.mulLeft L u)) :
    Module.finrank L ↥(W * B) ≤ Module.finrank L ↥(W * V) := by
  have incl : W * B ≤ (W * V).comap (LinearMap.mulLeft L u) := by
    apply Submodule.mul_le.mpr
    intro x hx y hy
    change u * (x * y) ∈ W * V
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hx (show u * y ∈ V from le hy)
  let T : ↥(W * B) →ₗ[L] ↥(W * V) :=
    ((LinearMap.mulLeft L u).comp (W * B).subtype).codRestrict (W * V)
      (fun x => incl x.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := T)
  intro x y h
  have e : u * x.val = u * y.val := congrArg (fun z : ↥(W * V) => z.val) h
  exact Subtype.ext (mul_left_cancel₀ hu e)

/-- One common denominator absorbs every vertical step, uniformly in both indices. -/
theorem shift (A B : Submodule L E) [FiniteDimensional L A] [FiniteDimensional L B]
    (oneA : (1 : E) ∈ A) (gen : functionField A = ⊤) :
    ∃ r : ℕ, ∀ i j : ℕ, Module.finrank L ↥(A ^ i * B ^ (j+1)) ≤
      Module.finrank L ↥(A ^ (i+r) * B ^ j) := by
  classical
  have fg : B.FG := Module.Finite.iff_fg.mp inferInstance
  obtain ⟨s, hs⟩ := fg
  let z : s → functionField A := fun x => ⟨x.val, by rw [gen]; trivial⟩
  obtain ⟨u, r, hu, _, hz⟩ := GeomClearVisible.clear_family (fun n : ℕ => A ^ n)
    (pow_mono A oneA) (by simp) (GeomProjection.pow_mul A) z
  have hb : B ≤ (A ^ r).comap (LinearMap.mulLeft L u) := by
    rw [← hs]
    apply Submodule.span_le.mpr
    intro x hx
    exact hz ⟨x, hx⟩
  refine ⟨r, ?_⟩
  intro i j
  rw [pow_succ, ← mul_assoc, pow_add, mul_right_comm (A ^ i) (A ^ r) (B ^ j)]
  letI := finite_pow A i
  letI := finite_pow A r
  letI := finite_pow B j
  letI := finite_mul (A ^ i) (B ^ j)
  letI := finite_mul (A ^ i * B ^ j) (A ^ r)
  exact rank (A ^ i * B ^ j) B (A ^ r) u hu hb

end Q476.GenericPositiveShift
