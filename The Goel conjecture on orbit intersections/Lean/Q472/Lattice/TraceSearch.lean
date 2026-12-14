import Q472.Lattice.TraceBox
import Q472.Lattice.TraceBound

/-!
Power fibres by trace coordinates. The number-field presentation supplies
a common denominator, bounds for its embeddings, and a decoder of integral
trace coordinates. A finite list can contain extraneous candidates because
the downstream tests verify the power equation itself.
-/
namespace Q472.Lattice.TraceSearch

variable {K : Type*} [Field K]

/-- The trace reader of an integral element uses a fixed family of weights
at the embeddings. The decoder is defined on the whole integer lattice.
The trace property includes elements having an integral positive power. -/
structure Data (K : Type*) [Field K] where
  degree : ℕ
  width : ℕ
  scale : K → K
  scale_ne : ∀ x, scale x ≠ 0
  scale_int : ∀ x, IsIntegral ℤ (scale x)
  cleared : ∀ x, IsIntegral ℤ (scale x * x)
  embeddings : Fin degree → K →+* ℂ
  size : K → ℕ
  estimate : ∀ x i, ‖embeddings i x‖ ≤ (size x : ℝ)
  weights : Fin width → Fin degree → ℂ
  weightBound : ℕ
  weight_le : ∀ j i, ‖weights j i‖ ≤ (weightBound : ℝ)
  decode : (Fin width → ℤ) → K
  trace : ∀ y : K, ∀ n : ℕ, 0 < n → IsIntegral ℤ (y ^ n) →
    ∃ z : Fin width → ℤ, decode z = y ∧
      ∀ j, (z j : ℂ) = ∑ i, weights j i * embeddings i y

private theorem cleared_power (D : Data K) (x y : K) (n : ℕ)
    (hn : 0 < n) (hy : y ^ n = x) : IsIntegral ℤ ((D.scale x * y) ^ n) := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    rw [mul_pow, hy, pow_succ, mul_assoc]
    exact ((D.scale_int x).pow n).mul (D.cleared x)

variable [DecidableEq K]

def roots (D : Data K) (n : ℕ) (x : Kˣ) : List Kˣ :=
  TraceBox.candidates
    (D.degree * D.weightBound * max 1 (D.size (D.scale x ^ n * x)))
    (fun z => D.decode z / D.scale x)

theorem covers (D : Data K) (n : ℕ) (hn : 2 ≤ n) (x y : Kˣ) (hy : y ^ n = x) :
    y ∈ roots D n x := by
  have hn' : 0 < n := by omega
  have hp : (y : K) ^ n = (x : K) := by
    rw [← Units.val_pow_eq_pow_val, hy]
  obtain ⟨z, hdec, hz⟩ := D.trace (D.scale x * y) n hn'
    (cleared_power D x y n hn' hp)
  unfold roots
  refine TraceBox.mem_candidates _ _ y z ?_ ?_
  · intro j
    refine TraceBound.bound n hn' _ _ (le_max_left _ _) (D.weights j)
      (fun i => D.embeddings i (D.scale x * y)) (z j) (hz j) (D.weight_le j) ?_
    intro i
    rw [← map_pow, mul_pow, hp]
    exact (D.estimate _ i).trans (Nat.cast_le.mpr (le_max_right _ _))
  · rw [hdec, mul_comm, mul_div_cancel_right₀ _ (D.scale_ne _)]

end Q472.Lattice.TraceSearch
