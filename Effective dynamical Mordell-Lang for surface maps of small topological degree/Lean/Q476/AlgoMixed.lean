import Mathlib

/-! The graph of the kth iterate is measured in the two projective
coordinates separately. Its eventual mixed first difference is the
intersection number of one hyperplane from each factor. -/

namespace Q476.Algo

open Filter Topology
open scoped Pointwise

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

noncomputable def mixedHilbert (A : Submodule L E) (φ : E →ₐ[L] E) (k m n : ℕ) : ℕ :=
  Module.finrank L ↥(A ^ m * (A.map (φ ^ k).toLinearMap) ^ n)

def MixedGrowth (A : Submodule L E) (φ : E →ₐ[L] E) : Prop :=
  ∃ d : ℕ → ℕ, (∀ k, 1 ≤ d k) ∧
    (∀ k, 0 < k → ∀ᶠ n : ℕ in atTop,
      mixedHilbert A φ k (n+1) (n+1) + mixedHilbert A φ k n n =
      mixedHilbert A φ k (n+1) n + mixedHilbert A φ k n (n+1) + d k) ∧
    ∃ dyn : ℝ, (Module.finrank φ.fieldRange E : ℝ) < dyn ∧
      Tendsto (fun n : ℕ => (d n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 dyn)

end Q476.Algo
