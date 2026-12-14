import Q476.GrowthBasisTest
import Q476.GrowthEvalRoot
import Q476.GrowthEmbeddingProduct
import Q476.GrowthSeparateBoxes
import Q476.GrowthDisjoint

namespace Q476.Growth

theorem distSq_lt {u v : ℚ × ℚ} {r : ℚ} (hr : 0 < r) :
    distSq u v < r^2 ↔ ‖gaussian u - gaussian v‖ < (r : ℝ) := by
  have cast : ((distSq u v : ℚ) : ℝ) < ((r^2 : ℚ) : ℝ) ↔ distSq u v < r^2 := Rat.cast_lt
  rw [← cast, distSq_eq, Rat.cast_pow]
  exact sq_lt_sq₀ (norm_nonneg _) (by exact_mod_cast hr.le)

theorem lt_distSq {u v : ℚ × ℚ} {r : ℚ} (hr : 0 < r) :
    r^2 < distSq u v ↔ (r : ℝ) < ‖gaussian u - gaussian v‖ := by
  have cast : ((r^2 : ℚ) : ℝ) < ((distSq u v : ℚ) : ℝ) ↔ r^2 < distSq u v := Rat.cast_lt
  rw [← cast, distSq_eq, Rat.cast_pow]
  exact sq_lt_sq₀ (by exact_mod_cast hr.le) (norm_nonneg _)

namespace RationalTable

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (t : RationalTable K)

noncomputable def polynomial (θ : K) : Polynomial ℂ :=
  (t.multiplication θ).charpoly.map (algebraMap ℚ ℂ)

theorem root (θ : K) (e : K →+* ℂ) : (t.polynomial θ).eval (e θ) = 0 := by
  obtain ⟨b, hb⟩ := t.valid
  rw [polynomial, t.multiplication_eq θ b hb, embedding_charpoly]
  exact Finset.prod_eq_zero (Finset.mem_univ e) (sub_self _)

theorem residual_iff (θ : K) (z : ℚ × ℚ) (ε : ℚ) :
    rationalResidual (t.multiplication θ) z < (ε^t.rank)^2 ↔
      ‖(t.polynomial θ).eval (gaussian z)‖^2 < ((ε : ℝ)^t.rank)^2 := by
  have cast : ((rationalResidual (t.multiplication θ) z : ℚ) : ℝ) <
      (((ε^t.rank)^2 : ℚ) : ℝ) ↔ rationalResidual (t.multiplication θ) z < (ε^t.rank)^2 :=
    Rat.cast_lt
  rw [← cast, rationalResidual_eq, Rat.cast_pow, Rat.cast_pow]
  rfl

theorem nearby (θ : K) (z : ℚ × ℚ) {ε : ℚ} (hε : 0 < ε)
    (small : rationalResidual (t.multiplication θ) z < (ε^t.rank)^2) :
    ∃ e : K →+* ℂ, ‖gaussian z - e θ‖ < (ε : ℝ) := by
  obtain ⟨b, hb⟩ := t.valid
  have h := (t.residual_iff θ z ε).mp small
  rw [polynomial, t.multiplication_eq θ b hb] at h
  exact exists_near_embedding b θ (gaussian z) (by exact_mod_cast hε) h

end RationalTable
end Q476.Growth
