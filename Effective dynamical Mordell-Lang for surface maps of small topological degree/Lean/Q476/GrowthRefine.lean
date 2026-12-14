import Q476.GrowthFindRoot
import Q476.GrowthGaussianInterval

namespace Q476.Growth.ConjugateGrid

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]
  {t : RationalTable K} {u : BasisTable K} (g : ConjugateGrid t u)

theorem separation (i j : Fin t.rank) (hne : i ≠ j) :
    4 * (g.ε : ℝ) < ‖gaussian (g.z i) - gaussian (g.z j)‖ := by
  have pos := g.positive
  have h := (lt_distSq (r := 4*g.ε) (by positivity)).mp (g.apart i j hne)
  simpa using h

theorem labels : ∃ E : Fin t.rank ≃ (K →+* ℂ),
    ∀ i, ‖gaussian (g.z i) - E i g.θ‖ < (g.ε : ℝ) := by
  apply exists_embedding_equiv g.θ (fun i => gaussian (g.z i)) t.rank_eq
    (by exact_mod_cast g.positive) g.separation
  exact fun i => t.nearby g.θ (g.z i) g.positive (g.small i)

def radius (n : ℕ) : ℚ := g.ε / ((n : ℚ) + 1)

theorem radius_pos (n : ℕ) : 0 < g.radius n :=
  div_pos g.positive (by positivity)

theorem radius_le (n : ℕ) : (g.radius n : ℝ) ≤ (g.ε : ℝ) := by
  exact_mod_cast (show g.radius n ≤ g.ε from
    div_le_self g.positive.le (by simpa using (Nat.cast_nonneg (α := ℚ) n)))

theorem refinement_exists (i : Fin t.rank) (n : ℕ) :
    ∃ w : ℚ × ℚ, distSq w (g.z i) < (2*g.ε)^2 ∧
      rationalResidual (t.multiplication g.θ) w < ((g.radius n)^t.rank)^2 := by
  obtain ⟨E, close⟩ := g.labels
  obtain ⟨w, hw, small⟩ := near_gaussian
    (fun z => (t.polynomial g.θ).eval z) (t.polynomial g.θ).continuous
    (E i g.θ) (t.root g.θ (E i)) (g.radius_pos n) t.rank
  refine ⟨w, ?_, (t.residual_iff _ _ _).mpr small⟩
  have pos := g.positive
  apply (distSq_lt (r := 2*g.ε) (by positivity)).mpr
  have tri := dist_triangle (gaussian w) (E i g.θ) (gaussian (g.z i))
  rw [dist_comm (E i g.θ) (gaussian (g.z i))] at tri
  simp only [dist_eq_norm] at tri
  push_cast
  linarith only [tri, hw, close i, g.radius_le n]

def refineCenter (i : Fin t.rank) (n : ℕ) : ℚ × ℚ :=
  Encodable.choose (g.refinement_exists i n)

theorem refined (E : Fin t.rank ≃ (K →+* ℂ))
    (close : ∀ i, ‖gaussian (g.z i) - E i g.θ‖ < (g.ε : ℝ))
    (i : Fin t.rank) (n : ℕ) :
    ‖gaussian (g.refineCenter i n) - E i g.θ‖ < (g.radius n : ℝ) := by
  have h : distSq (g.refineCenter i n) (g.z i) < (2*g.ε)^2 ∧
      rationalResidual (t.multiplication g.θ) (g.refineCenter i n) < ((g.radius n)^t.rank)^2 :=
    Encodable.choose_spec (g.refinement_exists i n)
  refine refine_embedding_error g.θ (fun j => gaussian (g.z j)) E g.separation close ?_
    (g.radius_le n) (t.nearby _ _ (g.radius_pos n) h.2)
  have pos := g.positive
  simpa using (distSq_lt (r := 2*g.ε) (by positivity)).mp h.1

def evaluation (i : Fin t.rank) (j : Fin u.rank) : ComplexInterval :=
  (gridInterval (g.refineCenter i) g.ε).horner (g.coeff j)

theorem evaluation_correct : ∃ E : Fin t.rank ≃ (K →+* ℂ), ∀ i j,
    (g.evaluation i j).Encloses (E i (u.table j : K)) := by
  obtain ⟨E, close⟩ := g.labels
  refine ⟨E, ?_⟩
  intro i j
  rw [← g.equal j]
  exact ComplexInterval.horner_encloses (E i)
    (gridInterval_encloses (g.refineCenter i) g.ε (E i g.θ) (g.refined E close i))
    (g.coeff j)

end Q476.Growth.ConjugateGrid
