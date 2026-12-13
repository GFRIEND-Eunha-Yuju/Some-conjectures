import DegreeMean
import DegreeSharpPNT
open Filter Asymptotics Finset
namespace Guy

theorem D_sharp :
    (fun n : ℕ => D n - n / Real.log n * (1 + (3/2 - 2*Real.log 2)/Real.log n)) =O[atTop]
    (fun n => (n:ℝ)/Real.log n^3) :=
  D_sharp_of_pnt pi_sharp

theorem degree_expansion :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      |(deg i : ℝ) - ((n : ℝ)/Real.log n - n/Real.log n^2*dg i)| ≤ C*(n/Real.log n^3) := by
  obtain ⟨C,hC,h⟩ := degree_sharp pi_sharp
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with n hn hn2
  intro i
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), ← abs_of_pos (pow_pos hl 3), ← abs_mul]
  convert hn i using 2
  field_simp


#print axioms D_sharp
#print axioms degree_expansion
end Guy

