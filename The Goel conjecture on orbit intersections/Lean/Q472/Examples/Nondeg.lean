import Mathlib

/-!
In the scalar example of §6, the three signed terms sum to zero.  The
nondegeneracy test below concerns subsums only.  Integrality of the trace
and the height estimate are separate parts of the example.
-/

namespace Q472.Examples.Nondeg

def NoProperZero (a b c : ℝ) : Prop :=
  ∀ s : Finset (Fin 3), s.Nonempty → s ⊂ Finset.univ →
    (∑ i ∈ s, ![a, b, c] i) ≠ 0

private theorem proper_subsets :
    ∀ s : Finset (Fin 3), s.Nonempty → s ⊂ Finset.univ →
      s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} := by
  decide

theorem noProperZero_of_pos (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (he : a = b + c) : NoProperZero a (-b) (-c) := by
  intro s hs hproper
  have h0 : ![a, -b, -c] (0 : Fin 3) = a := rfl
  have h1 : ![a, -b, -c] (1 : Fin 3) = -b := rfl
  have h2 : ![a, -b, -c] (2 : Fin 3) = -c := rfl
  rcases proper_subsets s hs hproper with rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro hz <;> norm_num [h0, h1, h2] at hz <;> linarith

theorem noProperZero_trace (u : ℝ) (m : ℕ) (hu : 0 < u) (hm : 0 < m) :
    NoProperZero ((m : ℝ) * (u ^ m + (u⁻¹) ^ m))
      (-((m : ℝ) * u ^ m)) (-((m : ℝ) * (u⁻¹) ^ m)) := by
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  exact noProperZero_of_pos _ _ _
    (mul_pos hmr (pow_pos hu m)) (mul_pos hmr (pow_pos (inv_pos.mpr hu) m))
    (mul_add _ _ _)

end Q472.Examples.Nondeg
