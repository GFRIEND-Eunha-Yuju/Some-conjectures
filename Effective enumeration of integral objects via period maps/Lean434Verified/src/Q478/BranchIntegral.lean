import Mathlib

namespace Q478.Branch

/-- The concrete subring ℤ[1/6] of ℚ. -/
def sixthRing : Subring ℚ := Subring.closure ({1 / 6} : Set ℚ)

private def sixth : sixthRing :=
  ⟨1 / 6, Subring.subset_closure (Set.mem_singleton _)⟩

private theorem unit_of_inverse (a b : sixthRing) (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, (mul_comm b a).trans h⟩, rfl⟩

private theorem coe_two : (↑(2 : sixthRing) : ℚ) = 2 := by
  rw [show (2 : sixthRing) = 1 + 1 by ring]
  change (1 : ℚ) + 1 = 2
  norm_num

private theorem coe_three : (↑(3 : sixthRing) : ℚ) = 3 := by
  rw [show (3 : sixthRing) = 1 + 1 + 1 by ring]
  change (1 : ℚ) + 1 + 1 = 3
  norm_num

theorem two_unit : IsUnit (2 : sixthRing) := by
  apply unit_of_inverse 2 (3 * sixth)
  apply Subtype.ext
  change ((↑(2 : sixthRing) : ℚ) * ((↑(3 : sixthRing) : ℚ) * (1 / 6))) = 1
  norm_num [coe_two, coe_three]

theorem three_unit : IsUnit (3 : sixthRing) := by
  apply unit_of_inverse 3 (2 * sixth)
  apply Subtype.ext
  change ((↑(3 : sixthRing) : ℚ) * ((↑(2 : sixthRing) : ℚ) * (1 / 6))) = 1
  norm_num [coe_two, coe_three]

theorem vertex_constants :
    IsUnit (3 : sixthRing) ∧ IsUnit (3 - 1 : sixthRing) ∧
    IsUnit (4 : sixthRing) ∧ IsUnit (4 - 1 : sixthRing) := by
  rw [show (3 - 1 : sixthRing) = 2 by ring,
      show (4 - 1 : sixthRing) = 3 by ring,
      show (4 : sixthRing) = 2 ^ 2 by ring]
  exact ⟨three_unit, two_unit, two_unit.pow 2, three_unit⟩

def singularPoint (n : ℕ) : sixthRing × sixthRing × sixthRing :=
  (2 ^ (n + 1), 3, 0)

theorem singularPoint_spec (n : ℕ) :
    let p := singularPoint n
    IsUnit p.1 ∧ IsUnit p.2.1 ∧ IsUnit (p.2.1 - 1) ∧
    p.2.2 ^ 2 = (p.2.1 - 3) ^ 2 * (1 - 4 * p.1) ∧
    p.2.1 = 3 ∧ p.2.2 = 0 := by
  refine ⟨two_unit.pow (n + 1), three_unit, vertex_constants.2.1, ?_, rfl, rfl⟩
  simp [singularPoint]

theorem rational_coordinate_injective :
    Function.Injective (fun n : ℕ => ((singularPoint n).1 : ℚ)) := by
  intro m n h
  have hpow : (2 : ℚ) ^ (m + 1) = 2 ^ (n + 1) := by
    simpa [singularPoint, coe_two] using h
  exact Nat.add_right_cancel ((pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective hpow)

theorem singularPoint_injective : Function.Injective singularPoint := by
  intro m n h
  apply rational_coordinate_injective
  exact congrArg (fun p : sixthRing × sixthRing × sixthRing => (p.1 : ℚ)) h

theorem singularPoint_infinite : (Set.range singularPoint).Infinite :=
  Set.infinite_range_of_injective singularPoint_injective

theorem rational_coordinate_infinite :
    (Set.range (fun n : ℕ => ((singularPoint n).1 : ℚ))).Infinite :=
  Set.infinite_range_of_injective rational_coordinate_injective

end Q478.Branch
