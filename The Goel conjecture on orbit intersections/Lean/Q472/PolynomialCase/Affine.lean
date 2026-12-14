import Q472.Lattice.Binary
import Q472.Decision.Interval

/-!
Decide whether a rational affine function takes a natural number value at
a natural number argument. Clearing denominators gives a single integer
equation with nonzero second coefficient. Bézout gives its integer line,
and the interval test checks nonnegativity of both coordinates.
-/

namespace Q472.PolynomialCase.Affine

open Q472.Lattice Q472.Decision.Interval

private def meetsQuadrant : Option Line → Bool
  | none => false
  | some s => intersects s.a s.b s.c s.d 0 0

private theorem meetsQuadrant_iff (out : Option Line) :
    meetsQuadrant out = true ↔ ∃ n m : ℕ, Represents out n m := by
  cases out with
  | none => simp [meetsQuadrant]
  | some s =>
    rw [meetsQuadrant, intersects_iff]
    constructor
    · rintro ⟨t, hx, hy⟩
      refine ⟨(s.x t).toNat, (s.y t).toNat, s, rfl, t, ?_, ?_⟩
      · exact (Int.toNat_of_nonneg (show 0 ≤ s.x t from hx)).symm
      · exact (Int.toNat_of_nonneg (show 0 ≤ s.y t from hy)).symm
    · rintro ⟨n, m, h⟩
      obtain ⟨t, hx, hy⟩ := (represents_some s n m).mp h
      refine ⟨t, ?_, ?_⟩
      · change 0 ≤ s.x t
        rw [hx]
        exact Int.natCast_nonneg n
      · change 0 ≤ s.y t
        rw [hy]
        exact Int.natCast_nonneg m

private theorem clear_iff (a b : ℚ) (n m : ℕ) :
    -(a.num * (b.den : ℤ)) * (n : ℤ) +
      ((a.den : ℤ) * (b.den : ℤ)) * (m : ℤ) = b.num * (a.den : ℤ) ↔
    (m : ℚ) = a * n + b := by
  have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_nz
  have hnuma := (div_eq_iff ha).mp (Rat.num_div_den a)
  have hnumb := (div_eq_iff hb).mp (Rat.num_div_den b)
  have identity :
      ((-(a.num * (b.den : ℤ)) * (n : ℤ) +
          ((a.den : ℤ) * (b.den : ℤ)) * (m : ℤ) : ℤ) : ℚ) -
        ((b.num * (a.den : ℤ) : ℤ) : ℚ) =
      ((m : ℚ) - (a * n + b)) * ((a.den : ℚ) * (b.den : ℚ)) := by
    push_cast
    rw [hnuma, hnumb]
    ring
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (mul_ne_zero ha hb)
    rw [← identity, h, sub_self, zero_mul]
  · intro h
    rw [h, sub_self, zero_mul] at identity
    exact_mod_cast (sub_eq_zero.mp identity)

/-- The slope may have either sign or vanish. Both indices may be zero. -/
def run (a b : ℚ) : Bool :=
  meetsQuadrant (Binary.solve (-(a.num * (b.den : ℤ)))
    ((a.den : ℤ) * (b.den : ℤ)) (b.num * (a.den : ℤ)))

theorem run_iff (a b : ℚ) :
    run a b = true ↔ ∃ n m : ℕ, (m : ℚ) = a * n + b := by
  have hd : (a.den : ℤ) * (b.den : ℤ) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast a.den_nz) (by exact_mod_cast b.den_nz)
  rw [run, meetsQuadrant_iff]
  apply exists_congr
  intro n
  apply exists_congr
  intro m
  rw [Binary.solve_iff _ _ _ _ _ (Or.inr hd), clear_iff]

end Q472.PolynomialCase.Affine
