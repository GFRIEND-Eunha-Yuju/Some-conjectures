import Mathlib.Algebra.Group.Subgroup.Ker

namespace Q478.Cover

variable {P G Q : Type*} [Group P] [Group G] [Group Q]

/-- Transport on the quotient fibre for the loop closed using the chosen chains. -/
def transportPerm (q : G →* Q) (g : G) : Equiv.Perm Q where
  toFun x := q g * x
  invFun x := (q g)⁻¹ * x
  left_inv x := inv_mul_cancel_left _ _
  right_inv x := mul_inv_cancel_left _ _

theorem transport_id (q : G →* Q) (x : Q) : transportPerm q 1 x = x := by
  change q 1 * x = x
  rw [map_one, one_mul]

theorem transport_comp (q : G →* Q) (h g : G) (x : Q) :
    transportPerm q (h * g) x = transportPerm q h (transportPerm q g x) := by
  change q (h * g) * x = q h * (q g * x)
  rw [map_mul, mul_assoc]

/-- The endpoint changes of frame intertwine old and new transport. -/
theorem transport_relabel (q : G →* Q) (source target g : G) (x : Q) :
    transportPerm q (target * g * source⁻¹) (transportPerm q source x) =
      transportPerm q target (transportPerm q g x) := by
  rw [transport_comp, ← transport_comp q source⁻¹ source, inv_mul_cancel,
    transport_id, transport_comp]

theorem restricted_stabilizer (q : G →* Q) (ρ : P →* G) (x : Q) :
    {g : P | q (ρ g) * x = x} = (↑(q.comp ρ).ker : Set P) := by
  ext g
  change q (ρ g) * x = x ↔ q (ρ g) = 1
  constructor
  · intro h
    exact mul_right_cancel (h.trans (one_mul x).symm)
  · intro h
    rw [h, one_mul]

end Q478.Cover
