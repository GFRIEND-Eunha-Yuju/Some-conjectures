import Mathlib.Algebra.Group.Action.Defs

namespace Q478.Hodge

variable {G X Y V : Type*} [Group G] [MulAction G Y] [MulAction G V]

/-- On a common domain of composable arrows the discrepancy fixes the source lift. -/
theorem liftCocycleRatio {s : Set X} {f m t : X → Y} {a b c : G}
    (first : ∀ x ∈ s, a • f x = m x)
    (second : ∀ x ∈ s, b • m x = t x)
    (direct : ∀ x ∈ s, c • f x = t x) :
    ∀ x ∈ s, (c⁻¹ * (b * a)) • f x = f x := by
  intro x hx
  rw [mul_smul, mul_smul, first x hx, second x hx, ← direct x hx,
    ← mul_smul, inv_mul_cancel, one_smul]

/-- Apply the source stabilizer condition to a fibre vector. In the geometric
application this condition comes from analytic continuation and centralization. -/
theorem liftTransportCocycle {s : Set X} {f m t : X → Y} {a b c : G} {v : V}
    (first : ∀ x ∈ s, a • f x = m x)
    (second : ∀ x ∈ s, b • m x = t x)
    (direct : ∀ x ∈ s, c • f x = t x)
    (fixed : ∀ g : G, (∀ x ∈ s, g • f x = f x) → g • v = v) :
    b • (a • v) = c • v := by
  have h := congrArg (fun w : V => c • w)
    (fixed _ (liftCocycleRatio first second direct))
  change c • ((c⁻¹ * (b * a)) • v) = c • v at h
  rw [← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul, mul_smul] at h
  exact h

end Q478.Hodge
