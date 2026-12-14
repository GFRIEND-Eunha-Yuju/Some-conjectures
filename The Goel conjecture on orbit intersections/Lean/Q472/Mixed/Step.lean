import Mathlib

/-!
Q472, §4. On an arithmetic progression where the curve equation of (4)
holds, the orbit induces a scalar recurrence. The hypothesis that the
sampled orbit has infinite range comes from the infinite-order root.
Polynomiality is needed only in the subsequent extension of the identity.
-/

namespace Q472.Mixed.Step

variable {V : Type*} (f : V → V) (y : V) (b d : ℕ)

theorem sampled_succ (k : ℕ) :
    f^[b + d * (k + 1)] y = f^[d] (f^[b + d * k] y) := by
  rw [show b + d * (k + 1) = d + (b + d * k) by ring, Function.iterate_add_apply]

variable (P : ℚ → V) (read : V → ℚ)

theorem readout_succ
    (hcurve : ∀ k : ℕ, P (read (f^[b + d * k] y)) = f^[b + d * k] y) (k : ℕ) :
    read (f^[b + d * (k + 1)] y) =
      read (f^[d] (P (read (f^[b + d * k] y)))) := by
  rw [hcurve k, sampled_succ f y b d k]

theorem curve_step
    (hcurve : ∀ k : ℕ, P (read (f^[b + d * k] y)) = f^[b + d * k] y) (k : ℕ) :
    P (read (f^[d] (P (read (f^[b + d * k] y))))) =
      f^[d] (P (read (f^[b + d * k] y))) := by
  rw [hcurve k, ← sampled_succ f y b d k]
  exact hcurve (k + 1)

theorem infinite_readouts
    (hcurve : ∀ k : ℕ, P (read (f^[b + d * k] y)) = f^[b + d * k] y)
    (h : Set.Infinite (Set.range (fun k : ℕ => f^[b + d * k] y))) :
    Set.Infinite (Set.range (fun k : ℕ => read (f^[b + d * k] y))) := by
  intro hfinite
  apply h
  apply (hfinite.image P).subset
  rintro _ ⟨k, rfl⟩
  exact ⟨read (f^[b + d * k] y), ⟨k, rfl⟩, hcurve k⟩

end Q472.Mixed.Step
