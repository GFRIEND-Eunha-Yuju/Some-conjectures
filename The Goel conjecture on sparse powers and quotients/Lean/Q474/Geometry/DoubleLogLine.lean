import Q474.Geometry.DominatingSection
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Volume
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big

/-!
Pass from two boundary sections to the effective line needed for the
two applications of the truncated height inequality.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  {B D : Set X} {n : ℕ} {M : X.Line} {s t : X.Raw}

/-- Local divisibility where the logarithmic volume is a unit implies
effectivity for a combination of the two logarithmic canonical lines. -/
theorem eff_double_log_line (π : X ⟶ Sp k) [QuasiCompact π]
    (hB : SNCN π B n) (hD : SNC π D)
    (hs : (logCotangent π B).detLine.Reg s) (hs0 : X.atGen s ≠ 0)
    (ht : M.Reg t) (ht0 : X.atGen t ≠ 0)
    (h : ∀ x : X, Order.coheight x = 1 → IsDiscreteValuationRing (X.Os x) →
      IsUnit (s x) → t x * boundarySection B x ∣ boundarySection D x) :
    ∃ l : ℕ, Eff (logCanonical π B ^ l * logCanonical π D / M) := by
  have := hB.snc.smooth
  have hb := hB.snc.nc.isCartier
  have hd := hD.nc.isCartier
  have hb0 : X.atGen (boundarySection B) ≠ 0 :=
    nonZeroDivisors.ne_zero ((cuts_boundary hb).regular hb (genericPoint X))
  have hd0 : X.atGen (boundarySection D) ≠ 0 :=
    nonZeroDivisors.ne_zero ((cuts_boundary hd).regular hd (genericPoint X))
  obtain ⟨m, hm, he⟩ := eff_pow_mul_div_of_dvr π hs
    (ht.mul (cuts_boundary hb).reg) (cuts_boundary hd).reg hs0
    (by rw [map_mul]; exact mul_ne_zero ht0 hb0) hd0 h
  have hi := ((hB.logCanonical_iso.pow m).mul (.refl (boundaryLine D))).mul
    (.refl ((M * boundaryLine B)⁻¹))
  rw [div_eq_mul_inv, ← hi.eff_iff, ← div_eq_mul_inv] at he
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ l =>
    refine ⟨l, ?_⟩
    rw [pow_succ, logCanonical, ← mul_assoc, mul_right_comm _ (boundaryLine B) (boundaryLine D),
      mul_div_mul_right_eq_div, mul_assoc] at he
    exact he

end Q474.Geometry
