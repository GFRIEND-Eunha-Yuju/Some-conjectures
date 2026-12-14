import Mathlib
import Q473.Limit.PadicAction
import Q473.DepthBridge.GLAction

/-! Reduction of the integral general linear action and lifting of fixed vectors. -/

namespace Q473.DepthBridge

open Q473.Limit

variable (p : ℕ) [Fact p.Prime] (N : Type) [Fintype N] [DecidableEq N]

/-- The action on the lattice reduces to multiplication by the reduced matrix. -/
theorem glReduction_apply (n : ℕ) (g : Matrix.GeneralLinearGroup N ℤ_[p])
    (x : ↥(padicLattice p N)) :
    padicReduction p N n (g • x) =
      (g.val.map (PadicInt.toZModPow n)).mulVec (padicReduction p N n x) := by
  obtain ⟨u, rfl⟩ := (padicLatticeEquiv p N).surjective x
  rw [glAction_transport p N g u]
  funext a
  change PadicInt.toZModPow n (∑ b, g.val a b * u b) =
    ∑ b, PadicInt.toZModPow n (g.val a b) * PadicInt.toZModPow n (u b)
  simp only [map_sum, map_mul]

/-- The reduced output depends only on the two residue classes. -/
theorem glReduction_eq_of_congr (n : ℕ) (g g' : Matrix.GeneralLinearGroup N ℤ_[p])
    (x y : ↥(padicLattice p N))
    (hg : g.val.map (PadicInt.toZModPow n) = g'.val.map (PadicInt.toZModPow n))
    (hx : padicReduction p N n x = padicReduction p N n y) :
    padicReduction p N n (g • x) = padicReduction p N n (g' • y) := by
  rw [glReduction_apply, glReduction_apply, hg, hx]

/-- Every lift of a fixed residue vector is fixed modulo the given power. -/
theorem glReduction_fixed_of_lift (n : ℕ) (g : Matrix.GeneralLinearGroup N ℤ_[p])
    (x : ↥(padicLattice p N)) (z : N → ZMod (p ^ n))
    (hx : padicReduction p N n x = z)
    (hf : (g.val.map (PadicInt.toZModPow n)).mulVec z = z) :
    padicReduction p N n (g • x) = padicReduction p N n x := by
  rw [glReduction_apply, hx, hf]

/-- One lift works simultaneously for all elements of the subgroup. -/
theorem glReduction_exists_fixed_lift (n : ℕ)
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p])) (z : N → ZMod (p ^ n))
    (hf : ∀ g : Matrix.GeneralLinearGroup N ℤ_[p], g ∈ H →
      (g.val.map (PadicInt.toZModPow n)).mulVec z = z) :
    ∃ x : ↥(padicLattice p N), padicReduction p N n x = z ∧
      ∀ g : Matrix.GeneralLinearGroup N ℤ_[p], g ∈ H →
        padicReduction p N n (g • x) = padicReduction p N n x := by
  obtain ⟨x, hx⟩ := padicReduction_surjective p N n z
  exact ⟨x, hx, fun g hg => glReduction_fixed_of_lift p N n g x z hx (hf g hg)⟩

/-- Form of the lifting statement needed for a bound on the derived length. -/
theorem glReduction_exists_derived_fixed_lift (n : ℕ)
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p])) (h : ℕ) (z : N → ZMod (p ^ n))
    (hf : ∀ g : H, g ∈ Subgroup.derivedSeries H h →
      ((g : Matrix.GeneralLinearGroup N ℤ_[p]).val.map (PadicInt.toZModPow n)).mulVec z = z) :
    ∃ x : ↥(padicLattice p N), padicReduction p N n x = z ∧
      ∀ g : H, g ∈ Subgroup.derivedSeries H h →
        padicReduction p N n ((g : Matrix.GeneralLinearGroup N ℤ_[p]) • x) =
          padicReduction p N n x := by
  obtain ⟨x, hx⟩ := padicReduction_surjective p N n z
  exact ⟨x, hx, fun g hg => glReduction_fixed_of_lift p N n g.val x z hx (hf g hg)⟩

end Q473.DepthBridge
