import DengTerminalSheet

/-! # Positivity of the last nonzero order from the diagonal condition

At order zero the ordinary tensor factor is the trivial line. Its identity
supplies the terminal test without any separation hypothesis on differentials.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open Higgs SymBoundary
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {D : Set X} {n k ℓ : ℕ}
  {E : ModSh.{0,0,0} X.𝒪} {H : X.Line}
  {C : Chain (logCotangent π D) E} {i : H.toMod.Hom E}

/-- At order zero the cleared nonzero map and the diagonal bound would make
 the trivial line big on a nontrivial proper integral scheme. -/
theorem Chain.Last.pos_of_diagonal [IsIntegral X] [Nontrivial X] [IsProper π]
    (hk : C.Last i k) (h : SNCN π D n) (hH : Big (H / boundaryLine D ^ ℓ))
    (hle : k ≤ ℓ) (hpiece : (C.piece k).VB)
    (hweak : ∀ v : (C.θ k).ker.mod (genericPoint X), v ≠ 0 →
      DiagonalAt (H / boundaryLine D ^ ℓ) v) : 0 < k := by
  apply Nat.pos_of_ne_zero
  intro he
  subst k
  obtain ⟨u, hu⟩ := hk.clear h hpiece hle
  obtain ⟨x, hx⟩ := generic_kernel_tensor (C.θ 0) hpiece (power_vb h.dim.cot.vb 0) u hu.1
  have hzero : LineTests (power (cotangent π) 0) (1 : X.Line) :=
    LineTests.of_equiv (ModSh.Equiv.refl X.𝒪.self)
  exact not_big_one π ((hzero.terminalTest u hx hweak).big hH)

#print axioms Chain.Last.pos_of_diagonal
end Positive.Active.Deng
end
