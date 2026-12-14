import Q473.PrimeBridge.Witness
import Q473.PrimeBridge.ModImage
import Q473.DepthBridge.GLAction
import Q473.Limit.PadicBlocks
import Q473.Rank.Restriction

/-! Lifting stability of a subspace of the first residue module to the integral lattice. -/

namespace Q473.PrimeBridge

open Q473.Rank Q473.Limit Q473.DepthBridge

variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
  {Γ : Type*} [Group Γ] {r : ℕ}

/-- Reduction modulo p intertwines the integral block action and the diagonal
action of the finite image, in all copies simultaneously. -/
theorem firstLevel_blockReduction (τ : Γ →* Matrix.GeneralLinearGroup N ℤ_[p])
    (g : Γ) (x : ↥(padicLattice p (Fin r × N))) :
    letI := padicBlockAction p N (Matrix.GeneralLinearGroup N ℤ_[p]) r
    (fun j => PadicInt.toZMod ((padicLatticeEquiv p (Fin r × N)).symm (τ g • x) j)) =
      diagonalBlocks (modAction τ (modProjection τ g))
        (fun j => PadicInt.toZMod ((padicLatticeEquiv p (Fin r × N)).symm x j)) := by
  have hsingle (u : ↥(padicLattice p N)) :
      (fun a => PadicInt.toZMod ((padicLatticeEquiv p N).symm (τ g • u) a)) =
        (modAction τ (modProjection τ g)).mulVec
          (fun b => PadicInt.toZMod ((padicLatticeEquiv p N).symm u b)) := by
    obtain ⟨w, rfl⟩ := (padicLatticeEquiv p N).surjective u
    rw [glAction_transport, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (modAction_mulVec τ g w).symm
  exact funext fun j => congrFun (hsingle (padicBlock p N x j.1)) j.2

/-- A stable residue subspace has stable full inverse image in the Tate lattice. -/
theorem firstLevel_stable (τ : Γ →* Matrix.GeneralLinearGroup N ℤ_[p])
    (U : Subgroup (ModImage τ)) (W : Submodule (ZMod p) (Fin r × N → ZMod p))
    (hW : ∀ u ∈ U, Set.MapsTo (diagonalBlocks (I := Fin r) (modAction τ u))
      (W : Set (Fin r × N → ZMod p)) (W : Set (Fin r × N → ZMod p))) :
    letI := padicBlockAction p N (Matrix.GeneralLinearGroup N ℤ_[p]) r
    ∀ z ∈ U.comap (modProjection τ), Set.MapsTo (τ z • ·) (firstLevel W) (firstLevel W) := by
  letI := padicBlockAction p N (Matrix.GeneralLinearGroup N ℤ_[p]) r
  intro z hz x hx
  change (fun j => PadicInt.toZMod ((padicLatticeEquiv p (Fin r × N)).symm (τ z • x) j)) ∈ W
  rw [firstLevel_blockReduction τ z x]
  exact hW (modProjection τ z) hz hx

end Q473.PrimeBridge
