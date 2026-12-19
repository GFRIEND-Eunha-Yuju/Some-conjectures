import DengTerminalSheet

/-! # Flattening blocks of right-associated tensor powers -/

noncomputable section
open AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace Positive.Active.Deng

variable {X : Scheme.{0}}

/-- Append the second power at the tensor unit ending the first one. -/
private def powerAppend (M : ModSh.{0,0,0} X.𝒪) (a b : ℕ) :
    ((power M a).tensor (power M b)).Equiv (power M (a + b)) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    exact (power M b).tensorLid
  | succ a ih =>
    rw [Nat.succ_add]
    exact (M.tensorAssoc (power M a) (power M b)).trans ((ModSh.Equiv.refl M).tensor ih)

/-- Flatten `d` blocks of size `k` in order, including empty blocks and degree zero. -/
def powerBlocks (M : ModSh.{0,0,0} X.𝒪) (k d : ℕ) :
    (power (power M k) d).Equiv (power M (k * d)) := by
  induction d with
  | zero => exact ModSh.Equiv.refl X.𝒪.self
  | succ d ih =>
    rw [Nat.mul_succ, Nat.add_comm (k * d) k]
    exact ((ModSh.Equiv.refl (power M k)).tensor ih).trans (powerAppend M k (k * d))

variable {M N : ModSh.{0,0,0} X.𝒪} {k d : ℕ}

/-- Flatten the target of a nonzero morphism. -/
theorem powerBlocks_comp_ne_zero {f : N.Hom (power (power M k) d)} (hf : f ≠ 0) :
    (powerBlocks M k d).toHom.comp f ≠ 0 := by
  intro h
  apply hf
  apply ModSh.Hom.ext
  funext x
  apply LinearMap.ext
  intro v
  apply ((powerBlocks M k d) x).map_eq_zero_iff.mp
  exact congrArg (fun g => g.stalk x v) h

/-- Flatten the source of a nonzero morphism by precomposing with the inverse. -/
theorem comp_powerBlocks_symm_ne_zero {f : (power (power M k) d).Hom N} (hf : f ≠ 0) :
    f.comp (powerBlocks M k d).symm.toHom ≠ 0 := by
  intro h
  apply hf
  apply ModSh.Hom.ext
  funext x
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := ((powerBlocks M k d).symm x).surjective v
  exact congrArg (fun g => g.stalk x w) h

#print axioms powerBlocks
#print axioms powerBlocks_comp_ne_zero
#print axioms comp_powerBlocks_symm_ne_zero

end Positive.Active.Deng
end
