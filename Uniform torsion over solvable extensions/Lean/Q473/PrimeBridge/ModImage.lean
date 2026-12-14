import Mathlib

/-! The finite image of a general linear representation reduced modulo p. -/

noncomputable section

namespace Q473.PrimeBridge

variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
  {Γ : Type*} [Group Γ] (τ : Γ →* Matrix.GeneralLinearGroup N ℤ_[p])

/-- Reduce a representation entrywise to the residue field. -/
def modRepresentation : Γ →* Matrix.GeneralLinearGroup N (ZMod p) :=
  (Matrix.GeneralLinearGroup.map (n := N) (PadicInt.toZMod (p := p))).comp τ

theorem modRepresentation_apply (g : Γ) (a b : N) :
    (modRepresentation τ g).val a b = PadicInt.toZMod ((τ g).val a b) := rfl

/-- Taking the image in the target keeps the group in universe zero. -/
abbrev ModImage : Type := ↥((modRepresentation τ).range)

theorem modImage_finite : Finite (ModImage τ) := by
  infer_instance

def modProjection : Γ →* ModImage τ :=
  (modRepresentation τ).rangeRestrict

theorem modProjection_surjective : Function.Surjective (modProjection τ) :=
  (modRepresentation τ).rangeRestrict_surjective

/-- The image group acts by its underlying matrices. -/
def modAction : ModImage τ →* Matrix N N (ZMod p) where
  toFun g := g.val.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem modAction_injective : Function.Injective (modAction τ) := by
  intro g h heq
  exact Subtype.ext (Units.ext heq)

theorem modAction_apply (g : Γ) (a b : N) :
    modAction τ (modProjection τ g) a b = PadicInt.toZMod ((τ g).val a b) := rfl

/-- Reducing an integral vector intertwines the original and finite actions. -/
theorem modAction_mulVec (g : Γ) (x : N → ℤ_[p]) :
    (modAction τ (modProjection τ g)).mulVec (fun i => PadicInt.toZMod (x i)) =
      fun i => PadicInt.toZMod ((τ g).val.mulVec x i) := by
  funext a
  change (∑ b, PadicInt.toZMod ((τ g).val a b) * PadicInt.toZMod (x b)) =
    PadicInt.toZMod (∑ b, (τ g).val a b * x b)
  simp only [map_sum, map_mul]

end Q473.PrimeBridge
