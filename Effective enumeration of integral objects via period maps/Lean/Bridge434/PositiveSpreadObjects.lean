import PositiveSpreadBase
import PositiveSpreadChain
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Spread
namespace Positive
noncomputable section
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

theorem spread_objects (X V N Y : SchFT ℂ) :
    From (⊥ : Finset ℂ) fun c _ =>
      Lifts (fun i : Scope c => SFT (parameterTower.obj i.idx)) X
        (fun T => Nonempty (Unif parameterTower T)) ∧
      Lifts (fun i : Scope c => SFT (parameterTower.obj i.idx)) V
        (fun T => Nonempty (Unif parameterTower T)) ∧
      Lifts (fun i : Scope c => SFT (parameterTower.obj i.idx)) N
        (fun T => Nonempty (Unif parameterTower T)) ∧
      Lifts (fun i : Scope c => SFT (parameterTower.obj i.idx)) Y
        (fun T => Nonempty (Unif parameterTower T)) :=
  (spread_obj_from parameterTower X (sft_fp X) ⊥).and
    ((spread_obj_from parameterTower V (sft_fp V) ⊥).and
      ((spread_obj_from parameterTower N (sft_fp N) ⊥).and
        (spread_obj_from parameterTower Y (sft_fp Y) ⊥)))

theorem node_natural {c : Finset ℂ} (Z : SchFT qbar)
    {T : Scheme.{0}} (a : Z.X ⟶ T) :
    (parameterNode Z c).tower.Natural (Tower.const (Scope c) T)
      (fun i => (Z.cart (parameterMap i.idx)).hom ≫ a) := by
  intro i j h
  change ((parameterNode Z c).cart h).hom ≫ (Z.cart (parameterMap i.idx)).hom ≫ a =
    ((Z.cart (parameterMap j.idx)).hom ≫ a) ≫ 𝟙 _
  rw [← Category.assoc,parameter_projection,Category.comp_id]

#print axioms spread_objects
#print axioms node_natural
end
end Positive
