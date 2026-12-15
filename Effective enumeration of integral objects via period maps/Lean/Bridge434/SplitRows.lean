import FieldJointTable
import ZeroJoinReflect
open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} {U : Type} [CommRing U]
  {M : IntermediateField ℚ ℂ} [NumberField M]

theorem coord_joint (i : X ≅ Spec (CommRingCat.of U)) (a : Spec (CommRingCat.of M) ⟶ X)
    (b : Spec (CommRingCat.of qbar) ⟶ X) (h : jointBase M ≫ a = b) (u : U) :
    (coord i a u : ℂ) = (coord i b u : ℂ) := by
  have e : (IntermediateField.inclusion (nf_le_qbar M)).toRingHom.comp (coord i a) =
      coord i b := by
    apply ring_ext
    change Spec.map (CommRingCat.ofHom (coord i a) ≫
      CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom) = _
    rw [Spec.map_comp,coord_spec,coord_spec,← Category.assoc]
    rw [← h]
    rfl
  exact congrArg (fun x : qbar => (x : ℂ)) (DFunLike.congr_fun e u)

theorem can_joint_values :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], INPUT n : ℕ,
      ALL (a : Fin n → M) (b : Fin n → qbar) (_ : ∀ i, (a i : ℂ) = (b i : ℂ)),
      getE b ⟶ₑ getE a) := by
  eff_intro M _ n a b h hb i
  eff_change exactC (a i : ℂ)
  rw [h]
  eff

#print axioms coord_joint
#print axioms can_joint_values
end
end ZeroJoin
