import SplitSurj
import CechOpenPlace
open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem split_tower {K M : IntermediateField ℚ ℂ} [NumberField K] [NumberField M]
    [Algebra K M] (s : List (𝓞 K)) {D : Atlas (placeOpen K s).toScheme}
    (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)
    (x : Spec (CommRingCat.of M) ⟶ D.U)
    (hx : x ≫ D.p = affineMap K M ≫ b) :
    x ≫ D.p ≫ (placeOpen K s).ι = affineMap (𝓞 K) M := by
  rw [← Category.assoc,hx,Category.assoc,hb]
  unfold affineMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext y
  exact congrArg (fun a : M => (a : ℂ)) (IsScalarTower.algebraMap_apply (𝓞 K) K M y).symm

#print axioms split_tower
end
end ZeroJoin
