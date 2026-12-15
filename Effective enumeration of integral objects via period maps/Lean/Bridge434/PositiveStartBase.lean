import PositiveStartEff
import ZeroJoinChart
import FieldJointTable
import CechOpenPlace
import CechChart

open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace Positive
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2300
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme} {U A B : Type}
    [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
    {d w k : ℕ} (T : Chart D U A B d w k)
    (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (hi : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
    (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)

include hi hb in
theorem start_over_iff (z : Spec (CommRingCat.of qbar) ⟶ D.U) :
    z ≫ D.p = jointBase K ≫ b ↔
      (coord T.u z).comp (algebraMap (𝓞 K) U) = startMap K := by
  rw [← cancel_mono (placeOpen K s).ι, Category.assoc, Category.assoc, ← hi, hb,
    ← Category.assoc, ← coord_spec]
  unfold affineMap jointBase jointMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  constructor
  · exact fun h => ring_ext h
  · intro h
    exact congrArg (fun f : 𝓞 K →+* qbar => Spec.map (CommRingCat.ofHom f)) h

include hi hb in
def startEquiv :
    letI := (startMap K).toAlgebra
    {z : Spec (CommRingCat.of qbar) ⟶ D.U // z ≫ D.p = jointBase K ≫ b} ≃
      (U →ₐ[𝓞 K] qbar) := by
  letI := (startMap K).toAlgebra
  have inv (f : U →+* qbar) :
      coord T.u (Spec.map (CommRingCat.ofHom f) ≫ T.u.inv) = f := by
    apply ring_ext
    rw [coord_spec]
    simp
  refine
    { toFun := fun z => { (coord T.u z.val) with commutes' := ?_ }
      invFun := fun f => ⟨Spec.map (CommRingCat.ofHom f.toRingHom) ≫ T.u.inv, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro a
    exact DFunLike.congr_fun ((start_over_iff T b hi hb _).mp z.property) a
  · rw [start_over_iff T b hi hb, inv]
    exact RingHom.ext fun u => f.commutes u
  · intro z
    apply Subtype.ext
    apply coord_inj T.u
    exact inv (coord T.u z.val)
  · intro f
    exact AlgHom.ext fun a => DFunLike.congr_fun (inv f.toRingHom) a

#print axioms startEquiv
end
end Positive
