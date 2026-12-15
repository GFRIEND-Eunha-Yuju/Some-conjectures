import PositiveActionPullback
import PositiveActionEtale
import OAI.NumberTheory.Transcendence.Deep.PBC.Integral
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech OAI.NumberTheory.Transcendence
namespace Positive
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 3000
set_option backward.isDefEq.respectTransparency false

variable {S X Y W : Scheme.{0}} {D : Atlas S}
theorem norm_action (a : X ⟶ D.U) (π : X ⟶ W) [Mono (prod.lift π a)]
    (j : Y ⟶ X) [QuasiCompact j] [QuasiSeparated j]
    (hx : HasAction D a π) (hy : HasAction D (j ≫ a) (j ≫ π)) :
    HasAction D (j.fromNormalization ≫ a) (j.fromNormalization ≫ π) := by
  obtain ⟨h,hπ,ha⟩ := hx
  obtain ⟨l,lπ,la⟩ := hy
  let p := j.fromNormalization
  let i := j.toNormalization
  have ip : i ≫ p = j := j.toNormalization_fromNormalization
  have ia : i ≫ p ≫ a = j ≫ a := by rw [← Category.assoc,ip]
  let k := actionPullbackMap D.t (p ≫ a) i ia
  let r := actionPullbackMap D.t a p rfl
  have hk : IntegralLLP k :=
    (IntegralLLP.toNormalization j).base_change
      (actionPullbackMap_square D.t (p ≫ a) i ia).flip
  have e : (l ≫ i) ≫ p = k ≫ r ≫ h := by
    apply (cancel_mono (prod.lift π a)).mp
    apply prod.hom_ext
    · simp only [Category.assoc,prod.lift_fst,hπ]
      rw [← Category.assoc i,ip,lπ]
      unfold r k
      rw [actionPullbackMap_snd_assoc,actionPullbackMap_snd_assoc,
        ← Category.assoc i,ip]
    · simp only [Category.assoc,prod.lift_snd,ha]
      rw [ia,la]
      unfold r k
      rw [actionPullbackMap_fst_assoc,actionPullbackMap_fst_assoc]
  obtain ⟨v,_,hv⟩ := hk.lift (i := p) (a := l ≫ i) (b := r ≫ h) e
  refine ⟨v,?_,?_⟩
  · rw [← Category.assoc,hv,Category.assoc,hπ]
    unfold r
    rw [actionPullbackMap_snd_assoc]
  · rw [← Category.assoc,hv,Category.assoc,ha]
    unfold r
    rw [actionPullbackMap_fst_assoc]

#print axioms norm_action
end
end Positive
