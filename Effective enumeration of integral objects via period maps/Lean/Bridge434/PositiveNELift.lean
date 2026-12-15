import PositiveNormAction
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech OAI.NumberTheory.Transcendence
namespace Positive
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 3000
set_option backward.isDefEq.respectTransparency false


theorem ne_lift {R U X Y W : Scheme.{0}} (s t : R ⟶ U) [Etale t]
    (a : X ⟶ U) (π : X ⟶ W) [Mono (prod.lift π a)]
    (j : Y ⟶ X) [QuasiCompact j] [QuasiSeparated j]
    (h : pullback t a ⟶ X) (l : pullback t (j ≫ a) ⟶ Y)
    (hπ : h ≫ π = pullback.snd t a ≫ π) (ha : h ≫ a = pullback.fst t a ≫ s)
    (lπ : l ≫ j ≫ π = pullback.snd t (j ≫ a) ≫ j ≫ π)
    (la : l ≫ j ≫ a = pullback.fst t (j ≫ a) ≫ s) :
    ∃ v : pullback t (j.fromNormalization ≫ a) ⟶ j.normalization,
      v ≫ j.fromNormalization ≫ π =
        pullback.snd t (j.fromNormalization ≫ a) ≫ j.fromNormalization ≫ π ∧
      v ≫ j.fromNormalization ≫ a = pullback.fst t (j.fromNormalization ≫ a) ≫ s ∧
      actionPullbackMap t (j.fromNormalization ≫ a) j.toNormalization
        (show j.toNormalization ≫ j.fromNormalization ≫ a = j ≫ a by
          rw [← Category.assoc,j.toNormalization_fromNormalization]) ≫ v =
        l ≫ j.toNormalization := by
  let p := j.fromNormalization
  let i := j.toNormalization
  have ip : i ≫ p = j := j.toNormalization_fromNormalization
  have ia : i ≫ p ≫ a = j ≫ a := by rw [← Category.assoc,ip]
  let k := actionPullbackMap t (p ≫ a) i ia
  let r := actionPullbackMap t a p rfl
  have hk : IntegralLLP k :=
    (IntegralLLP.toNormalization j).base_change
      (actionPullbackMap_square t (p ≫ a) i ia).flip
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
  obtain ⟨v,hv1,hv⟩ := hk.lift (i := p) (a := l ≫ i) (b := r ≫ h) e
  refine ⟨v,?_,?_,hv1⟩
  · rw [← Category.assoc,hv,Category.assoc,hπ]
    unfold r
    rw [actionPullbackMap_snd_assoc]
  · rw [← Category.assoc,hv,Category.assoc,ha]
    unfold r
    rw [actionPullbackMap_fst_assoc]


#print axioms ne_lift
end
end Positive
