import CechTwist
import CechTwistNatural
import CechTwistEquiv

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Datum.Frame
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false
variable {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {b : Spec (CommRingCat.of K) ⟶ S}
  (F : d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ b))

def galoisTwist : Twist K D F.anchor where
  arrow := F.galoisArrow
  source := F.galoisArrow_s
  target := F.galoisArrow_t
  unit := F.galoisArrow_one
  cocycle := F.galoisArrow_mul

private theorem congr_act {T : Scheme.{0}} {u : T ⟶ S} {G H : d.Frame u}
    {r : T ⟶ D.R} {hG : G.CanAct r} {hH : H.CanAct r} (e : G = H) :
    G.act r hG = H.act r hH := by
  subst H
  rfl

theorem targetEquiv_move (σ : M ≃ₐ[K] M)
    (r : {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = F.anchor}) :
    F.targetEquiv (F.galoisTwist.move σ r) =
      (F.targetEquiv r).restrict _ (galois_over (b := b) σ) := by
  obtain ⟨h, e⟩ := F.transition_spec _ (galois_over (b := b) σ)
  rw [targetEquiv_apply, targetEquiv_apply, restrict_act]
  have hs : (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r.val) ≫ D.t =
      F.galoisArrow σ ≫ D.s := by rw [Category.assoc, r.property, galoisArrow_s]
  have hh : (F.restrict _ (galois_over (b := b) σ)).CanAct
      (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r.val) := by
    rw [canAct_iff, Category.assoc, r.property, anchor_pull]
  exact (F.act_comp (F.galoisArrow σ) _ h hs).symm.trans (congr_act (hH := hh) e)

theorem targetEquiv_equivariant (σ : M ≃ₐ[K] M)
    (r : {r : Spec (CommRingCat.of M) ⟶ D.R // r ≫ D.t = F.anchor}) :
    letI := F.galoisTwist.action
    letI := naturalAction K M d b
    F.targetEquiv (σ • r) = σ • F.targetEquiv r :=
  F.targetEquiv_move σ r

#print axioms targetEquiv_equivariant
end
end Bridge434.Cech.Datum.Frame
