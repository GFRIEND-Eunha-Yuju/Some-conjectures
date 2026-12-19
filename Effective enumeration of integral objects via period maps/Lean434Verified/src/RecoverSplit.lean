import RecoverSplitFrame
import GaloisPair
import CechTwist

open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech.Twist
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2000

variable {K M : Type} [Field K] [Field M] [Algebra K M]
  {S A W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {f : Spec (CommRingCat.of K) ⟶ S} {a : A ⟶ S}
  {x : Spec (CommRingCat.of M) ⟶ D.U}



theorem splitLift_galois (g : W ⟶ Spec (CommRingCat.of M)) (u : W ⟶ A)
    (h : g ≫ (Spec.map (CommRingCat.ofHom (algebraMap K M))) ≫ f = u ≫ a) (σ : M ≃ₐ[K] M) :
    splitLift g u h ≫ galoisPair (pullback.fst f a) σ =
      splitLift (g ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) u
        (by rw [Category.assoc, Datum.Frame.galois_over (b := f) σ, h] :
          (g ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) ≫ (Spec.map (CommRingCat.ofHom (algebraMap K M))) ≫ f = u ≫ a) := by
  apply pullback.hom_ext
  · simp
  · apply pullback.hom_ext
    · simp only [Category.assoc, galoisPair_snd_assoc, splitLift,
        pullback.lift_snd_assoc, pullback.lift_fst, galoisPair_over]
    · simp only [Category.assoc, galoisPair_snd_assoc, splitLift_snd_snd]

theorem recover_split [Etale a] [Surjective a] (c : Twist K D x) (d : Datum D a)
    (z : pullback (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f a) ⟶ D.R)
    (ht : z ≫ D.t = pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f a) ≫ x)
    (hs : z ≫ D.s = pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f a) ≫ pullback.snd f a ≫ d.obj)
    (he : pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f (base a)) ≫ pullback.snd f (base a) ≫ d.arrow =
      splitRatio (D := D) z x ht)
    (eqv : ∀ σ : M ≃ₐ[K] M, ∃ e, D.join (galoisPair (pullback.fst f a) σ ≫ z)
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f a) ≫ c.arrow σ) e = z) :
    ∃ F : d.Frame ((Spec.map (CommRingCat.ofHom (algebraMap K M))) ≫ f), F.anchor = x ∧ ∀ σ, F.galoisArrow σ = c.arrow σ := by
  let F := recoverSplitFrame d z ht hs he
  have ha : F.anchor = x := recoverSplitFrame_anchor d z ht hs he
  refine ⟨F, ha, ?_⟩
  intro σ
  let k := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have hk : k ≫ (Spec.map (CommRingCat.ofHom (algebraMap K M))) ≫ f = (Spec.map (CommRingCat.ofHom (algebraMap K M))) ≫ f := Datum.Frame.galois_over σ
  have hc : F.CanAct (c.arrow σ) := (F.canAct_iff _).mpr ((c.target σ).trans ha.symm)
  apply ((F.restrict k hk).principal F).unique (F.transition_spec k hk)
  refine ⟨hc, ?_⟩
  apply Datum.Frame.ext
  intro V g u h
  obtain ⟨e, hz⟩ := eqv σ
  have eq := congrArg (fun r => splitLift g u h ≫ r)
    (join_inv_of_join (D := D) _ _ _ e hz)
  rw [D.pre_join] at eq
  dsimp only [Datum.Frame.act, Datum.Frame.restrict, F, recoverSplitFrame]
  refine Eq.trans ?_ (eq.trans ?_)
  · apply Datum.join_congr
    · rw [← Category.assoc, splitLift_fst]
    · exact Category.assoc _ _ _
  · rw [← Category.assoc, ← Category.assoc, splitLift_galois]

#print axioms recover_split
end
end Bridge434.Cech.Twist
