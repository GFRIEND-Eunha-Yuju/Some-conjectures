import SplitLaws
open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
variable {S A X Y W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {f : X ⟶ S} {a : A ⟶ S} {p : Y ⟶ X}

variable (z : pullback p (pullback.fst f a) ⟶ D.R)
    (x : Y ⟶ D.U) (ht : z ≫ D.t = pullback.fst p (pullback.fst f a) ≫ x)
    (obj : A ⟶ D.U)
    (hs : z ≫ D.s = pullback.snd p (pullback.fst f a) ≫ pullback.snd f a ≫ obj)

include hs in
theorem split_generic [Flat p] [Surjective p] (ho : obj ≫ D.p = a)
    (v : pullback f (base a) ⟶ D.R)
    (hv : pullback.snd p (pullback.fst f (base a)) ≫ v = splitRatio (D := D) z x ht) :
    ∃ d : GenericDatum D f a, d.obj = obj ∧ d.arrow = v := by
  haveI epi (V : Scheme.{0}) (b : V ⟶ X) : Epi (pullback.snd p b) :=
    Flat.epi_of_flat_of_surjective _
  have vs : v ≫ D.s = pullback.snd f (base a) ≫ p1 a ≫ obj := by
    apply (cancel_epi (pullback.snd p (pullback.fst f (base a)))).mp
    rw [← Category.assoc,hv,splitRatio_s (D := D) z x ht obj hs]
  have vt : v ≫ D.t = pullback.snd f (base a) ≫ p2 a ≫ obj := by
    apply (cancel_epi (pullback.snd p (pullback.fst f (base a)))).mp
    rw [← Category.assoc,hv,splitRatio_t (D := D) z x ht obj hs]
  refine ⟨⟨obj,ho,v,vs,vt,?_,?_⟩,rfl,rfl⟩
  · apply (cancel_epi (pullback.snd p (pullback.fst f a))).mp
    have h := splitRatio_diag (D := D) z x ht obj hs
    rw [← hv,splitMap_snd_assoc] at h
    exact h
  · refine ⟨by rw [Category.assoc,Category.assoc,vt,vs,restrictMap_snd_assoc,
      restrictMap_snd_assoc,p12_p2_assoc,p23_p1_assoc],?_⟩
    apply (cancel_epi (pullback.snd p (pullback.fst f (tripleBase a)))).mp
    obtain ⟨_,hc⟩ := splitRatio_cocycle (D := D) z x ht
    rw [D.pre_join]
    simp only [← hv,splitMap_snd_assoc] at hc
    exact hc

#print axioms split_generic
end
end Bridge434.Cech
