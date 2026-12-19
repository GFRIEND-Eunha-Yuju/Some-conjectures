import PositiveNELift
import PositiveNEInverse
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech OAI.NumberTheory.Transcendence
namespace Positive
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 3000
set_option backward.isDefEq.respectTransparency false


variable {S X Y W : Scheme.{0}} {D : Atlas S}

private theorem ne_reverse {a : X ⟶ D.U} {π : X ⟶ W}
    (h : pullback D.t a ⟶ X)
    (hπ : h ≫ π = pullback.snd D.t a ≫ π)
    (ha : h ≫ a = pullback.fst D.t a ≫ D.s) :
    ∃ v : pullback D.s a ⟶ X, v ≫ π = pullback.snd D.s a ≫ π ∧
      v ≫ a = pullback.fst D.s a ≫ D.t := by
  let u : pullback D.s a ⟶ pullback D.t a :=
    pullback.lift (pullback.fst D.s a ≫ D.inv) (pullback.snd D.s a)
      (by rw [Category.assoc, D.inv_t, pullback.condition])
  refine ⟨u ≫ h,?_,?_⟩
  · rw [Category.assoc, hπ, ← Category.assoc]
    unfold u
    rw [pullback.lift_snd]
  · rw [Category.assoc, ha, ← Category.assoc]
    unfold u
    rw [pullback.lift_fst, Category.assoc, D.inv_s]

theorem norm_action_etale (a : X ⟶ D.U) (π : X ⟶ W) [Mono (prod.lift π a)]
    (j : Y ⟶ X) [Mono j] [QuasiCompact j] [QuasiSeparated j]
    (hx : HasAction D a π) (hy : HasAction D (j ≫ a) (j ≫ π)) :
    ∃ h : pullback D.t (j.fromNormalization ≫ a) ⟶ j.normalization, Etale h ∧
      h ≫ j.fromNormalization ≫ π =
        pullback.snd D.t (j.fromNormalization ≫ a) ≫ j.fromNormalization ≫ π ∧
      h ≫ j.fromNormalization ≫ a = pullback.fst D.t (j.fromNormalization ≫ a) ≫ D.s := by
  obtain ⟨f,fπ,fa⟩ := hx
  obtain ⟨l,lπ,la⟩ := hy
  obtain ⟨g,gπ,ga⟩ := ne_reverse (D := D) f fπ fa
  obtain ⟨m,mπ,ma⟩ := ne_reverse (D := D) l lπ la
  obtain ⟨h,hπ,ha,lh⟩ := ne_lift D.s D.t a π j f l fπ fa lπ la
  obtain ⟨v,vπ,va,mv⟩ := ne_lift D.t D.s a π j g m gπ ga mπ ma
  refine ⟨h,?_,hπ,ha⟩
  let c := j.fromNormalization ≫ a
  let e : pullback D.t c ≅ pullback D.s c :=
    ⟨pullback.lift _ _ ha.symm, pullback.lift _ _ va.symm,
      ne_comp_id D.s D.t a π j j.toNormalization j.fromNormalization
        (IntegralLLP.toNormalization j) j.toNormalization_fromNormalization
        h v l m hπ ha vπ va la lh mv,
      ne_comp_id D.t D.s a π j j.toNormalization j.fromNormalization
        (IntegralLLP.toNormalization j) j.toNormalization_fromNormalization
        v h m l vπ va hπ ha ma mv lh⟩
  have he : e.hom ≫ pullback.snd D.s c = h := pullback.lift_snd _ _ ha.symm
  have : Etale (pullback.snd D.s c) := MorphismProperty.of_isPullback (P := @Etale)
    (IsPullback.of_hasPullback D.s c) D.sourceEtale
  have iso_etale {P Q : Scheme.{0}} (i : P ≅ Q) : Etale i.hom := by infer_instance
  have : Etale e.hom := iso_etale e
  rw [← he]
  infer_instance

#print axioms norm_action_etale
end
end Positive
