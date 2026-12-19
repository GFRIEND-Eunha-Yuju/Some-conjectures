import TestComponent51Cert
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry Q478.External
open Set
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Whole.Component51
variable {X Y Z : Scheme.{0}}
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D] {K : IntermediateField ℚ ℂ}
  {a : Z ⟶ D.U} {z : Z ⟶ Sp K} (A : AtlasAction D a z)

include A in
/-- Reuse the *same* field of definition as that of the certificate for
one clopen subnode. The pullback of that subnode need not stay connected.
The chosen action over the extension need not be the pullback action. -/
theorem extend_field [Mono (prod.lift z a)] (j : Y ⟶ Z)
    [IsOpenImmersion j] [IsClosedImmersion j]
    (cert : HasAtlasCertificate D (j ≫ a) (j ≫ z)) : HasAtlasCertificate D a z := by
  obtain ⟨F,hF,h,T,u,y,s,B,hB⟩ := cert
  let t := Sp.map (IntermediateField.inclusion h).toRingHom
  let v := pullback.fst z t
  let f := pullback.snd z t
  have sq : IsPullback v f z t := IsPullback.of_hasPullback _ _
  let i := sq.lift (u ≫ j) y ((Category.assoc ..).trans s.w)
  have ei : i ≫ v = u ≫ j := sq.lift_fst ..
  have fi : i ≫ f = y := sq.lift_snd ..
  have si : IsPullback u i j v := by
    refine IsPullback.of_bot ?_ ei.symm sq
    rw [fi]; exact s
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) si inferInstance
  have : IsClosedImmersion i := MorphismProperty.of_isPullback (P := @IsClosedImmersion) si inferInstance
  have := mono_prod_lift_baseChange a sq
  have ea : i ≫ v ≫ a = u ≫ j ≫ a := by rw [← Category.assoc,ei,Category.assoc]
  refine ⟨F,hF,h,_,v,f,sq,A.baseChange sq,?_⟩
  apply extend_cert (B := B) (j := i) _ fi hB
  intro P r x w hw
  have ends := B.ends hw
  have e : r ≫ D.t = (x ≫ i) ≫ v ≫ a := by rw [Category.assoc,ea,ends.1]
  refine ⟨e,?_⟩
  apply (cancel_mono (prod.lift f (v ≫ a))).mp
  apply prod.hom_ext
  · simp only [Category.assoc,prod.lift_fst,(A.baseChange sq).over,pullback.lift_snd_assoc,fi,ends.2.2]
  · simp only [Category.assoc,prod.lift_snd,(A.baseChange sq).source,pullback.lift_fst_assoc,ea,ends.2.1]

#print axioms extend_field
end Positive.Whole.Component51
end
