import WholeConnectedCurveLocal

/-! Descent of the curve bound on the actual complex atlas. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Q478.External Positive Positive.Active Positive.PathGeneration
open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 6500
namespace Positive.Whole.ConnectedCurve

/-- The complex chart is a faithfully flat base change of the generic one.
    Two strict specializations downstairs therefore lift to two upstairs. -/
theorem generic_curve_bound {K : IntermediateField ℚ ℂ} {S V : Scheme.{0}}
    (b : Sp K ⟶ S) (p : V ⟶ S) (ρ : K →+* ℂ)
    (hd : topologicalKrullDim (pullback (Sp.map ρ ≫ b) p : Scheme.{0}) ≤ 1) :
    topologicalKrullDim (pullback b p : Scheme.{0}) ≤ 1 := by
  let i := Sp.map ρ
  let t := pullback.fst (i ≫ b) p
  let v := pullback.snd (i ≫ b) p
  have he : (t ≫ i) ≫ b = v ≫ p := (Category.assoc _ _ _).trans pullback.condition
  let f := pullback.lift _ _ he
  have outer : IsPullback f t (pullback.fst b p) i := by
    refine IsPullback.mk' (pullback.lift_fst ..) ?_ ?_
    · intro W x y hf ht
      apply pullback.hom_ext ht
      simpa only [f,Category.assoc,pullback.lift_snd] using congrArg (· ≫ pullback.snd b p) hf
    · intro W x y hx
      have eg : y ≫ i ≫ b = (x ≫ pullback.snd b p) ≫ p := by
        rw [← Category.assoc,← hx,Category.assoc,pullback.condition,Category.assoc]
      refine ⟨pullback.lift _ _ eg,?_,pullback.lift_fst ..⟩
      apply pullback.hom_ext
      · simp only [f,t,Category.assoc,pullback.lift_fst,pullback.lift_fst_assoc,hx]
      · simp only [f,v,Category.assoc,pullback.lift_snd]
  obtain ⟨_,hs,ht⟩ := field_fpqc ρ
  have := MorphismProperty.of_isPullback (P := @Surjective) outer.flip hs
  have := MorphismProperty.of_isPullback (P := @Flat) outer.flip ht
  exact curve_bound_down f hd

end Positive.Whole.ConnectedCurve
