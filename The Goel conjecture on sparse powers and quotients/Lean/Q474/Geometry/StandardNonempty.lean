import Q474.Geometry.ProjectionCode

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data

set_option maxHeartbeats 2200000 in
theorem semi_standard_nonempty :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : _root_.IsIntegral ℤ a) (_ : Rational.Relation a rel),
      ESCH K Y, INPUT (t : Shape) (g : Y ⟶ target t (base (Sp K))) (j : Fin t.n),
      ALL (_ : AlgebraicGeometry.IsIntegral Y.X) (hg : IsClosedImmersion g.hom),
        semi ((((shapeEmbedding g hg).patch j).U : Set Y.X).Nonempty)) := by
  eff_intro' K a rel hgen ha hr Y t g j hy hg
  let U := ((shapeEmbedding g hg).patch j).U
  eff_have : getE U
  · eff_apply SubAPI.ofSet K Y _ _
    all_goals try (eff; done)
    eff_change setData Y (((shapeEmbedding g hg).patch j).U : Set Y.X)
    rw [standard_range]
    eff
  eff_have : INPUT c : AGChart Y, semi (primeChart c)
  · eff_intro c
    unfold primeChart
    eff_apply can_semi_of_decide
    eff_apply effective_mv_ideal_prime (Fin c.P.n) K a rel c.P.eqns.ideal hgen ha hr <;> eff
  eff_have : INPUT c : AGChart Y, getE c.U
  · eff_intro c
    unfold AGChart.U
    eff
  eff_semi_via ∃ c : AGChart Y, primeChart c ∧ c.U ≤ U
  · eff
  · constructor
    · rintro ⟨c,hc,h⟩
      obtain ⟨x,hx⟩ := hc.nonempty
      exact ⟨x,h hx⟩
    · rintro ⟨x,hx⟩
      obtain ⟨c,hc,h⟩ := AGChart.exists_small (X := Y) (U := U) (x := x) hx
      exact ⟨c,primeChart.of_mem hc,h⟩

end
end Q474.Geometry

