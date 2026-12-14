import Q474.ChartInput
import Q474.Decision.PrimitiveCoeff

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective Q474.Decision Q474.Decision.FieldCode
namespace Q474
noncomputable section
set_option synthInstance.maxSize 5000
attribute [local effect] effective_primitiveCoeff

def chartPacket (rel : List Rational.Code) (q : EqProjective) (i : ℕ)
    (h g : HeightCode) (ps : List Poly) (d : ℕ) : Input :=
  chartInput (primitiveCoeff rel) (q.chart i) h g (Geometry.chartContact q.1 ps) (1,d)

set_option maxHeartbeats 2500000 in
theorem effective_chartPacket :
    Can (INPUT (rel : List Rational.Code) (q : EqProjective) (i : ℕ)
      (h g : HeightCode) (ps : List Poly) (d : ℕ), getE (chartPacket rel q i h g ps d)) := by
  eff_intro' rel q i h g ps d
  eff_have : getE (q.chart i)
  · eff_apply (eff_iff_computable.mpr EqProjective.primrec_chart.to_comp) (q,i)
    eff
  eff_have : getE (ProjectiveEmbedding.chartRecipe q.1)
  · eff_apply (eff_iff_computable.mpr ProjectiveEmbedding.primrec_chartRecipe.to_comp) q.1
    eff
  unfold chartPacket chartInput Geometry.chartContact ContactCode.homogeneous
  eff

theorem chartPacket_encoded {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    [IsIntegral X] (π : X ⟶ sp K) [Smooth π] [IsProjective π]
    (D : X.IdealSheafData) (nc : HasNormalCrossings D)
    (A : X.Modules) (line : IsLine A) (big : Big π A)
    (H : Presentation (FixedRank.logCanonicalBundle π D)) (G : Presentation A)
    (c : Solvers.Homogeneous π D.support)
    (e : ProjectiveEmbedding π) (i : Fin e.n) (hp : ((e.patch i).U : Set X).Nonempty)
    (d : ℕ) (hd : 0 < d) (a : K) (rel : List Rational.Code) (q : EqProjective)
    (h g : HeightCode) (ps : List Poly)
    (ha : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (hr : Rational.Relation a rel)
    (hq : q.Encodes a e) (hh : H.Realizes (𝟙 X) (e.patch i) a h)
    (hg : G.Realizes (𝟙 X) (e.patch i) a g)
    (hc : c.HasCode a (e.patch i) (Geometry.chartContact e.n ps)) :
    (projectiveInput π D nc A line big H G (Sum.inr c) (e.patch i) hp
      (1 / (d : ℚ)) (by positivity)).Encoded a (chartPacket rel q i h g ps d) := by
  apply chartInput_encoded
  · exact primitiveCoeff_represents ha hr
  · simp [RatCode.val,decodeRat]
  · exact hq.chart i
  · exact hh
  · exact hg
  · rw [hq.1]
    exact hc

end
end Q474
