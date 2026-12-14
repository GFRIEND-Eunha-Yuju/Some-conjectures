import Q474.Geometry.EffectiveGraph
import Q474.Geometry.AssembledQuery


open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode Q474.Counter

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData
set_option synthInstance.maxSize 3000


set_option maxHeartbeats 4000000 in
theorem effective_assembled_query :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel),
      ESCH K X Y, INPUT (s t : Shape) (f : X ⟶ target s (base (Sp K))) (p : Y ⟶ X)
        (g : Y ⟶ target t (base (Sp K))) (i : Fin s.n) (j : Fin t.n)
        (J : Y.X.IdealSheafData) (d : ℕ) (h v : HeightCode),
      ALL (hf : IsClosedImmersion f.hom) (hg : IsClosedImmersion g.hom)
        [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
        (nc : HasNormalCrossings J) (_ : (((shapeEmbedding g hg).patch j).U : Set Y.X).Nonempty)
        (A : Y.X.Modules) (_ : IsLine A) (_ : Big Y.π A)
        (H : Presentation (FixedRank.logCanonicalBundle Y.π J)) (G : Presentation A)
        (_ : 0 < d) (_ : H.Realizes (𝟙 Y.X) ((shapeEmbedding g hg).patch j) a h)
        (_ : G.Realizes (𝟙 Y.X) ((shapeEmbedding g hg).patch j) a v)
        (_ : ∀ (F : Type) [Field F] [NumberField F] (x : Y.X.pt F),
          G.height x = (d : ℝ) * H.height x -
            projectiveHeight (fun l => x.eval ((p.hom ≫ (shapeEmbedding f hf).j).rawMap (PSpace.X l)))),
      FIND z : ProjectionQuery K s.n, queryValid a p (shapeEmbedding f hf) J i z) := by
  eff_intro' K a rel ha hr X Y s t f p g i j J d h v hf hg nc hp A line big H G hd hh hv ht
  eff_obtain q₀ hb := effective_projective_equations K a rel ha hr X s f hf
  all_goals try (eff; done)
  eff_obtain q hq := effective_projective_equations K a rel ha hr Y t g hg
  all_goals try (eff; done)
  eff_obtain E he := effective_standard_graph K a rel ha hr X Y s t f p g i j hf hg
  all_goals try (eff; done)
  eff_obtain ps hc := effective_shape_cuts K a rel ha hr Y t g J hg
  all_goals try (eff; done)
  eff_obtain B hfib := effective_quotientFiberCodes K X Y s t f p g i hg
  all_goals try (eff; done)
  eff_have : getE (q₀.chart i)
  · eff_apply (eff_iff_computable.mpr EqProjective.primrec_chart.to_comp) (q₀,i.val)
    eff
  eff_have : getE (chartPacket rel q j h v ps d)
  · eff_apply effective_chartPacket rel q j.val h v ps d <;> eff
  eff_have : getE (ps.map fun u => Poly.val u a t.n)
  · eff [effective_graph_polynomial]
  eff_use (q₀.chart i, E, t.n, chartPacket rel q j h v ps d, d,
        ⟨t.n,ps.map (fun u => Poly.val u a t.n),B⟩)
  · eff
  exact assembled_query f hf p g hg i j J nc hp A line big H G d hd a rel ha hr
    q₀ q h v E ps B hb hq he hc hfib hh hv ht

end
end Q474.Geometry
