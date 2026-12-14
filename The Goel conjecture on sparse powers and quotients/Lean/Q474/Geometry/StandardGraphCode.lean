import Q474.Geometry.StandardGraph
import Q474.Geometry.MixedGraph
import Q474.Geometry.EffectiveFiberChart
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP AtlasProof Q474.Decision Q474.Decision.FieldCode
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data

set_option maxHeartbeats 3000000 in
theorem effective_standard_graph :
    Can (ALL (k : Type) [Field k] [NumberField k] [ERep k], enumField k ⟶ₑ
      INPUT (a : k) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set k) = ⊤) (_ : Rational.Relation a rel),
      ESCH k U V, INPUT (s t : Shape) (f : U ⟶ target s (base (Sp k))) (p : V ⟶ U)
      (g : V ⟶ target t (base (Sp k))) (i : Fin s.n) (j : Fin t.n),
      ALL (hf : IsClosedImmersion f.hom) (hg : IsClosedImmersion g.hom),
      FIND qs : List Poly, GraphEqs ((shapeEmbedding f hf).patch i) ((shapeEmbedding g hg).patch j) p.hom a qs) := by
  eff_intro' k a rel hgen hr U V s t f p g i j hf hg
  eff_obtain ps hp := fiber_equations k (target s (base (Sp k))) V (standardAP k s i)
    (standardAP k t j) (standardMap k s i) (p ≫ f) t (standardMap k t j) g hg
  all_goals try (eff; done)
  eff_have : getE (joinIndex s.n t.n)
  · eff_apply effective_joinIndex s.n t.n <;> eff
  eff_obtain qs hq := effective_write_polys k a rel hgen hr (s.n + t.n)
      (ps.map (MvPolynomial.rename (joinIndex s.n t.n)))
  all_goals try (eff; done)
  eff_use qs
  · eff
  exact standard_graph f hf p g hg i j a hp hq

end
end Q474.Geometry
