import Q474.Geometry.AtlasEncoding
import Q474.Decision.PrimitivePolys

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open Q474.Decision Q474.Decision.FieldCode
noncomputable section
attribute [local instance] effective_geometry

theorem effective_atlasPatch :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel),
      ESCH K X, INPUT c : AGChart X, FIND q : EqPatch, q.Encodes a (atlasPatch c)) := by
  eff_intro' K a rel hgen hr X c
  eff_obtain ps hps := effective_write_polys K a rel hgen hr c.P.n c.P.eqns.rels
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use (c.P.n,ps)
  · eff
  · exact atlasPatch_encoding c a ps hps.values

end
end Q474.Geometry
