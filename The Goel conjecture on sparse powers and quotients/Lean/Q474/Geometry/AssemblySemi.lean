import Q474.Geometry.AssemblyEquations

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
set_option synthInstance.maxSize 3000
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data
  realizesIdeal_semi effective_graph_polynomial effective_joinIndex semi_quotientFiberCodes
  effective_chartPacket

set_option maxHeartbeats 1600000 in
theorem semi_query_eq : Can (EFIELD K, INPUT n : ℕ, semiEqE (ProjectionQuery K n)) := by
  eff_intro' K n
  unfold ProjectionQuery ProjectionFibers
  eff

set_option maxHeartbeats 2600000 in
theorem semi_assemblyEquations :
    Can (EFIELD K, INPUT (a : K) (rel : List Rational.Code),
      ESCH K X Y, INPUT (s t : Shape) (f : X ⟶ target s (base (Sp K))) (p : Y ⟶ X)
        (g : Y ⟶ target t (base (Sp K))) (i : Fin s.n) (j : Fin t.n)
        (J : Y.X.IdealSheafData) (d : ℕ) (h v : HeightCode) (z : ProjectionQuery K s.n),
      ALL (_ : IsClosedImmersion f.hom) (_ : IsClosedImmersion g.hom),
      semi (assemblyEquations a rel f p g i j J d h v z)) := by
  eff_intro' K a rel X Y s t f p g i j J d h v z hf hg
  haveI : IsClosedImmersion (Y.closedImm J ≫ g).hom := by
    change IsClosedImmersion (J.subschemeι ≫ g.hom)
    infer_instance
  eff_have : INPUT u : List Poly, getE (EqProjective.chart (s.n,u) i)
  · eff_intro u
    eff_apply (eff_iff_computable.mpr EqProjective.primrec_chart.to_comp) ((s.n,u),i.val)
    eff
  eff_have : semiEqE (ProjectionQuery K s.n)
  · eff_apply semi_query_eq K s.n <;> eff
  eff_have : enumerate (MvPolynomial (Fin s.n ⊕ Fin t.n) K)
  · eff_change enumerate (AddMonoidAlgebra K ((Fin s.n ⊕ Fin t.n) →₀ ℕ))
    eff
  eff_have : getE (Y.closedImm J ≫ g).hom.ker
  · eff
  unfold assemblyEquations
  eff

end
end Q474.Geometry


