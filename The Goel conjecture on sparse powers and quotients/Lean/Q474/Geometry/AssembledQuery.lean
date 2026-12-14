import Q474.Geometry.ProjectionQuery
import Q474.Geometry.StandardGraphCode
import Q474.Geometry.QuotientFiberCodes
import Q474.ChartPacket
import Q474.Geometry.ProjectionCode
import Q474.Geometry.SolverWitnessOpen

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

variable {K : Type} [Field K] [NumberField K] {X Y : SchFT K} {s t : Shape}

set_option maxHeartbeats 3200000 in
theorem assembled_query (f : X ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom)
    (p : Y ⟶ X) (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
    (i : Fin s.n) (j : Fin t.n) [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    (J : Y.X.IdealSheafData) (nc : HasNormalCrossings J)
    (hp : (((shapeEmbedding g hg).patch j).U : Set Y.X).Nonempty)
    (A : Y.X.Modules) (line : IsLine A) (big : Big Y.π A)
    (H : Presentation (FixedRank.logCanonicalBundle Y.π J)) (G : Presentation A)
    (d : ℕ) (hd : 0 < d) (a : K) (rel : List Rational.Code)
    (ha : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (hr : Rational.Relation a rel)
    (q₀ q : EqProjective) (h v : HeightCode) (E ps : List Poly)
    (B : Fin t.n → List (MvPolynomial (Fin s.n ⊕ Fin t.n) K))
    (hb : q₀.Encodes a (shapeEmbedding f hf)) (hq : q.Encodes a (shapeEmbedding g hg))
    (he : GraphEqs ((shapeEmbedding f hf).patch i) ((shapeEmbedding g hg).patch j) p.hom a E)
    (hc : (shapeEmbedding g hg).Cuts J.support (ps.map fun u => Poly.val u a t.n))
    (hfib : quotientFiberCodes f p g i B)
    (hh : H.Realizes (𝟙 Y.X) ((shapeEmbedding g hg).patch j) a h)
    (hv : G.Realizes (𝟙 Y.X) ((shapeEmbedding g hg).patch j) a v)
    (ht : ∀ (F : Type) [Field F] [NumberField F] (x : Y.X.pt F),
      G.height x = (d : ℝ) * H.height x -
        projectiveHeight (fun l => x.eval ((p.hom ≫ (shapeEmbedding f hf).j).rawMap (PSpace.X l)))) :
    queryValid a p (shapeEmbedding f hf) J i
      (q₀.chart i, E, t.n, chartPacket rel q j h v ps d, d,
        ⟨t.n,ps.map (fun u => Poly.val u a t.n),B⟩) := by
  refine ⟨(shapeEmbedding g hg).patch j,hp,Homogeneous.mk ∅ _ _ (contact_cuts_out hc),
    nc,A,line,big,H,G,B,hd,hb.chart i,he,rfl,rfl,?_,ht,?_⟩
  · exact fun l => quotient_fiber_of_codes f hf p g hg i l (hfib l)
  · exact chartPacket_encoded Y.π J nc A line big H G _ (shapeEmbedding g hg) j hp
      d hd a rel q h v ps ha hr hq hh hv (chartContact_valid _ a _ ps hc j)

end
end Q474.Geometry
