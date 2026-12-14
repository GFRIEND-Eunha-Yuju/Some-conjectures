import Q474.Geometry.AssemblyEquations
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
theorem assemblyEquations_valid (f : X ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom)
    (p : Y ⟶ X) (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
    (i : Fin s.n) (j : Fin t.n) [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    (J : Y.X.IdealSheafData) (nc : HasNormalCrossings J)
    (hp : (((shapeEmbedding g hg).patch j).U : Set Y.X).Nonempty)
    (A : Y.X.Modules) (line : IsLine A) (big : Big Y.π A)
    (H : Presentation (FixedRank.logCanonicalBundle Y.π J)) (G : Presentation A)
    (d : ℕ) (hd : 0 < d) (a : K) (rel : List Rational.Code)
    (ha : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (hr : Rational.Relation a rel)
    (h v : HeightCode) (z : ProjectionQuery K s.n)
    (hz : assemblyEquations a rel f p g i j J d h v z)
    (hh : H.Realizes (𝟙 Y.X) ((shapeEmbedding g hg).patch j) a h)
    (hv : G.Realizes (𝟙 Y.X) ((shapeEmbedding g hg).patch j) a v)
    (ht : ∀ (F : Type) [Field F] [NumberField F] (x : Y.X.pt F),
      G.height x = (d : ℝ) * H.height x -
        projectiveHeight (fun l => x.eval ((p.hom ≫ (shapeEmbedding f hf).j).rawMap (PSpace.X l)))) :
    queryValid a p (shapeEmbedding f hf) J i z := by
  obtain ⟨u,w,ps,E,B,hu,hw,hps,hB,hE,rfl⟩ := hz
  refine assembled_query f hf p g hg i j J nc hp A line big H G d hd a rel ha hr
    (s.n,u) (t.n,w) h v E ps B ?_ ?_ ?_ ?_ hB hh hv ht
  · exact ⟨rfl,shape_defines f hf hu⟩
  · exact ⟨rfl,shape_defines g hg hw⟩
  · exact standard_graph_values f hf p g hg i j a (hB j) hE
  · exact shape_cuts g hg J hps

end
end Q474.Geometry
