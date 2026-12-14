import Q474.Geometry.HeightQuery

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
set_option synthInstance.maxSize 3000

def HeightSound (L : HeightCert) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (rel : List Rational.Code),
    IntermediateField.adjoin ℚ ({a} : Set K) = ⊤ → _root_.IsIntegral ℤ a →
    Rational.Relation a rel →
    ∀ (X Y : SchFT K) (p : Y ⟶ X) (s : Shape) (f : X ⟶ target s (base (Sp K)))
      (hf : IsClosedImmersion f.hom) (J : Y.X.IdealSheafData)
      [AlgebraicGeometry.IsIntegral X.X] [AlgebraicGeometry.IsIntegral Y.X]
      [Smooth Y.π] [IsProjective Y.π],
      (J.support : Set Y.X) = p.hom ⁻¹' (embeddingOpen (shapeEmbedding f hf) : Set X.X)ᶜ →
      ∀ (t : Shape) (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
        (j : Fin t.n) (d : ℕ) (h v : HeightCode),
      (((shapeEmbedding g hg).patch j).U : Set Y.X).Nonempty →
      L K a rel X Y p s f hf J t g hg j d h v →
      HasNormalCrossings J ∧ 0 < d ∧
      ∃ (A : Y.X.Modules) (_ : IsLine A) (_ : Big Y.π A)
        (H : Presentation (FixedRank.logCanonicalBundle Y.π J)) (G : Presentation A),
        H.Realizes (𝟙 Y.X) ((shapeEmbedding g hg).patch j) a h ∧
        G.Realizes (𝟙 Y.X) ((shapeEmbedding g hg).patch j) a v ∧
        ∀ (F : Type) [Field F] [NumberField F] (x : Y.X.pt F),
          G.height x = (d : ℝ) * H.height x -
            projectiveHeight (fun l => x.eval ((p.hom ≫ (shapeEmbedding f hf).j).rawMap (PSpace.X l)))

def HeightComplete (L : HeightCert) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (rel : List Rational.Code),
    IntermediateField.adjoin ℚ ({a} : Set K) = ⊤ → _root_.IsIntegral ℤ a →
    Rational.Relation a rel →
    ∀ (X Y : SchFT K) (p : Y ⟶ X) (s : Shape) (f : X ⟶ target s (base (Sp K)))
      (hf : IsClosedImmersion f.hom) (J : Y.X.IdealSheafData)
      [AlgebraicGeometry.IsIntegral X.X] [AlgebraicGeometry.IsIntegral Y.X]
      [Smooth Y.π] [IsProjective Y.π],
      (J.support : Set Y.X) = p.hom ⁻¹' (embeddingOpen (shapeEmbedding f hf) : Set X.X)ᶜ →
      HasNormalCrossings J →
      OAI.NumberTheory.Vojta.Geometry.Big (OAI.NumberTheory.Vojta.Geometry.logCanonical Y.π J.support) →
      ∃ (t : Shape) (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
        (j : Fin t.n) (d : ℕ) (h v : HeightCode),
        (((shapeEmbedding g hg).patch j).U : Set Y.X).Nonempty ∧
        L K a rel X Y p s f hf J t g hg j d h v

set_option maxHeartbeats 1500000 in
theorem heightQuery_sound (L : HeightCert) (sound : HeightSound L) : QuerySound (heightQuery L) := by
  intro K _ _ a rel hgen ha hr X Y p s f hf J i hx hy hs hp he z hz
  obtain ⟨t,g,j,d,h,v,hg,hn,hl,heq⟩ := hz
  obtain ⟨nc,hd,A,line,big,H,G,hh,hv,ht⟩ :=
    sound K a rel hgen ha hr X Y p s f hf J he t g hg j d h v hn hl
  exact assemblyEquations_valid f hf p g hg i j J nc hn A line big H G d hd a rel
    hgen hr h v z heq hh hv ht

set_option maxHeartbeats 1500000 in
theorem heightQuery_complete (L : HeightCert) (complete : HeightComplete L) :
    QueryComplete (heightQuery L) := by
  intro K _ _ a rel hgen ha hr X Y p s f hf J i hx hy hs hp he nc big
  obtain ⟨t,g,hg,j,d,h,v,hn,hl⟩ := complete K a rel hgen ha hr X Y p s f hf J he nc big
  obtain ⟨z,hz⟩ := assemblyEquations_exists a rel hgen hr f p g i j J d h v hg
  exact ⟨z,t,g,j,d,h,v,hg,hn,hl,hz⟩

theorem effective_prime_open_of_heights (L : HeightCert) (sound : HeightSound L)
    (complete : HeightComplete L) (test : HeightSemi L) : EffectivePrimeOpen :=
  effective_prime_open_of_queries (heightQuery L) (heightQuery_sound L sound)
    (heightQuery_complete L complete) (heightQuery_semi L test)

theorem effective_torus_nonzero_of_heights (L : HeightCert) (sound : HeightSound L)
    (complete : HeightComplete L) (test : HeightSemi L) : EffectiveTorusNonzero :=
  effective_torus_nonzero (effective_prime_open_of_heights L sound complete test)

end
end Q474.Geometry
