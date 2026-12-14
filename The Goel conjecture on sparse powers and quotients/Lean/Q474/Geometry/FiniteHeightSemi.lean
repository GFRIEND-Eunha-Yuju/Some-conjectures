import Q474.Geometry.FiniteHeightData
import Q474.Geometry.EtaleLabels
import Q474.Geometry.HeightQuery

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta (HasNormalCrossings)
open OAI.NumberTheory.Vojta.Geometry
open Q474.Decision Q474.Decision.FieldCode
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData finShape_data
set_option synthInstance.maxSize 4000

theorem semi_arrow_tuple :
    Can (EFIELD K, ESCH K Y, INPUT (t : Shape) (n : ℕ)
      (g : Y ⟶ target t (base (Sp K))) (r : projectiveArrow Y n)
      (j : Fin t.n) (b : Fin n → MvPolynomial (Fin t.n) K),
      ALL hg : IsClosedImmersion g.hom, semi (PolynomialTuple ((shapeEmbedding g hg).patch j)
        (fun i => (arrowMap r).rawMap (PSpace.X i)) b)) := by
  eff_intro' K Y t n g r j b hg
  eff_apply semi_polynomial_tuple K Y t (finShape n) g r j b hg
  all_goals first | eff | (eff_change getE (b : Fin n → MvPolynomial (Fin t.n) K); eff)

def LineSemi : Prop :=
  Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
    ESCH K Y, INPUT (J : Y.X.IdealSheafData) (t : Shape) (g : Y ⟶ target t (base (Sp K)))
      (n m : ℕ) (r : projectiveArrow Y n) (u : projectiveArrow Y m),
    ALL (_ : IsIntegral Y.X) (_ : Smooth Y.π) (_ : IsProjective Y.π)
      (_ : IsClosedImmersion g.hom) (_ : HasNormalCrossings J), semi (lineTest J r u))

def SectionSemi : Prop :=
  Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
    ESCH K Y, INPUT (s t : Shape) (f : Y ⟶ target s (base (Sp K)))
      (g : Y ⟶ target t (base (Sp K))) (n m : ℕ) (r : projectiveArrow Y n)
      (u : projectiveArrow Y m) (d k : ℕ),
    ALL (_ : IsIntegral Y.X) (_ : Smooth Y.π) (_ : IsProjective Y.π)
      (_ : IsClosedImmersion g.hom), semi (sectionTest f g r u d k))

set_option maxHeartbeats 5000000 in
theorem finite_height_semi (lt : LineSemi) (st : SectionSemi) :
    HeightSemi polynomialHeightCert := by
  unfold LineSemi at lt
  unfold SectionSemi at st
  unfold HeightSemi
  eff_intro' K a rel hgen ha hr X Y p s f J hx hy hs hp hf he t g j d h v hg hn
  rw [finiteHeightData_iff]
  unfold finiteHeightData
  eff_apply can_semi_and
  · eff_apply semi_hasNormalCrossings K Y J hy hs hp <;> eff
  eff_intro nc
  eff_apply can_semi_and
  · eff
  eff_intro hd
  eff_have : enumerate (MvPolynomial (Fin t.n) K)
  · eff_change enumerate (AddMonoidAlgebra K (Fin t.n →₀ ℕ))
    eff
  eff_have checks : INPUT (n m : ℕ) (r : projectiveArrow Y n) (u : projectiveArrow Y m)
    (b : Fin n → MvPolynomial (Fin t.n) K) (c : Fin m → MvPolynomial (Fin t.n) K)
    (w : Fin s.n → MvPolynomial (Fin t.n) K),
    semi (lineTest J r u ∧ (∃ k : ℕ, 0 < k ∧ sectionTest (p ≫ f) g r u d k) ∧
      PolynomialTuple ((shapeEmbedding g hg).patch j) (fun i => (arrowMap r).rawMap (PSpace.X i)) b ∧
      PolynomialTuple ((shapeEmbedding g hg).patch j) (fun i => (arrowMap u).rawMap (PSpace.X i)) c ∧
      PolynomialTuple ((shapeEmbedding g hg).patch j)
        (fun i => (coordMap (p ≫ f)).rawMap (PSpace.X (s.enum.symm i))) w ∧
      orderedCodes a d b c w h v)
  · eff_intro n m r u b c w
    eff_apply can_semi_and
    · eff_apply lt K Y J t g n m r u hy hs hp hg nc <;> eff
    eff_intro _
    eff_apply can_semi_and
    · eff_have : INPUT k : ℕ, semi (sectionTest (p ≫ f) g r u d k)
      · eff_intro k
        eff_apply st K Y s t (p ≫ f) g n m r u d k hy hs hp hg <;> eff
      eff
    eff_intro _
    eff_apply can_semi_and
    · eff_apply semi_arrow_tuple K Y t n g r j b hg <;> eff
    eff_intro _
    eff_apply can_semi_and
    · eff_apply semi_arrow_tuple K Y t m g u j c hg <;> eff
    eff_intro _
    eff_apply can_semi_and
    · eff_apply semi_polynomial_tuple K Y t s g (p ≫ f) j w hg <;> eff
    eff_intro _
    eff_apply semi_orderedCodes K a d n m t.n s.n b c w h v <;> eff
  eff

end
end Q474.Geometry
