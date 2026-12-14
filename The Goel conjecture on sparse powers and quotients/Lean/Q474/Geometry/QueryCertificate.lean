import Q474.Geometry.ProjectionQuery

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData
set_option synthInstance.maxSize 3000

abbrev QueryCertificate :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (rel : List Rational.Code)
    (X Y : SchFT K) (p : Y ⟶ X) (t : Shape) (f : X ⟶ target t (base (Sp K))),
    IsClosedImmersion f.hom → Y.X.IdealSheafData → Fin t.n → ProjectionQuery K t.n → Prop

variable (C : QueryCertificate)

def QuerySound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (rel : List Rational.Code),
    IntermediateField.adjoin ℚ ({a} : Set K) = ⊤ → _root_.IsIntegral ℤ a →
    Rational.Relation a rel →
    ∀ (X Y : SchFT K) (p : Y ⟶ X) (t : Shape) (f : X ⟶ target t (base (Sp K)))
      (hf : IsClosedImmersion f.hom) (J : Y.X.IdealSheafData) (i : Fin t.n)
      [AlgebraicGeometry.IsIntegral X.X] [AlgebraicGeometry.IsIntegral Y.X]
      [Smooth Y.π] [IsProjective Y.π],
      (J.support : Set Y.X) = p.hom ⁻¹' (embeddingOpen (shapeEmbedding f hf) : Set X.X)ᶜ →
      ∀ z, C K a rel X Y p t f hf J i z → queryValid a p (shapeEmbedding f hf) J i z

def QueryComplete : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (rel : List Rational.Code),
    IntermediateField.adjoin ℚ ({a} : Set K) = ⊤ → _root_.IsIntegral ℤ a →
    Rational.Relation a rel →
    ∀ (X Y : SchFT K) (p : Y ⟶ X) (t : Shape) (f : X ⟶ target t (base (Sp K)))
      (hf : IsClosedImmersion f.hom) (J : Y.X.IdealSheafData) (i : Fin t.n)
      [AlgebraicGeometry.IsIntegral X.X] [AlgebraicGeometry.IsIntegral Y.X]
      [Smooth Y.π] [IsProjective Y.π],
      (J.support : Set Y.X) = p.hom ⁻¹' (embeddingOpen (shapeEmbedding f hf) : Set X.X)ᶜ →
      HasNormalCrossings J →
      OAI.NumberTheory.Vojta.Geometry.Big (OAI.NumberTheory.Vojta.Geometry.logCanonical Y.π J.support) →
      ∃ z, C K a rel X Y p t f hf J i z

def QuerySemi : Prop :=
  Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
    INPUT (a : K) (rel : List Rational.Code),
    ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
      (_ : _root_.IsIntegral ℤ a) (_ : Rational.Relation a rel),
    ESCH K X Y, INPUT (p : Y ⟶ X) (t : Shape) (f : X ⟶ target t (base (Sp K)))
      (J : Y.X.IdealSheafData) (i : Fin t.n),
    ALL (_ : AlgebraicGeometry.IsIntegral X.X) (_ : AlgebraicGeometry.IsIntegral Y.X)
      (_ : Smooth Y.π) (_ : IsProjective Y.π) (hf : IsClosedImmersion f.hom)
      (_ : (J.support : Set Y.X) = p.hom ⁻¹' (embeddingOpen (shapeEmbedding f hf) : Set X.X)ᶜ),
    INPUT z : ProjectionQuery K t.n, semi (C K a rel X Y p t f hf J i z))

set_option maxHeartbeats 3000000 in
theorem projection_queries :
    Can (EFIELD K, INPUT n : ℕ, enumerate (ProjectionQuery K n)) := by
  eff_intro' K n
  eff_have : INPUT m : ℕ, enumerate (MvPolynomial (Fin m) K)
  · eff_intro m
    eff_change enumerate (AddMonoidAlgebra K (Fin m →₀ ℕ))
    eff
  eff_have : INPUT m : ℕ, enumerate (MvPolynomial (Fin n ⊕ Fin m) K)
  · eff_intro m
    eff_change enumerate (AddMonoidAlgebra K ((Fin n ⊕ Fin m) →₀ ℕ))
    eff
  unfold ProjectionQuery ProjectionFibers
  eff

end
end Q474.Geometry
