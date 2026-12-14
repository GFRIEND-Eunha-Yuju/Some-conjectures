import Q474.Geometry.IntegralAtlas
import Q474.Geometry.PrimeDisplay
import Q474.Geometry.PrimeSearch
import Q474.Geometry.EmbeddingOpen

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData

variable {K : Type} [Field K]

abbrev ProjectionCode (X Y : SchFT K) :=
  Σ t : Shape, (X ⟶ target t (base (Sp K))) × Y.X.IdealSheafData × Fin t.n

abbrev ProjectionTest (K : Type) [Field K] :=
  ∀ (X Y : SchFT K) (p : Y ⟶ X) (t : Shape) (f : X ⟶ target t (base (Sp K))),
    IsClosedImmersion f.hom → Y.X.IdealSheafData → Fin t.n → Prop

def projectionPass (R : ProjectionTest K) (X Y : SchFT K) (p : Y ⟶ X)
    (z : ProjectionCode X Y) : Prop :=
  AlgebraicGeometry.IsIntegral X.X ∧ AlgebraicGeometry.IsIntegral Y.X ∧
  Smooth Y.π ∧ IsProjective Y.π ∧
  ∃ hf : IsClosedImmersion z.2.1.hom,
    (z.2.2.1.support : Set Y.X) = p.hom ⁻¹'
      (embeddingOpen (shapeEmbedding z.2.1 hf) : Set X.X)ᶜ ∧
    R X Y p z.1 z.2.1 hf z.2.2.1 z.2.2.2

theorem projection_codes :
    Can (EFIELD k, ESCH k U V, enumerate (ProjectionCode U V)) := by
  eff_intro' k U V
  unfold ProjectionCode
  eff

set_option maxHeartbeats 3000000 in
theorem semi_projectionPass :
    Can (ALL (k : Type) [Field k] [NumberField k] [ERep k],
      enumField k ⟶ₑ INPUT (a : k) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set k) = ⊤)
        (_ : _root_.IsIntegral ℤ a) (_ : Rational.Relation a rel) (R : ProjectionTest k),
      ESCH k U V, INPUT p : V ⟶ U,
      (INPUT (t : Shape) (f : U ⟶ target t (base (Sp k)))
        (J : V.X.IdealSheafData) (i : Fin t.n),
        ALL (_ : AlgebraicGeometry.IsIntegral U.X) (_ : AlgebraicGeometry.IsIntegral V.X)
          (_ : Smooth V.π) (_ : IsProjective V.π) (hf : IsClosedImmersion f.hom)
          (_ : (J.support : Set V.X) = p.hom ⁻¹'
            (embeddingOpen (shapeEmbedding f hf) : Set U.X)ᶜ),
          semi (R U V p t f hf J i)) ⟶ₑ
      INPUT z : ProjectionCode U V, semi (projectionPass R U V p z)) := by
  eff_intro' k a rel hgen ha hr R U V p +test z
  unfold projectionPass
  eff_apply can_semi_and
  · eff_apply semi_integral_atlas k a rel hgen ha hr U <;> eff
  eff_intro hu
  eff_apply can_semi_and
  · eff_apply semi_integral_atlas k a rel hgen ha hr V <;> eff
  eff_intro hv
  eff_apply can_semi_and
  · eff_change semi (Smooth V.toBase.hom)
    eff
  eff_intro hs
  eff_apply can_semi_and
  · eff_change semi (IsProjective V.toBase.hom)
    eff
  eff_intro hp
  eff_apply can_semi_exists_proof
  · eff
  eff_intro hf
  eff_apply can_semi_and
  · eff_apply semi_embedding_support k U V z.1 z.2.1 p z.2.2.1 hf <;> eff
  eff_intro he
  eff_apply test z.1 z.2.1 z.2.2.1 z.2.2.2 hu hv hs hp hf he <;> eff

end
end Q474.Geometry
