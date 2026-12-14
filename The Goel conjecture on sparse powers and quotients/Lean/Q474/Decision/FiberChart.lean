import Q474.Geometry.EffectiveGeometry
import OAI.NumberTheory.EffectiveVojta.PrimitiveNormalization

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta

namespace Q474.Decision.FieldCode
noncomputable section
variable {K : Type} [Field K] {X Y : SchFT K}

/-- Equations on the pullback of an affine base to a projective model.
The two lists of variables are the base coordinates and the normalized
homogeneous coordinates, in this order. -/
def FiberChart (T : AP K) (e : T.obj ⟶ X) (p : Y ⟶ X)
    (b : ProjectiveEmbedding Y.π) (j : Fin b.n)
    (ps : List (MvPolynomial (Fin T.n ⊕ Fin b.n) K)) : Prop :=
  ∀ (F : Type) [Field F] (r : K →+* F) (t : Fin T.n → F) (w : Fin b.n → F), w j = 1 →
    ((∀ a ∈ ps, a.eval₂ r (Sum.elim t w) = 0) ↔
      ∃ (z : T.obj.X.pt F) (y : Y.X.pt F), T.obj.π.pt z = Sp.pt r ∧ T.atPt z = t ∧
        p.hom.pt y = e.hom.pt z ∧ b.Rep y w)

end
end Q474.Decision.FieldCode
