import Q474.Geometry.AtlasHeightCodes
import Q474.Geometry.StandardNonempty

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData
set_option synthInstance.maxSize 5000

def graphTuple {K : Type} [Field K] [NumberField K] {Y : SchFT K} {s t : Shape}
    (q : Y ⟶ target s (base (Sp K))) (g : Y ⟶ target t (base (Sp K)))
    (j : Fin t.n) (I J : Y.X.IdealSheafData) {n m k l : ℕ}
    (b : Fin n → MvPolynomial (Fin t.n) K) (c : Fin m → MvPolynomial (Fin t.n) K)
    (d : Fin k → MvPolynomial (Fin t.n) K) (e : Fin l → MvPolynomial (Fin t.n) K) : Prop :=
  IsIntegral Y.X ∧ Smooth Y.π ∧ IsProjective Y.π ∧
  HasNormalCrossings I ∧ HasNormalCrossings J ∧
  ∃ hg : IsClosedImmersion g.hom,
    (((shapeEmbedding g hg).patch j).U : Set Y.X).Nonempty ∧
    lineTuple I ((shapeEmbedding g hg).patch j) b c ∧
    lineTuple J ((shapeEmbedding g hg).patch j) d e ∧
    ∃ w : Fin s.n → MvPolynomial (Fin t.n) K, PolynomialTuple ((shapeEmbedding g hg).patch j)
      (fun i => (coordMap q).rawMap (PSpace.X (s.enum.symm i))) w

set_option maxHeartbeats 3600000 in
theorem semi_graphTuple :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : _root_.IsIntegral ℤ a) (_ : Rational.Relation a rel),
      ESCH K Y, INPUT (s : Shape) (q : Y ⟶ target s (base (Sp K)))
        (t : Shape) (g : Y ⟶ target t (base (Sp K))) (j : Fin t.n)
        (I J : Y.X.IdealSheafData) (n m k l : ℕ)
        (b : Fin n → MvPolynomial (Fin t.n) K) (c : Fin m → MvPolynomial (Fin t.n) K)
        (d : Fin k → MvPolynomial (Fin t.n) K) (e : Fin l → MvPolynomial (Fin t.n) K),
      semi (graphTuple q g j I J b c d e)) := by
  eff_intro' K a rel hgen ha hr Y s q t g j I J n m k l b c d e
  unfold graphTuple
  eff_apply can_semi_and
  · eff_apply semi_integral_atlas K a rel hgen ha hr Y <;> eff
  eff_intro hy
  eff_apply can_semi_and
  · eff_change semi (Smooth Y.toBase.hom)
    eff
  eff_intro hs
  eff_apply can_semi_and
  · eff_change semi (IsProjective Y.toBase.hom)
    eff
  eff_intro hp
  eff_apply can_semi_and
  · eff_apply semi_hasNormalCrossings K Y I hy hs hp <;> eff
  eff_intro ncI
  eff_apply can_semi_and
  · eff_apply semi_hasNormalCrossings K Y J hy hs hp <;> eff
  eff_intro ncJ
  eff_apply can_semi_exists_proof
  · eff
  eff_intro hg
  eff_apply can_semi_and
  · eff_apply semi_standard_nonempty K a rel hgen ha hr Y t g j hy hg <;> eff
  eff_intro _
  let _ : IsIntegral Y.X := hy
  let _ : Smooth Y.π := hs
  let _ : IsProjective Y.π := hp
  eff_apply can_semi_and
  · eff_apply semi_lineTuple K Y I t g j n m b c hg ncI <;> eff
  eff_intro _
  eff_apply can_semi_and
  · eff_apply semi_lineTuple K Y J t g j k l d e hg ncJ <;> eff
  eff_intro _
  eff_have : enumerate (MvPolynomial (Fin t.n) K)
  · eff_change enumerate (AddMonoidAlgebra K (Fin t.n →₀ ℕ))
    eff
  eff_apply can_semi_exists
  · eff_change enumerate (Fin s.n → MvPolynomial (Fin t.n) K)
    eff
  eff_intro w
  eff_apply semi_polynomial_tuple K Y t s g q j w hg <;> eff

end
end Q474.Geometry
