import Q474.Geometry.LineTuple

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

set_option maxHeartbeats 2400000 in
theorem effective_line_code :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ ESCH K Y,
      INPUT (a : K) (rel : List Rational.Code) (t : Shape) (g : Y ⟶ target t (base (Sp K)))
        (j : Fin t.n) (J : Y.X.IdealSheafData) (n m : ℕ)
        (b : Fin n → MvPolynomial (Fin t.n) K) (c : Fin m → MvPolynomial (Fin t.n) K),
      ALL [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
        (hg : IsClosedImmersion g.hom) (_ : HasNormalCrossings J)
        (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel)
        (_ : lineTuple J ((shapeEmbedding g hg).patch j) b c),
      FIND v : HeightCode, lineRealizes a J ((shapeEmbedding g hg).patch j) b c v) := by
  eff_intro' K Y a rel t g j J n m b c hg nc ha hr h
  eff_obtain ps hp := effective_write_polys K a rel ha hr t.n (List.ofFn b)
  all_goals try eff
  eff_obtain qs hq := effective_write_polys K a rel ha hr t.n (List.ofFn c)
  all_goals try eff
  eff_use (Recipe.literal [] ps,Recipe.literal [] qs)
  · unfold Recipe.literal
    eff
  exact line_realizes a J ((shapeEmbedding g hg).patch j) b c nc h ps qs hp.values hq.values

set_option maxHeartbeats 2200000 in
theorem semi_two_line_tuples :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ ESCH K Y,
      INPUT (t : Shape) (g : Y ⟶ target t (base (Sp K))) (j : Fin t.n)
        (I J : Y.X.IdealSheafData) (n m k l : ℕ)
        (b : Fin n → MvPolynomial (Fin t.n) K) (c : Fin m → MvPolynomial (Fin t.n) K)
        (d : Fin k → MvPolynomial (Fin t.n) K) (e : Fin l → MvPolynomial (Fin t.n) K),
      ALL [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
        (hg : IsClosedImmersion g.hom) (_ : HasNormalCrossings I) (_ : HasNormalCrossings J),
      semi (lineTuple I ((shapeEmbedding g hg).patch j) b c ∧
        lineTuple J ((shapeEmbedding g hg).patch j) d e)) := by
  eff_intro' K Y t g j I J n m k l b c d e hg ncI ncJ
  eff_apply can_semi_and
  · eff_apply semi_lineTuple K Y I t g j n m b c hg ncI <;> eff
  eff_intro _
  eff_apply semi_lineTuple K Y J t g j k l d e hg ncJ <;> eff

set_option maxHeartbeats 2500000 in
theorem effective_two_line_codes :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ ESCH K Y,
      INPUT (a : K) (rel : List Rational.Code) (t : Shape) (g : Y ⟶ target t (base (Sp K)))
        (j : Fin t.n) (I J : Y.X.IdealSheafData) (n m k l : ℕ)
        (b : Fin n → MvPolynomial (Fin t.n) K) (c : Fin m → MvPolynomial (Fin t.n) K)
        (d : Fin k → MvPolynomial (Fin t.n) K) (e : Fin l → MvPolynomial (Fin t.n) K),
      ALL [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
        (hg : IsClosedImmersion g.hom) (_ : HasNormalCrossings I) (_ : HasNormalCrossings J)
        (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel)
        (_ : lineTuple I ((shapeEmbedding g hg).patch j) b c)
        (_ : lineTuple J ((shapeEmbedding g hg).patch j) d e),
      FIND v : HeightCode × HeightCode,
        lineRealizes a I ((shapeEmbedding g hg).patch j) b c v.1 ∧
        lineRealizes a J ((shapeEmbedding g hg).patch j) d e v.2) := by
  eff_intro' K Y a rel t g j I J n m k l b c d e hg ncI ncJ ha hr hI hJ
  eff_obtain u hu := effective_line_code K Y a rel t g j I n m b c hg ncI ha hr hI
  all_goals try eff
  eff_obtain v hv := effective_line_code K Y a rel t g j J k l d e hg ncJ ha hr hJ
  all_goals try eff
  eff_use (u,v)
  · eff
  exact ⟨hu,hv⟩

end
end Q474.Geometry
