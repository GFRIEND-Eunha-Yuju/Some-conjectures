import Q474.Geometry.TwoLineCodes
import Q474.Geometry.ErrorCode
open OAI.NumberTheory.Transcendence.Arith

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

set_option maxHeartbeats 2500000 in
theorem effective_atlas_height_codes :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ ESCH K Y,
      INPUT (a : K) (rel : List Rational.Code) (s : Shape) (q : Y ⟶ target s (base (Sp K)))
        (t : Shape) (g : Y ⟶ target t (base (Sp K)))
        (j : Fin t.n) (I J : Y.X.IdealSheafData) (n m k l : ℕ)
        (b : Fin n → MvPolynomial (Fin t.n) K) (c : Fin m → MvPolynomial (Fin t.n) K)
        (d : Fin k → MvPolynomial (Fin t.n) K) (e : Fin l → MvPolynomial (Fin t.n) K),
      ALL [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
        (hg : IsClosedImmersion g.hom) (_ : HasNormalCrossings I) (_ : HasNormalCrossings J)
        (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel)
        (_ : lineTuple I ((shapeEmbedding g hg).patch j) b c)
        (_ : lineTuple J ((shapeEmbedding g hg).patch j) d e)
        (_ : OAI.NumberTheory.Vojta.Geometry.Birat q.hom)
        (_ : ∃ w, PolynomialTuple ((shapeEmbedding g hg).patch j)
          (fun i => (coordMap q).rawMap (PSpace.X (s.enum.symm i))) w),
      FIND v : HeightCode × HeightCode × HeightCode,
        lineRealizes a I ((shapeEmbedding g hg).patch j) b c v.1 ∧
        lineRealizes a J ((shapeEmbedding g hg).patch j) d e v.2.1 ∧
        ∃ (A : Y.X.Modules) (G : Presentation A), IsLine A ∧ Big Y.π A ∧
          G.Realizes (𝟙 Y.X) ((shapeEmbedding g hg).patch j) a v.2.2 ∧
          ∀ (F : Type) [Field F] [NumberField F] (y : Y.X.pt F),
            G.height y = projectiveHeight (fun i => y.eval ((coordMap q).rawMap (PSpace.X i)))) := by
  eff_intro' K Y a rel s q t g j I J n m k l b c d e hg ncI ncJ ha hr hI hJ hq hw
  eff_obtain u hu := effective_two_line_codes K Y a rel t g j I J n m k l b c d e
    hg ncI ncJ ha hr hI hJ
  all_goals try eff
  eff_obtain v hv := effective_error_code K Y a rel s q t g j hg ha hr hw
  all_goals try eff
  eff_use (u.1,u.2,v)
  · eff
  exact ⟨hu.1,hu.2,errorCode_sound a q ((shapeEmbedding g hg).patch j) v (error_big_target q hq) hv⟩

end
end Q474.Geometry
