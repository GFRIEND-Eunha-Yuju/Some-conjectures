import Q474.Geometry.ShapeDoublePacket
import Q474.Geometry.ErrorCode

open OAI.NumberTheory.Transcendence.Arith

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData
set_option synthInstance.maxSize 5000

set_option maxHeartbeats 3500000 in
theorem effective_target_double_packet :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ ESCH K Y,
      INPUT (a : K) (rel : List Rational.Code)
        (s : Shape) (q : Y ⟶ target s (base (Sp K)))
        (t : Shape) (f : Y ⟶ target t (base (Sp K))) (j : Fin t.n)
        (B D : Y.X.IdealSheafData) (h₁ h₂ : HeightCode) (d l : ℕ),
      ALL [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
        (hf : IsClosedImmersion f.hom)
        (nc₁ : HasNormalCrossings B) (nc₂ : HasNormalCrossings D)
        (hq : OAI.NumberTheory.Vojta.Geometry.Birat q.hom)
        (H₁ : Presentation (FixedRank.logCanonicalBundle Y.π B))
        (H₂ : Presentation (FixedRank.logCanonicalBundle Y.π D))
        (hp : (((shapeEmbedding f hf).patch j).U : Set Y.X).Nonempty) (hd : 0 < d)
        (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel)
        (_ : H₁.Realizes (𝟙 Y.X) ((shapeEmbedding f hf).patch j) a h₁)
        (_ : H₂.Realizes (𝟙 Y.X) ((shapeEmbedding f hf).patch j) a h₂)
        (_ : ∃ w, PolynomialTuple ((shapeEmbedding f hf).patch j)
          (fun i => (coordMap q).rawMap (PSpace.X (s.enum.symm i))) w),
      FIND v : EqProjective × List Poly × List Poly × Poly × Poly × ℕ,
        v.1.Encodes a (shapeEmbedding f hf) ∧
        ∃ (first : Homogeneous Y.π B.support) (second : Homogeneous Y.π D.support),
          first.embedding = shapeEmbedding f hf ∧ second.embedding = shapeEmbedding f hf ∧
          first.S = ∅ ∧ second.S = ∅ ∧
          first.HasCode a ((shapeEmbedding f hf).patch j) (chartContact t.n v.2.1) ∧
          second.HasCode a ((shapeEmbedding f hf).patch j) (chartContact t.n v.2.2.1) ∧
          ∃ (A : Y.X.Modules) (G : Presentation A), IsLine A ∧ Big Y.π A ∧
          (∀ (F : Type) [Field F] [NumberField F] (y : Y.X.pt F),
            G.height y = projectiveHeight (fun i => y.eval ((coordMap q).rawMap (PSpace.X i)))) ∧
          doublePacketBound Y.π B D H₁ H₂ G first second
            ((shapeEmbedding f hf).patch j) a l d v.2.2.2) := by
  eff_intro' K Y a rel s q t f j B D h₁ h₂ d l hf nc₁ nc₂ hq H₁ H₂ hp hd ha hr hh₁ hh₂ hw
  eff_obtain g hg := effective_error_code K Y a rel s q t f j hf ha hr hw
  all_goals try eff
  obtain ⟨A,G,line,big,heq,he⟩ := errorCode_sound a q ((shapeEmbedding f hf).patch j) g
    (error_big_target q hq) hg
  eff_obtain v hv := effective_shape_double_packet K Y a rel t f j B D h₁ h₂ g d l
    hf nc₁ nc₂ A line big H₁ H₂ G hp hd ha hr hh₁ hh₂ heq
  all_goals try eff
  eff_use v
  · eff
  obtain ⟨hc,first,second,he₁,he₂,hs₁,hs₂,hc₁,hc₂,hdp⟩ := hv
  exact ⟨hc,first,second,he₁,he₂,hs₁,hs₂,hc₁,hc₂,A,G,line,big,he,hdp⟩

end
end Q474.Geometry
