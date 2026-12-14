import Q474.Geometry.DoublePacket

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
theorem effective_shape_double_packet :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ ESCH K Y,
      INPUT (a : K) (rel : List Rational.Code)
        (t : Shape) (f : Y ⟶ target t (base (Sp K))) (j : Fin t.n)
        (B D : Y.X.IdealSheafData) (h₁ h₂ g : HeightCode) (d l : ℕ),
      ALL [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
        (hf : IsClosedImmersion f.hom)
        (nc₁ : HasNormalCrossings B) (nc₂ : HasNormalCrossings D)
        (A : Y.X.Modules) (line : IsLine A) (big : Big Y.π A)
        (H₁ : Presentation (FixedRank.logCanonicalBundle Y.π B))
        (H₂ : Presentation (FixedRank.logCanonicalBundle Y.π D)) (G : Presentation A)
        (hp : (((shapeEmbedding f hf).patch j).U : Set Y.X).Nonempty) (hd : 0 < d)
        (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel)
        (_ : H₁.Realizes (𝟙 Y.X) ((shapeEmbedding f hf).patch j) a h₁)
        (_ : H₂.Realizes (𝟙 Y.X) ((shapeEmbedding f hf).patch j) a h₂)
        (_ : G.Realizes (𝟙 Y.X) ((shapeEmbedding f hf).patch j) a g),
      FIND v : EqProjective × List Poly × List Poly × Poly × Poly × ℕ,
        v.1.Encodes a (shapeEmbedding f hf) ∧
        ∃ (first : Homogeneous Y.π B.support) (second : Homogeneous Y.π D.support),
          first.embedding = shapeEmbedding f hf ∧ second.embedding = shapeEmbedding f hf ∧
          first.S = ∅ ∧ second.S = ∅ ∧
          first.HasCode a ((shapeEmbedding f hf).patch j) (chartContact t.n v.2.1) ∧
          second.HasCode a ((shapeEmbedding f hf).patch j) (chartContact t.n v.2.2.1) ∧
          doublePacketBound Y.π B D H₁ H₂ G first second
            ((shapeEmbedding f hf).patch j) a l d v.2.2.2) := by
  eff_intro' K Y a rel t f j B D h₁ h₂ g d l hf nc₁ nc₂ A line big H₁ H₂ G hp hd ha hr
    hh₁ hh₂ hg
  eff_obtain q hq := effective_projective_equations K a rel ha hr Y t f hf
  all_goals try eff
  eff_obtain ps hps := effective_shape_cuts K a rel ha hr Y t f B hf
  all_goals try eff
  eff_obtain qs hqs := effective_shape_cuts K a rel ha hr Y t f D hf
  all_goals try eff
  let first : Homogeneous Y.π B.support := ⟨∅,shapeEmbedding f hf,_,contact_cuts_out hps⟩
  let second : Homogeneous Y.π D.support := ⟨∅,shapeEmbedding f hf,_,contact_cuts_out hqs⟩
  have hc₁ := chartContact_valid (shapeEmbedding f hf) a B.support ps hps j
  have hc₂ := chartContact_valid (shapeEmbedding f hf) a D.support qs hqs j
  eff_obtain v hv := effective_double_packet rel q j.val h₁ h₂ g ps qs d l
    K Y.X Y.π B D nc₁ nc₂ A line big H₁ H₂ G first second (shapeEmbedding f hf) j rfl hp hd
    a ha hr hq hh₁ hh₂ hg hc₁ hc₂
  all_goals try eff
  eff_use (q,ps,qs,v)
  · eff
  exact ⟨hq,first,second,rfl,rfl,rfl,rfl,hc₁,hc₂,hv⟩

end
end Q474.Geometry
