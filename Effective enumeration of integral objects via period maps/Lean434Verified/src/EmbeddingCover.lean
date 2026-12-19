import EmbeddingCanonical
import EmbeddingStep
import EmbeddingExtend

/-! # Changing the complex place *after* producing the algebraic certificate

No analytic data are transported under a field automorphism. The only
objects leaving the chosen complex fibre are the algebraic diagram, the
smooth projective target and the bigness of its ordinary canonical line.
In particular, the open part of the finite cover need not equal the cover.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.Vojta.Geometry
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace Positive.PlaceFiber
variable {S : Scheme.{0}} {D : Atlas S} {σ : Sp ℂ ⟶ S}

/-- Change the structure morphism of a map in a diagram, without changing
its underlying scheme morphism. -/
def changeArrow {X Y : SchFT ℂ} (g : X ⟶ Y) (e : Sp ℂ ≅ Sp ℂ) : retag X e ⟶ retag Y e :=
  ⟨g.hom, by change g.hom ≫ Y.π ≫ e.hom = X.π ≫ e.hom; rw [g.over_assoc]⟩

/-- Normalization is the same scheme over the same open. Only the order of
composition with the scalar automorphism changes. -/
theorem cover_untag (e : Sp ℂ ≅ Sp ℂ) (W : SchFT ℂ) (a : W.X ⟶ D.U)
    (V : W.X.Opens) [QuasiCompact V.ι] [IsFinite V.ι.fromNormalization]
    (h : CoverOnNormal (D := D) (retag W e.symm) _ (normMap (retag W e.symm) V) a V) :
    CoverOnNormal (D := D) W _ (normMap W V) a V := by
  obtain ⟨X,B,Y,j,q,g,hs,hi,hg,hj,hq,he,hr,hp,hd,hb,ha⟩ := h
  let q' : retag B e ⟶ normScheme W V := ⟨q.hom, by
    change q.hom ≫ V.ι.fromNormalization ≫ W.π = B.π ≫ e.hom
    have ht := q.over
    change q.hom ≫ V.ι.fromNormalization ≫ W.π ≫ e.inv = B.π at ht
    rw [← ht, Category.assoc, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]⟩
  have hy : Smooth (retag Y e).π := inferInstanceAs (Smooth (Y.π ≫ e.hom))
  have hy' : IsProjective (retag Y e).π := inferInstanceAs (IsProjective (Y.π ≫ e.hom))
  exact ⟨retag X e, retag B e, retag Y e, changeArrow j e, q', changeArrow g e,
    hy,hi,hg,hj,hq,he,hr,hy',hd,big_canonical_postiso Y.π e hb,ha⟩

/-- Descent of the normalized step across a scalar automorphism. This does
not identify period domains or complex analytic spaces. -/
theorem normal_unconjugate (e : Sp ℂ ≅ Sp ℂ) (h : NormalStepAt D (e.hom ≫ σ)) :
    NormalStepAt D σ := by
  intro W a hw hred hd hx hc V hq hf hu hi hs hy hn _
  exact cover_untag e W a V (normal_retag e h W a hw hred hd hx hc V hu hi hs hy hn)

/-- The number field's inclusion in the code is independent of the place
at which we prove the geometric criterion. -/
theorem normal_of_embedding (K : IntermediateField ℚ ℂ) [NumberField K]
    (b : Sp K ⟶ S) (ρ : K →+* ℂ) (h : NormalStepAt D (Sp.map ρ ≫ b)) :
    NormalStepAt D (affineMap K ℂ ≫ b) := by
  obtain ⟨e,he⟩ := extend_complex K ρ
  apply normal_unconjugate e
  rw [← Category.assoc,he]
  exact h

#print axioms cover_untag
#print axioms normal_unconjugate
#print axioms normal_of_embedding
end Positive.PlaceFiber
end
