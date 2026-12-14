import Q474.Geometry.ProjectiveCode
import OAI.NumberTheory.EffectiveVojta.HomogeneousContactEncoding

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP Q474.Decision Q474.Decision.FieldCode
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData

variable {K : Type} [Field K] {X : SchFT K} {s : Shape}
    (f : X ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom)
    (I : X.X.IdealSheafData)

theorem shape_cuts {B : List (MvPolynomial (Fin s.n) K)}
    (h : realizesIdeal s (I.subschemeι ≫ f.hom).ker B) :
    (shapeEmbedding f hf).Cuts I.support B := by
  obtain ⟨hh,he⟩ := h
  refine ProjectiveEmbedding.cuts_iff.mpr ⟨hh,?_⟩
  have hclosed : IsClosedImmersion (I.subschemeι ≫ f.hom) := by
    letI := hf
    infer_instance
  have eq : ((ambientIdeal s B hh).support : Set (target s (base (Sp K))).X) =
      f.hom '' (I.support : Set X.X) := by
    rw [he,Scheme.Hom.support_ker,hclosed.isClosedEmbedding.isClosed_range.closure_eq]
    change Set.range (f.hom ∘ I.subschemeι) = _
    rw [Set.range_comp,Scheme.IdealSheafData.range_subschemeι]
  erw [shape_inclusion]
  change _ = f.hom ⁻¹' ((ambientIdeal s B hh).support : Set (target s (base (Sp K))).X)
  rw [eq,Set.preimage_image_eq _ hf.isClosedEmbedding.injective]

set_option maxHeartbeats 1600000 in
theorem effective_shape_cuts :
    Can (ALL (k : Type) [Field k] [NumberField k] [ERep k], enumField k ⟶ₑ
      INPUT (a : k) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set k) = ⊤) (_ : Rational.Relation a rel),
      ESCH k U, INPUT (t : Shape) (g : U ⟶ target t (base (Sp k))) (J : U.X.IdealSheafData),
      ALL (hg : IsClosedImmersion g.hom),
      FIND ps : List Poly, (shapeEmbedding g hg).Cuts J.support
        (ps.map fun q => Poly.val q a t.n)) := by
  eff_intro' k a rel hgen hr U t g J hg
  letI : IsClosedImmersion g.hom := hg
  let f := U.closedImm J ≫ g
  haveI : IsClosedImmersion f.hom := by
    change IsClosedImmersion (J.subschemeι ≫ g.hom)
    infer_instance
  eff_obtain B hB := equations_search k t f.hom.ker
  · eff
  · eff
  · unfold f
    eff
  eff_obtain ps hps := effective_write_polys k a rel hgen hr t.n B
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use ps
  · eff
  erw [hps.values]
  exact shape_cuts g hg J hB

end
end Q474.Geometry
