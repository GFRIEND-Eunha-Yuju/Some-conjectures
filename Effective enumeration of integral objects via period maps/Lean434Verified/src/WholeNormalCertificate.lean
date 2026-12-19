import WholeNormalModification
import WholeCommonWindow
import WholeSection
import WholePositiveModel

/-! # From a sheet of general type on the whole normalization cover to Definition 3.1

`Sheet` records the still needed geometric data over a single field, not a
consequence of the local period hypotheses here. Its map need only be defined
on a saturated patch and need not already take values in a projective model.
The cover, in contrast, has to extend over every point of the normalization. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Positive.Active
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Whole.NormalModification
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] NormalModification.qc
variable {F : IntermediateField ℚ ℂ} {S Z : Scheme.{0}} {D : Atlas S}
  {a : Z ⟶ D.U} {π : Z ⟶ Sp F} {A : AtlasAction D a π} (M : NormalModification A)
local notation "p" => M.O.ι.fromNormalization
local notation "N" => M.O.ι.normalization

/-- The model has a common dense open with one finite étale sheet of a
positive-dimensional window. No section, coordinates, or dimension of the
projective model are included as hypotheses. -/
def Sheet : Prop :=
  ∃ (V : Scheme.{0}) (q : V ⟶ N) (_ : IsFinite q) (_ : Etale q) (_ : Surjective q)
    (C : AtlasAction D (q ≫ p ≫ a) (q ≫ p ≫ π)) (_ : C.Equivariant M.action q)
    (H : V.Opens) (_ : C.Saturated H) (W : Scheme.{0}) (τ : W ⟶ Sp F)
    (_ : LocallyOfFiniteType τ) (_ : QuasiCompact τ) (f : H.toScheme ⟶ W)
    (_ : IsDominant f) (_ : C.Invariant H f) (_ : f ≫ τ = H.ι ≫ q ≫ p ≫ π)
    (B : Scheme.{0}) (_ : 0 < topologicalKrullDim B) (r : W ⟶ B)
    (_ : IsFinite r) (_ : Etale r) (_ : Surjective r)
    (U : W.Opens) (_ : IsDominant U.ι) (Y : Scheme.{0}) (ρ : Y ⟶ Sp F)
    (_ : Smooth ρ) (_ : IsIntegral Y) (_ : GeometricallyIrreducible ρ)
    (_ : IsProjective ρ) (j : U.toScheme ⟶ Y) (_ : IsOpenImmersion j) (_ : IsDominant j),
    j ≫ ρ = U.ι ≫ τ ∧ Big (canonical ρ)

/-- Keep the isomorphism locus fixed and only shrink the domain of the map
on the cover. The proof works even if the original patch is disconnected. -/
theorem certificate_of_sheet (h : M.Sheet) : AtlasCertificate A := by
  obtain ⟨V,q,hq,he,hu,C,hC,H,hH,W,τ,ht,hqc,f,hf,hi,hw,B,hB,r,hr,_,hs,U,hU,
    Y,ρ,hsm,hY,hgi,hpr,j,hj,hd,hb,hbig⟩ := h
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have hdim := positive_model τ r U.ι j hB
  obtain ⟨e,hsec⟩ := exists_hyperplaneSection_of_big hbig
  let E := q ⁻¹ᵁ (p ⁻¹ᵁ M.O)
  have hp : M.action.Equivariant A p := M.equivariant
  have hsat : C.Saturated E := hC.saturated_preimage (hp.saturated_preimage M.stable)
  have hdense : Dense (E : Set V) := (norm_dense M.O).preimage q.isOpenMap
  obtain ⟨L,hL,hne,hle,g,hg,ho,hInv⟩ := C.common_window E hsat hdense H hH f hi τ hw U j ρ hb
  refine ⟨N,p,M.m,M.pos,M.c,M.closed,M.action,M.equivariant,M.O,M.stable,M.dense,M.iso,
    V,q,hq,he,hu,C,hC,L,hL,hne,?_,Y,ρ,hsm,hY,hgi,e,hdim,hsec,g,hg,?_,hInv⟩
  · rintro _ ⟨x,rfl⟩
    exact hle x.property
  · simpa only [Category.assoc] using ho

#print axioms certificate_of_sheet
end
end Positive.Whole.NormalModification
