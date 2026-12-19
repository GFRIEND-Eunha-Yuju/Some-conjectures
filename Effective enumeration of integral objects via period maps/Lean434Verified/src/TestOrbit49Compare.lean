import TestOrbit49Projective
import TestOrbit49Geometry
import WholeNormalSmooth
import WholeActionGroupoid

/-! # Equivariant comparison on the entire smooth locus in Theorem 6.1

No bound on the exceptional fibres is imposed. A component supported entirely
above the singular set is not reached by the comparison. -/
open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Bridge434.Cech
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive.TheoremSix Q478.Res.Glue
namespace Positive.Whole.IsolatedCentre
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} {O : X.Opens} {k : Type} [Field k] {S : Scheme.{0}}
  {B : Atlas S} {a : X ⟶ B.U} {π : X ⟶ Sp k}
  (A : AtlasAction B a π)

/-- The conclusion separates the geometry of the new blowup from the image
of the comparison, which need not be all of an arbitrary target. -/
def Comparison (O : X.Opens) (p : Y ⟶ X) : Prop :=
  ∃ K : X.IdealSheafData, (∀ x ∈ O, x ∉ K.support) ∧ A.StableCentre K ∧
    IsProjective K.π ∧ IsIso (K.π ∣_ O) ∧ AlgebraicGeometry.IsReduced K.blowup ∧
    Dense (K.π ⁻¹' (O : Set X)) ∧ Surjective K.π ∧
    (∃ D : AtlasAction B (K.π ≫ a) (K.π ≫ π), D.Equivariant A K.π) ∧
    ∃ r : K.blowup ⟶ Y, r ≫ p = K.π ∧ (∀ g, g ≫ p = K.π → g = r) ∧
      IsProjective r ∧ range r = closure (p ⁻¹' (O : Set X)) ∧
      (Surjective r ↔ Dense (p ⁻¹' (O : Set X)))

variable [GroupoidLaws B] [LocallyOfFiniteType π]

private theorem same_open {T : Scheme.{0}} {u v : T ⟶ Sp k}
    [LocallyOfFinitePresentation u] [LocallyOfFinitePresentation v] (e : u = v) :
    u.smoothLocus = v.smoothLocus := by subst v; rfl

/-- Étaleness of both projections makes the smooth locus invariant, also
for an action with nontrivial fibres over the object scheme. -/
theorem smooth_open [PerfectField k] : A.Saturated π.smoothLocus := by
  have := A.source_etale
  unfold AtlasAction.Saturated
  rw [etale_smooth_preimage_of_perfectField, etale_smooth_preimage_of_perfectField]
  exact same_open A.over

variable [IsAlgClosed k] [QuasiCompact B.t] [IsSeparated π]
  [AlgebraicGeometry.IsReduced X] [IsAffine X]
  (b : Sp k ⟶ S) (e : a ≫ B.p = π ≫ b)

include b e in
/-- Finiteness is required only for the missing closed points. -/
theorem compare_projective (ho : A.Saturated O) (hd : Dense (O : Set X))
    (hf : (closedPoints X \ (O : Set X)).Finite)
    (p : Y ⟶ X) [IsProjective p] [IsIso (p ∣_ O)] : Comparison A O p := by
  have := LocallyOfFiniteType.jacobsonSpace π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : AlgebraicGeometry.IsNoetherian X := {}
  obtain ⟨he,hc⟩ := closed_complement O.isOpen hf
  obtain ⟨K,hK,hs,hp,hi,⟨r,hr,hu⟩,ha⟩ :=
    dominate_projective_of_closed A b e ho hd he hc p
  obtain ⟨red,den,sur⟩ := source_geometry hd K
  exact ⟨K,hK,hs,hp,hi,red,den,sur,ha,r,hr,hu,comparison_image den r hr⟩

include b e in
/-- The dimension bound of the paper alone supplies both the density and
closed-point condition, with no irreducibility or nonemptiness hypothesis. -/
theorem compare_isolated
    (dim : topologicalKrullDim ↥((π.smoothLocus : Set X)ᶜ) ≤ 0)
    (p : Y ⟶ X) [IsProjective p] [IsIso (p ∣_ π.smoothLocus)] :
    Comparison A π.smoothLocus p := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : AlgebraicGeometry.IsNoetherian X := {}
  exact compare_projective A b e (smooth_open A) π.dense_smoothLocus_of_perfectField
    (Positive.ResolutionFinite.finite_singular_of_dim_le_zero π dim) p

#check compare_isolated
#print axioms compare_projective
#print axioms compare_isolated
end
end Positive.Whole.IsolatedCentre
