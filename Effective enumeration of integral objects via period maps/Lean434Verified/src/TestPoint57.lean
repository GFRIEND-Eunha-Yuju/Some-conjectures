import OAI.NumberTheory.Transcendence.Geo.An.Basic
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Normalization

/-! # Complex branches of a locally quasi-finite map

The target need not be separated. The equivalence counts points, not
scheme-theoretic lengths, including for nonreduced fibres. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Set
set_option autoImplicit false
namespace Positive.Point57
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X T Z : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]

private theorem support_closed (x : π.An s₀) : IsClosed {x.val.support} := by
  have := LocallyOfFiniteType.jacobsonSpace π
  have e : x.val.hom ≫ π = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom x.property).trans Sp.map_id
  have : IsImmersion (x.val.hom ≫ π) := by rw [e]; infer_instance
  have := IsImmersion.of_comp x.val.hom π
  exact x.val.hom.closePoints_subset_preimage_closedPoints
    (show IsLocalRing.closedPoint ℂ ∈ closedPoints ↥(Sp ℂ) from isClosed_singleton)

variable (r : T ⟶ X) [LocallyOfFiniteType r] [LocallyQuasiFinite r] (x : π.An s₀)

/-- The support of a complex lift identifies the analytic fibre with the
underlying set of points over the support, without any reducedness test. -/
def supportEquiv : r.An x.val ≃ ↥(r ⁻¹' {x.val.support}) := by
  refine Equiv.ofBijective (fun t ↦ ⟨t.val.support, ?_⟩) ⟨?_, ?_⟩
  · exact congrArg Scheme.pt.support t.property
  · intro t u h
    apply Subtype.ext
    apply Scheme.pt.rational_ext (r ≫ π) _ _ (congrArg Subtype.val h)
    · rw [Scheme.pt.pt_comp,t.property,x.property]
    · rw [Scheme.pt.pt_comp,u.property,x.property]
  · intro z
    have cl : IsClosed (r ⁻¹' {x.val.support}) := (support_closed x).preimage r.continuous
    have : DiscreteTopology ↥(r ⁻¹' {x.val.support}) :=
      isDiscrete_iff_discreteTopology.mp (r.isDiscrete_preimage_singleton _)
    have cz : IsClosed {z.val} := by
      simpa only [image_singleton] using cl.isClosedMap_subtype_val _ (isClosed_singleton (x := z))
    obtain ⟨a, ha⟩ := (r ≫ π).exists_geom_of_closed s₀ cz
    have over : r.pt a.val = x.val := by
      apply Scheme.pt.rational_ext π _ x.property
      · rw [Scheme.pt.support_pt,ha]; exact z.property
      · rw [← Scheme.pt.pt_comp]; exact a.property
    exact ⟨⟨a.val,over⟩,Subtype.ext ha⟩

@[simp] theorem supportEquiv_apply (t : r.An x.val) :
    (supportEquiv r x t).val = t.val.support := rfl

/-- Specialization for the Stein factor of a proper map. -/
abbrev normalizationEquiv (g : Z ⟶ X) [IsProper g] [IsFinite g.fromNormalization]
    (x : π.An s₀) : g.fromNormalization.An x.val ≃ ↥(g.fromNormalization ⁻¹' {x.val.support}) :=
  supportEquiv g.fromNormalization x

#print axioms supportEquiv
#print axioms supportEquiv_apply
#print axioms normalizationEquiv
end Positive.Point57
