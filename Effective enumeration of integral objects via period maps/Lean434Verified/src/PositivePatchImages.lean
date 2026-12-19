import PositivePatchTopology
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
open AlgebraicGeometry OAI.NumberTheory.EffectiveVojta
open CategoryTheory hiding IsPreconnected
namespace Positive
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false
variable {M : IntermediateField ℚ ℂ} [NumberField M] {X : Scheme.{0}} {π : X ⟶ Sp M}
  {α : M} {e : ProjectiveEmbedding π} {q : EqProjective}

def complexImage (P : Patch π) : Set (Fin P.n → ℂ) :=
  {z | ∃ y : X.pt ℂ, π.pt y = Sp.pt (algebraMap M ℂ) ∧ y.support ∈ P.U ∧ P.ev y = z}

theorem image_nonempty [LocallyOfFiniteType π] (P : Patch π) :
    (complexImage P).Nonempty ↔ (P.U : Set X).Nonempty := by
  constructor
  · rintro ⟨_,y,_,h,_⟩
    exact ⟨_,h⟩
  intro h
  obtain ⟨y,hy⟩ := π.exists_geom_of_locallyClosed (Sp.pt (algebraMap M ℂ)) h P.U.isOpen.isLocallyClosed
  exact ⟨_,y.val,y.property,hy,rfl⟩

theorem chart_image (ps : List Poly) (hq : EqProjective.Encodes (e.n,ps) α e) (i : Fin e.n) :
    PatchLocus (α : ℂ) (EqProjective.chart (e.n,ps) i.val) = complexImage (e.patch i) := by
  ext z
  change (EqProjective.chart (e.n,ps) i.val).Holds (algebraMap M ℂ α) (List.ofFn z) ↔ _
  rw [(hq.chart i).2]
  constructor
  · rintro ⟨x,hx,hu,hz⟩
    exact ⟨x,hx,hu,List.ofFn_injective hz⟩
  rintro ⟨x,hx,hu,hz⟩
  exact ⟨x,hx,hu,congrArg List.ofFn hz⟩

theorem image_intersection [LocallyOfFiniteType π] (i j : Fin e.n) :
    (∃ z ∈ complexImage (e.patch i), z j ≠ 0) ↔
      ((e.patch i).U ∩ (e.patch j).U : Set X).Nonempty := by
  constructor
  · rintro ⟨_,⟨x,hx,hi,rfl⟩,hne⟩
    exact ⟨_,hi,((ProjectiveEmbedding.rep_patch hi).mem_patch_iff j).mpr
      (isUnit_iff_ne_zero.mpr hne)⟩
  intro h
  obtain ⟨x,hx⟩ := π.exists_geom_of_locallyClosed (Sp.pt (algebraMap M ℂ)) h
    ((e.patch i).U.isOpen.inter (e.patch j).U.isOpen).isLocallyClosed
  exact ⟨_,⟨x.val,x.property,hx.1,rfl⟩,
    ((ProjectiveEmbedding.rep_patch hx.1).mem_patch_iff j).mp hx.2 |>.ne_zero⟩

#print axioms chart_image
#print axioms image_intersection
end
end Positive

