import TestThick60DoubleLabel
import OAI.NumberTheory.Transcendence.Geo.ModSh.PushTop
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage

/-! # A label on a stratum: the actual quotient and the cohomological alternative

`j` can be any closed immersion with the prescribed ideal, including a
pullback projection. The cokernel calculation does not require regularity;
regularity is used only for the left end of the short exact sequence. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 650000

variable {X Y : Scheme.{0}} {M N : ModSh.{0,0,0} X.𝒪} {I : X.IdealSheafData} {f : M.Hom N}
    (j : Y ⟶ X) [IsClosedImmersion j]

/-- The kernel of restriction, including at points not in the image. -/
theorem closed_unit_ker_stalk (N : ModSh.{0,0,0} X.𝒪) (x : X) :
    (j.map𝒪.unitMod N).transpose.ker x = labelPart N x (j.ker.stalk x) := by
  have c := (ModSh.Map.isPush_iff_isClosedEmbedding (IsClosedImmersion.isClosedEmbedding j)).mp
    (j.map𝒪.isPush_counitMod (j.map𝒪.pullMod N))
  apply Submodule.ext
  intro a
  change (j.map𝒪.unitMod N).transpose x a = 0 ↔ _
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y,rfl⟩ := hx
    rw [← (c.1 y).1.eq_iff, map_zero, ModSh.Map.counitMod_transpose, j.stalk_ker]
    exact bc_zero_iff (σ := j.map𝒪 y) (j.stalkMap_surjective y) (j.map𝒪.unitMod N y)
      (j.map𝒪.isBC_unitMod N y) a
  · have ht : j.ker.stalk x = ⊤ := by
      by_contra h
      have hm : x ∈ (j.ker.support : Set X) := j.ker.mem_support_iff_stalk_ne_top.mpr h
      rw [Scheme.Hom.support_ker, j.isClosedEmbedding.isClosed_range.closure_eq] at hm
      exact hx hm
    rw [ht,labelPart,Submodule.top_smul]
    exact iff_of_true ((c.2 x hx).elim _ _) Submodule.mem_top

private lemma closed_unit_onto (N : ModSh.{0,0,0} X.𝒪) (x : X) :
    Surjective ((j.map𝒪.unitMod N).transpose x) := by
  have c := (ModSh.Map.isPush_iff_isClosedEmbedding (IsClosedImmersion.isClosedEmbedding j)).mp
    (j.map𝒪.isPush_counitMod (j.map𝒪.pullMod N))
  intro b
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y,rfl⟩ := hx
    obtain ⟨a,ha⟩ := (j.map𝒪.isBC_unitMod N y).surjective (j.stalkMap_surjective y)
      (j.map𝒪.counitMod (j.map𝒪.pullMod N) y b)
    exact ⟨a, (c.1 y).1 ((ModSh.Map.counitMod_transpose (j.map𝒪.unitMod N) y a).trans ha)⟩
  · exact ⟨0, (c.2 x hx).elim _ _⟩

namespace LabelMap
variable (h : LabelMap I f) (hj : j.ker = I)
include h hj

theorem ker_eq : (j.map𝒪.unitMod N).transpose.ker = f.range := by
  apply ModSh.Sub.ext
  funext x
  rw [closed_unit_ker_stalk, hj, h.range_eq]

/-- This equivalence identifies the natural projection with the adjunction unit. -/
def quotientEquiv : f.range.quotient.Equiv (j.map𝒪.pushMod (j.map𝒪.pullMod N)) := by
  let u := (j.map𝒪.unitMod N).transpose
  have hk : u.ker = f.range := h.ker_eq j hj
  refine ModSh.Equiv.ofBijective (f.range.liftQ u hk.ge) (fun x ↦ ⟨?_,?_⟩)
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨a,rfl⟩ := f.range.mkQ_surjective x z
    change u x a = 0 → f.range.mkQ x a = 0
    exact fun ha ↦ (Submodule.Quotient.mk_eq_zero _).mpr (hk.le x ha)
  · intro b
    obtain ⟨a,ha⟩ := closed_unit_onto j N x b
    exact ⟨f.range.mkQ x a,ha⟩

theorem quotientEquiv_comp :
    (h.quotientEquiv j hj).toHom.comp f.range.mkQ = (j.map𝒪.unitMod N).transpose := by
  ext x : 2
  exact LinearMap.ext fun _ ↦ rfl

/-- Short exact sequence with the actual pushforward, not an abstract cokernel. -/
theorem shortExact (hc : I.IsCartier) : ShortExact f (j.map𝒪.unitMod N).transpose where
  inj := h.injective hc
  exact x := by
    intro a
    change a ∈ (j.map𝒪.unitMod N).transpose.ker x ↔ a ∈ f.range x
    rw [h.ker_eq j hj]
  surj := closed_unit_onto j N

/-- Exactness in the same degree for the unit on the actual smaller scheme. -/
theorem lift_iff (hc : I.IsCartier) (q : ℤ) (a : N.H q) :
    (j.map𝒪.unitMod N).H q a = 0 ↔ ∃ b : M.H q, f.H q b = a := by
  let c := j.map𝒪.counitMod (j.map𝒪.pullMod N)
  have he : c.precomp (j.map𝒪.unitMod N).transpose = j.map𝒪.unitMod N := by
    apply ModSh.Map.ext
    funext y
    exact LinearMap.ext (ModSh.Map.counitMod_transpose (j.map𝒪.unitMod N) y)
  have hi := ((j.map𝒪.isPush_counitMod (j.map𝒪.pullMod N)).bijective_H_closed
    (IsClosedImmersion.isClosedEmbedding j) q).1
  rw [← he,ModSh.Map.precomp_H,AddMonoidHom.comp_apply, ← map_zero (c.H q), hi.eq_iff]
  exact (h.shortExact j hj hc).les.mid q a

/-- A nonzero class either lifts to a nonzero class before the cut or is
itself detected on the next stratum. This works in every degree. -/
theorem dichotomy (hc : I.IsCartier) (q : ℤ) (a : N.H q) (ha : a ≠ 0) :
    (∃ b : M.H q, b ≠ 0 ∧ f.H q b = a) ∨ (j.map𝒪.unitMod N).H q a ≠ 0 := by
  by_cases hz : (j.map𝒪.unitMod N).H q a = 0
  · obtain ⟨b,hb⟩ := (h.lift_iff j hj hc q a).mp hz
    exact Or.inl ⟨b,fun e ↦ ha (hb.symm.trans (by rw [e,map_zero])),hb⟩
  · exact Or.inr hz
end LabelMap

#print axioms closed_unit_ker_stalk
#print axioms LabelMap.ker_eq
#print axioms LabelMap.quotientEquiv
#print axioms LabelMap.quotientEquiv_comp
#print axioms LabelMap.shortExact
#print axioms LabelMap.lift_iff
#print axioms LabelMap.dichotomy
end Q478.Power60
