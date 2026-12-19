import PositiveResolveRETFull

open AlgebraicGeometry CategoryTheory Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
namespace Positive
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem resolveRETSecond {Y X T : SFT (Sp ℂ)} {s : (Sp ℂ).pt ℂ}
    {E : Type} [TopologicalSpace E] (r : Y ⟶ X) [IsProper r.hom]
    (hr : IntegralLLP r.hom) (f : E → X.pt s) (h : FinCovering f)
    (e : resolvePull r f ≃ₜ T.pt s) :
    IsProperMap (fun t : T.pt s => (e.symm t).val.2) ∧
    ∀ b : E, ConnectedSpace ↥((fun t : T.pt s => (e.symm t).val.2) ⁻¹' {b}) := by
  have hp : IsProperMap (r.pt : Y.pt s → X.pt s) := r.hom.isProperMap_an r.over
  constructor
  · let G : Set (X.pt s × E) := {w | w.1 = f w.2}
    let k : G ≃ₜ E := {
      toFun := fun w => w.val.2
      invFun := fun b => ⟨(f b, b), rfl⟩
      left_inv := fun w => Subtype.ext (Prod.ext w.property.symm rfl)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (h.proper.continuous.prodMk continuous_id).subtype_mk _ }
    have prod := hp.prodMap (isProperMap_id (X := E))
    exact (k.isProperMap.comp (prod.restrictPreimage G)).comp e.symm.isProperMap
  · intro b
    have hc := retFiber r s (f b) (resolveFiberFull r.hom hr (f b).val)
    let lift : ↥((r.pt : Y.pt s → X.pt s) ⁻¹' {f b}) → resolvePull r f :=
      fun a => ⟨(a.val, b), a.property⟩
    have hl : Continuous lift :=
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    have eq : (fun t : T.pt s => (e.symm t).val.2) ⁻¹' {b} = Set.range (e ∘ lift) := by
      ext t
      obtain ⟨⟨⟨a,c⟩,ha⟩,rfl⟩ := e.surjective t
      constructor
      · intro ht
        change (e.symm (e _)).val.2 = b at ht
        rw [e.symm_apply_apply] at ht
        change c = b at ht
        subst c
        exact ⟨⟨a,ha⟩,rfl⟩
      · rintro ⟨z,hz⟩
        change (e.symm (e _)).val.2 = b
        rw [← hz, Function.comp_apply, e.symm_apply_apply]

    apply isConnected_iff_connectedSpace.mp
    rw [eq]
    exact isConnected_range (e.continuous.comp hl)

#print axioms resolveRETSecond
end Positive

