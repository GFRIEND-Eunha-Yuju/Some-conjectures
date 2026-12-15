import PositiveRETComponentSigma
import PositiveRETComponentStab
import PositiveRETComponentCover

namespace Positive

theorem ret_component_sigma {G E X : Type} [Group G] [Finite G] [TopologicalSpace E]
    (f : E → X) (x : E) (a : G → E → E) (hc : ∀ g, Continuous (a g))
    (h1 : ∀ x, a 1 x = x) (hm : ∀ g h x, a (g * h) x = a g (a h x))
    (hover : ∀ g x, f (a g x) = f x)
    (htrans : ∀ x y, f x = f y → ∃ g, a g x = y)
    (hopen : IsOpen (connectedComponent x))
    (hsurj : Function.Surjective (fun z : connectedComponent x => f z.val)) :
    ∃ (I : Type) (_ : Finite I) (r : I → G) (e : (Σ _ : I, connectedComponent x) ≃ₜ E),
      (∀ i z, e ⟨i,z⟩ = a (r i) z.val) ∧ ∀ z, f (e z) = f z.2.val := by
  classical
  let I := Set.range (fun g : G => connectedComponent (a g x))
  have rep (i : I) : ∃ g : G, connectedComponent (a g x) = i.val := i.property
  choose r hr using rep
  let A (g : G) : E ≃ₜ E :=
    { toFun := a g
      invFun := a g⁻¹
      left_inv := fun y => by rw [← hm, inv_mul_cancel, h1]
      right_inv := fun y => by rw [← hm, mul_inv_cancel, h1]
      continuous_toFun := hc g
      continuous_invFun := hc g⁻¹ }
  have comp (i : I) (z : connectedComponent x) :
      i.val = connectedComponent (a (r i) z.val) :=
    (hr i).symm.trans (connectedComponent_eq ((hc (r i)).mapsTo_connectedComponent x z.property))
  have disj (i j : I) (z w : connectedComponent x)
      (h : a (r i) z.val = a (r j) w.val) : i = j := by
    apply Subtype.ext
    rw [comp i z, comp j w, h]
  have surj (y : E) : ∃ (i : I) (z : connectedComponent x), a (r i) z.val = y := by
    obtain ⟨z,hz⟩ := hsurj (f y)
    obtain ⟨g,hg⟩ := htrans z.val y hz
    let i : I := ⟨connectedComponent (a g x), g, rfl⟩
    have hy : y ∈ connectedComponent (a (r i) x) := by
      rw [hr i, ← hg]
      exact (hc g).mapsTo_connectedComponent x z.property
    have hin := (hc (r i)⁻¹).mapsTo_connectedComponent (a (r i) x) hy
    rw [← hm, inv_mul_cancel, h1] at hin
    exact ⟨i, ⟨_,hin⟩, (A (r i)).apply_symm_apply y⟩
  obtain ⟨e,he⟩ := ret_sigma_homeo (fun (i : I) (z : connectedComponent x) => a (r i) z.val)
    (fun i => (hc (r i)).comp continuous_subtype_val)
    (fun i => (A (r i)).isOpenMap.comp hopen.isOpenMap_subtype_val)
    (fun i => (A (r i)).injective.comp Subtype.val_injective) disj surj
  refine ⟨I, (Set.finite_range (fun g : G => connectedComponent (a g x))).to_subtype,
    r,e,he,?_⟩
  rintro ⟨i,z⟩
  rw [he]
  exact hover _ _

#print axioms ret_component_sigma
end Positive

