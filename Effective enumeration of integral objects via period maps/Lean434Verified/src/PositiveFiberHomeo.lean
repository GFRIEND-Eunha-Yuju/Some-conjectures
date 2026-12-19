import PositiveFiberQuotient
open Topology
namespace Positive

theorem fiber_homeo {A B E C : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace C] [T2Space E] [T2Space B]
    (p : A → B) (u : A → E) (q : B → C) (f : E → C)
    (hp : IsProperMap p) (hu : IsProperMap u) (h : ∀ x, f (u x) = q (p x))
    (hc : ∀ b, ConnectedSpace ↥(p ⁻¹' {b})) (hd : ∀ e, ConnectedSpace ↥(u ⁻¹' {e}))
    (hf : ∀ c, (f ⁻¹' {c}).Finite) (hq : ∀ c, (q ⁻¹' {c}).Finite) :
    ∃ e : B ≃ₜ E, (∀ x, e (p x) = u x) ∧ ∀ b, f (e b) = q b := by
  have sp : Function.Surjective p := fun b => (isConnected_iff_connectedSpace.mpr (hc b)).1
  have su : Function.Surjective u := fun b => (isConnected_iff_connectedSpace.mpr (hd b)).1
  obtain ⟨e,he⟩ := quotient_equiv p u
    (hp.isClosedMap.isQuotientMap hp.continuous sp)
    (hu.isClosedMap.isQuotientMap hu.continuous su)
    (fun _ _ => ⟨const_on_connected_fiber p u q f hu.continuous h hc hf,
      const_on_connected_fiber u p f q hp.continuous (fun x => (h x).symm) hd hq⟩)
  refine ⟨e,he,fun b => ?_⟩
  obtain ⟨x,rfl⟩ := sp b
  rw [he,h]

#print axioms fiber_homeo
end Positive
