import Mathlib
open Topology
namespace Positive

theorem const_on_connected_fiber {A B E C : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace C] [T2Space E]
    (p : A → B) (u : A → E) (q : B → C) (f : E → C)
    (hu : Continuous u) (h : ∀ x, f (u x) = q (p x))
    (hc : ∀ b, ConnectedSpace ↥(p ⁻¹' {b})) (hf : ∀ c, (f ⁻¹' {c}).Finite)
    {x y : A} (he : p x = p y) : u x = u y := by
  let b := p y
  letI := hc b
  let v : ↥(p ⁻¹' {b}) → ↥(f ⁻¹' {q b}) := fun z =>
    ⟨u z.val,(h z.val).trans (congrArg q (show p z.val = b from z.property))⟩
  have hv : Continuous v := (hu.comp continuous_subtype_val).subtype_mk _
  haveI : Finite ↥(f ⁻¹' {q b}) := (hf (q b)).to_subtype
  have hd : DiscreteTopology ↥(f ⁻¹' {q b}) := by infer_instance
  have hw : v ⟨x,he⟩ = v ⟨y,rfl⟩ := (isPreconnected_range hv).subsingleton (Set.mem_range_self _) (Set.mem_range_self _)
  exact congrArg Subtype.val hw

theorem quotient_equiv {A B E : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace E]
    (p : A → B) (u : A → E) (hp : IsQuotientMap p) (hu : IsQuotientMap u)
    (h : ∀ x y, p x = p y ↔ u x = u y) :
    ∃ e : B ≃ₜ E, ∀ x, e (p x) = u x := by
  choose r hr using hp.surjective
  choose s hs using hu.surjective
  have h₁ (x : A) : u (r (p x)) = u x := (h _ _).mp (hr _)
  have h₂ (x : A) : p (s (u x)) = p x := (h _ _).mpr (hs _)
  let e : B ≃ E := ⟨u ∘ r,p ∘ s,fun b => (h₂ (r b)).trans (hr b),
    fun t => (h₁ (s t)).trans (hs t)⟩
  have he : Continuous e := hp.continuous_iff.mpr
    ((show e ∘ p = u from funext h₁).symm ▸ hu.continuous)
  have hi : Continuous e.symm := hu.continuous_iff.mpr
    ((show e.symm ∘ u = p from funext h₂).symm ▸ hp.continuous)
  exact ⟨⟨e,he,hi⟩,h₁⟩

end Positive
