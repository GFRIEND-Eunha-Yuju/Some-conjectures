import Q473.DepthBridge.ProductEntry

import Q473.DepthBridge.ActualFamily

namespace Q473.DepthBridge

open Q473.ModelBridge Q473.Variety

theorem subsingleton_zero_order {a D : ℕ} (i : ProductEntry a D)
    (hi : i.variety.dim = 0)
    (ρ : ↥(geometricEndRing i.variety) →+* Module.End ℤ (Fin (2 * i.variety.dim) → ℤ))
    (hf : Function.Injective ρ) : Subsingleton (productOrder i) := by
  have heq (f g : ↥(geometricEndRing i.variety)) : f = g := by
    apply hf
    apply LinearMap.ext
    intro x
    funext j
    have hpos : 0 < 2 * i.variety.dim := (Nat.zero_le j.val).trans_lt j.isLt
    simp [hi] at hpos
  constructor
  intro f g
  exact Subtype.ext (congrArg (fun x : ↥(geometricEndRing i.variety) => x.val)
    (heq ⟨f.val, f.property.1⟩ ⟨g.val, g.property.1⟩))

theorem finite_zero_orders (a D : ℕ)
    (h : ∀ i : {i : ProductEntry a D // i.variety.dim = 0}, Subsingleton (productOrder i.val)) :
    ∃ s : Set {i : ProductEntry a D // i.variety.dim = 0}, s.Finite ∧
      ∀ i : {i : ProductEntry a D // i.variety.dim = 0}, ∃ j ∈ s,
        Nonempty (productOrder i.val ≃+* productOrder j.val) := by
  by_cases hne : Nonempty {i : ProductEntry a D // i.variety.dim = 0}
  · obtain ⟨j⟩ := hne
    refine ⟨{j}, Set.finite_singleton j, fun i => ⟨j, Set.mem_singleton j, ⟨?_⟩⟩⟩
    haveI := h i
    haveI := h j
    exact {
      toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _
    }
  · exact ⟨∅, Set.finite_empty, fun i => False.elim (hne ⟨i⟩)⟩

end Q473.DepthBridge
