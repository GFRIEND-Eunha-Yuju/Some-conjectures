import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Torsion
import Mathlib.Algebra.Module.Torsion.Free

/-! Integer weights separating arbitrary exponents in the group of powered roots. -/

namespace Q474.Counter

theorem exists_separating_coordinates {Γ ι : Type*} [CommGroup Γ] [Fintype ι]
    (g : ι → Γ) (hgen : Subgroup.closure (Set.range g) = ⊤)
    (ht : ∀ x : Γ, IsOfFinOrder x → x = 1) :
    ∃ k : ℕ, ∃ coord : Fin k → Additive Γ →+ ℤ,
      ∀ x y, x ≠ y → ∃ i, coord i x ≠ coord i y := by
  letI : Group.FG Γ := Group.fg_iff.mpr ⟨Set.range g, hgen, Set.finite_range g⟩
  letI : IsMulTorsionFree Γ := .of_not_isOfFinOrder fun x hx hfin => hx (ht x hfin)
  letI : Module.Finite ℤ (Additive Γ) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  obtain ⟨k, B⟩ : Σ k : ℕ, Module.Basis (Fin k) ℤ (Additive Γ) :=
    Module.basisOfFiniteTypeTorsionFree'
  refine ⟨k, fun i => (B.coord i).toAddMonoidHom, ?_⟩
  intro x y hxy
  by_contra h
  apply hxy
  apply B.repr.injective
  apply Finsupp.ext
  intro i
  by_contra hi
  exact h ⟨i, hi⟩

end Q474.Counter
