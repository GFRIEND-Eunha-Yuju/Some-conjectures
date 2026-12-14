import Q475.Denominator
import Q475.WronskianCoset
import Q475.Coset

open Filter
namespace Q475

theorem finite_rank (HL : LaurentLog) (HC : LaurentConstant) (HG : Gunaydin)
    (hdiv : FunctionFieldDivisors) (hder : FunctionFieldDerivations)
    {n : ℕ} (hn : 0 < n) (V : Set (Point n)) (ht : Toric V) (hc : TorusClosed V)
    (hir : Irred V) (hfree : MultFree V) (hd : DimLE V n)
    (hs : (pureStabilizer V).Finite) (Λ : AddSubgroup (Fin n → ℂ))
    (Γ : Submodule ℚ ℂ) (hΓ : Γ.FG) (hx : ∀ x ∈ Λ, ∀ i, x i ∈ Γ) :
    ¬ DenseGraph V Λ := by
  classical
  intro h
  obtain ⟨U,hU⟩ := generic_filter V Λ hir h
  haveI : Module.Finite ℚ Γ := (Module.Finite.iff_fg).mpr hΓ
  let β := Module.finBasis ℚ Γ
  have hli := β.linearIndependent.map' Γ.subtype (Submodule.ker_subtype Γ)
  have hr : ∀ x ∈ Λ, ∀ i, x i ∈ Submodule.span ℚ (Set.range (Γ.subtype ∘ β)) := by
    intro x hm i
    rw [Set.range_comp, ← Submodule.map_span, β.span_eq, Submodule.map_top,
      Submodule.range_subtype]
    exact hx x hm i
  obtain ⟨B,γ,G,hspan,hfg,hh⟩ := denominator_reduction HG V ht hc hs Λ
    (Γ.subtype ∘ β) hli hr U hU
  have hxG : ∀ᶠ a in (U : Filter (Hits V Λ)), a.val ∈ G := hh.mono fun _ ha => ha.2.1
  obtain ⟨b,hb,hal⟩ := algebraic_coset_of_blocks hdiv hder U (fun a => a.val)
    G hfg hxG B hspan (hh.mono fun _ ha => ha.1)
  exact coset_contradiction HL HC hn V hir hfree hd Λ U hU G hfg hxG b hb hal

end Q475
