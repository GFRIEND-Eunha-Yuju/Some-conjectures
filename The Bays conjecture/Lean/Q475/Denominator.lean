import Q475.DenominatorBlocks
import Q475.DenominatorBound
import Q475.DenominatorClosed
import Q475.DenominatorFG
import Q475.DenominatorGeneric
import Q475.DenominatorStabilizer

open Filter
namespace Q475

/-- On the original generic filter we have one finite family of minimal blocks
whose differences span all rows and one integer-matrix parametrization. -/
theorem denominator_reduction (HG : Gunaydin) {n r : ℕ} (V : Set (Point n))
    (ht : Toric V) (hc : TorusClosed V) (hs : (pureStabilizer V).Finite)
    (Λ : AddSubgroup (Fin n → ℂ)) (β : Fin r → ℂ) (hli : LinearIndependent ℚ β)
    (hΛ : ∀ x ∈ Λ, ∀ i, x i ∈ Submodule.span ℚ (Set.range β))
    (U : Ultrafilter (Hits V Λ))
    (hU : ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
      ∀ᶠ a in (U : Filter (Hits V Λ)), f (hit V Λ a) ≠ 0) :
    ∃ (B : Finset (ExpBlock n)) (γ : Fin r → ℂ) (G : AddSubgroup (Fin n → ℂ)),
      Submodule.span ℚ (blockDifferences B) = ⊤ ∧ G.FG ∧
      ∀ᶠ a in (U : Filter (Hits V Λ)), (∀ b ∈ B, b.Minimal (hit V Λ a).val) ∧
        a.val ∈ G ∧ ∃ M : Fin n → Fin r → ℤ, ∀ i, a.val i = ∑ j, (M i j : ℂ) * γ j := by
  classical
  obtain ⟨B, hB, hst⟩ := denominator_blocks V ht (denominator_closed V hc)
  have hspan := denominator_span V B hs hst
  obtain ⟨N, hN, hbound⟩ := denominator_bound HG β hli B hspan
  obtain ⟨γ, G, hG, hgen⟩ := denominator_fg (n := n) β N hN
  refine ⟨B, γ, G, hspan, hG, ?_⟩
  have hmin : ∀ᶠ a in (U : Filter (Hits V Λ)), ∀ b ∈ B, b.Minimal (hit V Λ a).val := by
    rw [eventually_all_finset]
    exact fun b hb => denominator_generic V Λ U hU b (hB b hb)
  filter_upwards [hmin] with a ha
  refine ⟨ha, ?_⟩
  obtain ⟨Q, hQ⟩ := denominator_basis β a.val (hΛ a.val a.property.1)
  change ∀ b ∈ B, b.Minimal (graph a.val) at ha
  rw [hQ] at ha ⊢
  exact hgen Q (hbound Q ha)

end Q475
