import Q475.WronskianOrders
import Q475.WronskianSelect
import Q475.WronskianField
import Q475.WronskianGamma
import Q475.WronskianSupport

open Filter

namespace Q475

/-- A common divisor vector gives algebraic ratios to a single group element. -/
theorem algebraic_coset_of_blocks (hdiv : FunctionFieldDivisors)
    (hder : FunctionFieldDerivations) {n : ℕ} {ι : Type*} (U : Ultrafilter ι)
    (x : ι → Fin n → ℂ) (Γ : AddSubgroup (Fin n → ℂ)) (hfg : Γ.FG)
    (hx : ∀ᶠ a in (U : Filter ι), x a ∈ Γ) (B : Finset (ExpBlock n))
    (hspan : Submodule.span ℚ (blockDifferences B) = ⊤)
    (hmin : ∀ᶠ a in (U : Filter ι), ∀ b ∈ B, b.Minimal (graph (x a))) :
    ∃ b ∈ Γ, ∀ᶠ a in (U : Filter ι), ∀ i,
      IsAlgebraic ℚ (Complex.exp (x a i) / Complex.exp (b i)) := by
  classical
  obtain ⟨V, hV, hcoeff, r, g, hg, hrep⟩ := fg_gamma_values Γ hfg B
  obtain ⟨F, hF, hgF, T, hT, hlift⟩ := fg_function_field V hV g
  obtain ⟨P⟩ := hdiv F hF
  obtain ⟨D, hconst⟩ := hder F hF
  let t : Fin r → F := fun j => ⟨g j, hgF j⟩
  have ht (j) : t j ≠ 0 := fun h => hg j (congrArg Subtype.val h)
  have hchoice (a : ι) (i : Fin n) :
      ∃ m : Fin r → ℤ, x a ∈ Γ → Complex.exp (x a i) = ∏ j, g j ^ m j := by
    by_cases h : x a ∈ Γ
    · obtain ⟨m, hm⟩ := hrep (x a) h i
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun he => (h he).elim⟩
  choose m hm using hchoice
  let y : ι → Fin n → F := fun a i => ∏ j, t j ^ m a i j
  have hy (a) (i) : y a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (ht j)
  have hyexp (a) (ha : x a ∈ Γ) (i) : (y a i : ℂ) = Complex.exp (x a i) := by
    change algebraMap F ℂ (∏ j, t j ^ m a i j) = Complex.exp (x a i)
    rw [hm a i ha, map_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [map_zpow₀]; rfl
  obtain ⟨W, hW, hlog⟩ := smul_log_character D t ht
  obtain ⟨S, hs, hsupp⟩ := finite_order_support P t ht
  have heq := fixed_order_vector F D hconst P T W hT hW U x y B hspan hmin
    (hx.mono hyexp)
    (hx.mono fun a ha b hb u hu => hlift _ (hcoeff _ ha b hb u hu))
    (Eventually.of_forall fun a => hlog (y a) (fun i => ⟨m a i, rfl⟩))
  obtain ⟨b, hb, hrat⟩ := select_constant_ratios P U y (fun a => x a ∈ Γ) hx
    (Eventually.of_forall hy) S hs
    (Eventually.of_forall fun a ν hν hout i => hsupp ν hν hout (m a i)) heq
  refine ⟨x b, hb, ?_⟩
  filter_upwards [hx, hrat] with a ha h
  intro i
  obtain ⟨c, hc⟩ := h i
  have hcast := congrArg (algebraMap F ℂ) hc
  rw [← IsScalarTower.algebraMap_apply, map_div₀] at hcast
  change (c : ℂ) = (y a i : ℂ) / (y b i : ℂ) at hcast
  rw [hyexp a ha i, hyexp b hb i] at hcast
  rw [← hcast]
  exact mem_algebraicClosure_iff.mp c.property

end Q475
