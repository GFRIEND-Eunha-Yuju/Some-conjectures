import Q475.AlgebraicPart
import Q475.SEACTranslate

open Filter
namespace Q475
variable {n : ℕ}

theorem coset_contradiction (HL : LaurentLog) (HC : LaurentConstant)
    (hn : 0 < n) (V : Set (Point n)) (hir : Irred V)
    (hfree : MultFree V) (hd : DimLE V n)
    (Λ : AddSubgroup (Fin n → ℂ)) (U : Ultrafilter (Hits V Λ))
    (hU : ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
      ∀ᶠ a in (U : Filter (Hits V Λ)), f (hit V Λ a) ≠ 0)
    (Γ : AddSubgroup (Fin n → ℂ)) (hfg : Γ.FG)
    (hx : ∀ᶠ a in (U : Filter (Hits V Λ)), a.val ∈ Γ)
    (b : Fin n → ℂ) (hb : b ∈ Γ)
    (h : ∀ᶠ a in (U : Filter (Hits V Λ)), ∀ i,
      IsAlgebraic ℚ (Complex.exp (a.val i) / Complex.exp (b i))) : False := by
  apply dagger HL HC hn (translateV V b) (translateV_irred V b hir)
    (translateV_free V b hfree) (translateV_dim V b hd)
    (algebraicPart Γ) (algebraicPart_fg Γ hfg) (fun _ hm => hm.2)
  intro f hf hnz
  have hne : translatePull V b f ≠ 0 :=
    fun e => hnz (translatePull_injective V b (e.trans (map_zero (translatePull V b)).symm))
  obtain ⟨a,ha,hm,hal⟩ := ((hU _ (translatePull_mem V b f hf) hne).and (hx.and h)).exists
  have he : graph (a.val - b) = (translatePoint V b (hit V Λ a)).val := by
    refine Prod.ext rfl ?_
    funext i
    exact Complex.exp_sub _ _
  refine ⟨a.val - b, ⟨Γ.sub_mem hm hb, fun i => ?_⟩,
    he.symm ▸ (translatePoint V b (hit V Λ a)).property, ?_⟩
  · rw [Pi.sub_apply, Complex.exp_sub]
    exact hal i
  · convert ha using 1
    exact congrArg f (Subtype.ext he)

end Q475
