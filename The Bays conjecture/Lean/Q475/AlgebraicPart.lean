import Q475.Dagger

open Filter
namespace Q475
variable {n : ℕ}

def algebraicPart (Γ : AddSubgroup (Fin n → ℂ)) : AddSubgroup (Fin n → ℂ) where
  carrier := {x | x ∈ Γ ∧ ∀ i, IsAlgebraic ℚ (Complex.exp (x i))}
  zero_mem' := by
    refine ⟨Γ.zero_mem, fun i => ?_⟩
    simp only [Pi.zero_apply, Complex.exp_zero]
    exact isAlgebraic_one
  add_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, k⟩
    refine ⟨Γ.add_mem hx hy, fun i => ?_⟩
    rw [Pi.add_apply, Complex.exp_add]
    exact (h i).mul (k i)
  neg_mem' := by
    rintro x ⟨hx,h⟩
    refine ⟨Γ.neg_mem hx, fun i => ?_⟩
    rw [Pi.neg_apply, Complex.exp_neg]
    exact (h i).inv

theorem algebraicPart_fg (Γ : AddSubgroup (Fin n → ℂ)) (hfg : Γ.FG) :
    (algebraicPart Γ).FG := by
  have h : Γ.toIntSubmodule.FG :=
    (Submodule.fg_iff_addSubgroup_fg _).mpr hfg
  have hle : (algebraicPart Γ).toIntSubmodule ≤ Γ.toIntSubmodule :=
    fun _ hx => hx.1
  exact (Submodule.fg_iff_addSubgroup_fg _).mp (h.of_le hle)

theorem algebraicPart_eventually {ι : Type*} (U : Ultrafilter ι) (x : ι → Fin n → ℂ)
    (Γ : AddSubgroup (Fin n → ℂ)) (hx : ∀ a, x a ∈ Γ) (b : Fin n → ℂ) (hb : b ∈ Γ)
    (h : ∀ᶠ a in (U : Filter ι), ∀ i,
      IsAlgebraic ℚ (Complex.exp (x a i) / Complex.exp (b i))) :
    ∀ᶠ a in (U : Filter ι), x a - b ∈ algebraicPart Γ := by
  filter_upwards [h] with a ha
  refine ⟨Γ.sub_mem (hx a) hb, fun i => ?_⟩
  rw [Pi.sub_apply, Complex.exp_sub]
  exact ha i

end Q475
