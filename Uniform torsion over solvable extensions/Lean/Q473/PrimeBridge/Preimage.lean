import Mathlib
import Q473.PrimeBridge.ModImage

/-! Open subgroups obtained by pulling back the finite residue representation. -/

namespace Q473.PrimeBridge

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
  {Γ : Type*} [Group Γ] (τ : Γ →* Matrix.GeneralLinearGroup N ℤ_[p])

theorem modPreimage_index (U : Subgroup (ModImage τ)) :
    (U.comap (modProjection τ)).index = U.index :=
  U.index_comap_of_surjective (modProjection_surjective τ)

variable [TopologicalSpace Γ]

/-- Each residue matrix is locally constant. Finitely many inequalities
of radius one suffice, one for each integral matrix entry. -/
theorem modProjection_eventually_eq (hτ : Continuous τ) (x : Γ) :
    ∀ᶠ g in 𝓝 x, modProjection τ g = modProjection τ x := by
  have hm : Continuous (fun g : Γ => (τ g).val) := Units.continuous_val.comp hτ
  change Continuous (fun g : Γ => fun a b => (τ g).val a b) at hm
  have hsmall : ∀ᶠ g in 𝓝 x, ∀ a b : N, ‖(τ g).val a b - (τ x).val a b‖ < 1 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    have hc : Continuous (fun g : Γ => (τ g).val a b) :=
      (continuous_apply b).comp ((continuous_apply a).comp hm)
    have ho : IsOpen {g : Γ | ‖(τ g).val a b - (τ x).val a b‖ < 1} :=
      isOpen_lt (hc.sub continuous_const).norm continuous_const
    exact ho.mem_nhds (by simp)
  filter_upwards [hsmall] with g hg
  apply modAction_injective τ
  apply Matrix.ext
  intro a b
  rw [modAction_apply, modAction_apply, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  exact (PadicInt.norm_lt_one_iff_dvd _).mp (hg a b)

theorem modPreimage_isOpen (hτ : Continuous τ) (U : Subgroup (ModImage τ)) :
    IsOpen (↑(U.comap (modProjection τ)) : Set Γ) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  filter_upwards [modProjection_eventually_eq τ hτ x] with g hg
  change modProjection τ g ∈ U
  rw [hg]
  exact hx

end Q473.PrimeBridge
