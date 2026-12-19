import TestSeven54Hodge

/-! # The Siegel quotient as genuine orbits in the pure domain
No choice of lift is used to define the target map.  In particular equal
sets in the pure domain reflect equality in the original Siegel quotient. -/
noncomputable section
namespace Q478.TheoremSeven.Seven54
open Q478.Twelve.LegendreProduct Q478.Twelve.PolarizedFrames
open PolarizedOrbit Positive.Active.PeriodDomainInput
open OAI.NumberTheory.Transcendence.MumfordTate.H
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 6500
variable {n : ℕ}

local instance pureAction (n : ℕ) : MulAction (integralSp n) (PureDomain n) :=
  (weightOne n).domainAction (complexify n) (integralSp n) (integral_isometric n)

theorem change_of_frame (g : integralSp n) :
    (rho (complexify n) g).toLinearMap = extendReal g.val := by
  apply ext_real (complexify n)
  intro v
  rw [LinearEquiv.coe_coe, rho_in]
  have h (w : RealSpace n) : realIn (complexify n) w = includeReal n w := by
    change complexify n (1 ⊗ₜ[ℝ] w) = _
    rw [complexify_tmul, one_smul]
  rw [h, h, extend_include]
  rfl

theorem toPure_smul (g : integralSp n) (F : PeriodDomain n) :
    toPure (g • F) = g • toPure F := by
  apply Subtype.ext
  apply VHS.Flag.ext
  funext p
  ext v
  obtain ⟨w, rfl⟩ := (rho (complexify n) g).surjective v
  change rho (complexify n) g w ∈ (g • F).val p ↔
    rho (complexify n) g w ∈ (g • toPure F).val.fil p
  rw [smul_step, ← change_of_frame, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  exact ((weightOne n).mem_flagAction (complexify n) (integralSp n)
    (integral_isometric n) g (toPure F).val p w).symm

theorem orbit_iff (F G : PeriodDomain n) :
    MulAction.orbit (integralSp n) (toPure F) = MulAction.orbit (integralSp n) (toPure G) ↔
      quotient F = quotient G := by
  rw [MulAction.orbit_eq_iff, MulAction.mem_orbit_iff, quotient_eq_iff]
  exact exists_congr fun g ↦ by rw [← toPure_smul, toPure_injective.eq_iff]

def flagOrbit (n : ℕ) : PeriodTarget n ↪ Set (PureDomain n) where
  toFun := Quotient.lift (fun F ↦ MulAction.orbit (integralSp n) (toPure F))
    fun F G h ↦ (orbit_iff F G).mpr (Quotient.sound h)
  inj' := by
    intro a b
    obtain ⟨F, rfl⟩ := Quotient.exists_rep a
    obtain ⟨G, rfl⟩ := Quotient.exists_rep b
    exact (orbit_iff F G).mp

def siegelOrbit (n : ℕ) : SiegelTarget n ↪ Set (PureDomain n) :=
  (orbitHomeomorph n).symm.toEquiv.toEmbedding.trans (flagOrbit n)

theorem siegelOrbit_apply (Z : Siegel n) :
    siegelOrbit n (siegelQuotient Z) = MulAction.orbit (integralSp n) (toPure (ofSiegel Z)) :=
  rfl

theorem fibres {T : Type} {f : T → SiegelTarget n} (hf : ∀ c, (f ⁻¹' {c}).Finite)
    (c : Set (PureDomain n)) : ((siegelOrbit n ∘ f) ⁻¹' {c}).Finite := by
  by_cases h : ∃ q, siegelOrbit n q = c
  · obtain ⟨q, rfl⟩ := h
    exact (hf q).subset fun _ hx ↦ (siegelOrbit n).injective hx
  exact Set.finite_empty.subset fun t ht ↦ (h ⟨f t, ht⟩).elim

end Q478.TheoremSeven.Seven54
end
