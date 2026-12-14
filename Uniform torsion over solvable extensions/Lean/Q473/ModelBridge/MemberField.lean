import Q473.ModelBridge.Actual
import Q473.ModelBridge.BoundedField
import Q473.Variety.Descent

/-! The bound over the ground field and over the rationals. -/
namespace Q473.ModelBridge

open Q473.Variety Q473.Main

variable {g d : ℕ}

theorem member_end_field_bound (i : Member g d)
    {H : Type} [AddCommGroup H] [Module.Free ℤ H] [Module.Finite ℤ H]
    (ρ : MemberOrder i →+* Module.End ℤ H) (hf : Function.Injective ρ)
    (hdim : Module.finrank ℤ H = 2 * g) :
    ∃ F : IntermediateField i.K (AlgebraicClosure i.K),
      FiniteDimensional i.K F ∧ IsGalois i.K F ∧
      Module.finrank i.K F ≤ 3 ^ ((2 * g) ^ 4) ∧
      Module.finrank ℚ F ≤ d * 3 ^ ((2 * g) ^ 4) ∧
      fixedEndRing i.variety F = geometricEndRing i.variety ∧
      ∀ r : MemberOrder i, Set.MapsTo r.val
        (i.variety.toGeometric F).range (i.variety.toGeometric F).range := by
  obtain ⟨F, hfin, hgal, hdeg, hfix⟩ := geometric_end_field_bound i.variety ρ hf
    (hdim.trans (congrArg (2 * ·) i.dimension.symm))
  rw [i.dimension] at hdeg
  refine ⟨F, hfin, hgal, hdeg, ?_, ?_, ?_⟩
  · rw [← Module.finrank_mul_finrank ℚ i.K F]
    exact Nat.mul_le_mul i.degree hdeg
  · apply SetLike.ext
    intro f
    exact ⟨fun h => h.1, fun hf' => ⟨hf', fun σ hσ => hfix σ hσ ⟨f, hf'⟩⟩⟩
  · intro r x hx
    apply (i.variety.mem_range_toGeometric_iff F _).mpr
    intro σ hσ
    exact (hfix σ hσ r x).symm.trans (congrArg r.val
      ((i.variety.mem_range_toGeometric_iff F x).mp hx σ hσ))

end Q473.ModelBridge
