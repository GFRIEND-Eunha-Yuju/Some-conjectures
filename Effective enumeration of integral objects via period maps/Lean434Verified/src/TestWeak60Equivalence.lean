import TestWeak60Period

/-! On an affine atlas the two existence promises are equivalent. This does
not identify the two resolutions or assert finiteness upstairs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive.PathGeneration Positive.Whole.Seven44
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
namespace Q478.Weak60

theorem of_seven {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}
    (h : SevenPeriod J) : WeakPeriod J := by
  cases h with
  | @resolved U i _ L r V _ _ _ W _ _ H β Γ _ hΓ period hr hi hf ha hl =>
    have : IsProper r := @IsProjective.isProper _ _ r hr.projective
    have : IsDominant i := (isDominant_iff _).mpr hi
    have : IsDominant L.j := (isDominant_iff _).mpr L.dense
    have hb : Scheme.BirationalOver r (𝟙 _) :=
      (L.j.birationalOver r i hr.comm).symm.trans (i.birationalOver (𝟙 _) i (Category.comp_id _))
    exact WeakPeriod.resolved hr.over hb hf ha hl

theorem weak_iff_seven {R : Atlas (Sp ℂ)} [IsAffine R.U] (J : ComplexAtlas R) :
    WeakPeriod J ↔ SevenPeriod J := ⟨WeakPeriod.toSeven, of_seven⟩

#check @weak_iff_seven
#print axioms weak_iff_seven
end Q478.Weak60
end
