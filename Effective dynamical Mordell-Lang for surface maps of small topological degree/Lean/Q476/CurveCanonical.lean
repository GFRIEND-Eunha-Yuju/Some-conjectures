import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds

/-! Recognition of the canonical class from the Riemann–Roch formula. -/

namespace Q476.CurveCanonical

open AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  {D D' : Divisor K F} {g : ℕ}

/-- Apply the formula at zero and at the canonical divisor. -/
theorem canonical_data (hC : ConstantsAreBase K F)
    (hRR : ∀ E : Divisor K F, (ell E : ℤ) - (ell (D - E) : ℤ) =
      Divisor.degree E + 1 - (g : ℤ)) :
    Divisor.degree D = 2 * (g : ℤ) - 2 ∧ ell D = g := by
  have hzero := hRR 0
  have hself := hRR D
  rw [sub_zero, map_zero, ell_zero_eq_one_of_constantsAreBase hC] at hzero
  rw [sub_self, ell_zero_eq_one_of_constantsAreBase hC] at hself
  constructor <;> omega

variable [IsCurveOver K F]

/-- A nonzero section of the degree-zero difference has precisely the
prescribed orders. A strict inequality would leave an effective divisor
after removing a place of positive degree. -/
theorem isPrincipal_sub_of_section (hdeg : Divisor.degree D' = Divisor.degree D)
    (hpos : 0 < ell (D - D')) : (D' - D).IsPrincipal := by
  classical
  have : Nontrivial (LSpace (D - D')) :=
    Module.nontrivial_of_finrank_pos (R := K) hpos
  obtain ⟨f, hf⟩ := exists_ne (0 : LSpace (D - D'))
  have hf0 : (f : F) ≠ 0 := fun h => hf (Subtype.ext h)
  obtain ⟨P, hP, hPdeg⟩ := HasPrincipalDivisors.exists_divisor (K := K) (f : F) hf0
  have hle : ∀ v : Place K F, (D' - D) v ≤ P v := by
    intro v
    rw [hP v, Finsupp.sub_apply]
    have h := (mem_lSpace_iff_ord.mp f.property).resolve_left hf0 v
    rwa [Finsupp.sub_apply, neg_sub] at h
  refine ⟨(f : F), hf0, fun v => ?_⟩
  rw [← hP v]
  apply le_antisymm (hle v)
  by_contra h
  have heff : ∀ w : Place K F,
      0 ≤ (P - (D' - D) - Finsupp.single v (1 : ℤ) : Divisor K F) w := by
    intro w
    rw [Finsupp.sub_apply, Finsupp.sub_apply]
    by_cases hw : w = v
    · subst w
      rw [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hw, sub_zero]
      exact sub_nonneg.mpr (hle w)
  have hnonneg := Divisor.degree_nonneg_of_nonneg heff
  rw [map_sub, map_sub, map_sub, Divisor.degree_single, hPdeg, hdeg, one_mul] at hnonneg
  have : Module.Finite K v.ResidueField := IsCurveOver.finite_residueField v
  have hposv : 0 < v.deg := Module.finrank_pos
  omega

/-- Numerical recognition of the canonical class, with the sign needed
for multiplication after pullback on sections. -/
theorem isPrincipal_sub
    (hRR : ∀ E : Divisor K F, (ell E : ℤ) - (ell (D - E) : ℤ) =
      Divisor.degree E + 1 - (g : ℤ))
    (hD : Divisor.degree D = 2 * (g : ℤ) - 2)
    (hdeg : Divisor.degree D' = 2 * (g : ℤ) - 2)
    (hell : ell D' = g) : (D' - D).IsPrincipal := by
  apply isPrincipal_sub_of_section (hdeg.trans hD.symm)
  have h := hRR D'
  rw [hell, hdeg] at h
  omega

theorem isPrincipal_sub_of_eq (hC : ConstantsAreBase K F)
    (hRR : ∀ E : Divisor K F, (ell E : ℤ) - (ell (D - E) : ℤ) =
      Divisor.degree E + 1 - (g : ℤ))
    (hdeg : Divisor.degree D' = Divisor.degree D)
    (hell : ell D' = ell D) : (D' - D).IsPrincipal := by
  obtain ⟨hD, hdim⟩ := canonical_data hC hRR
  exact isPrincipal_sub hRR hD (hdeg.trans hD) (hell.trans hdim)

end Q476.CurveCanonical
