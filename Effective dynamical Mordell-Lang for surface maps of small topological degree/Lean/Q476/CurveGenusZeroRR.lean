import Mathlib
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SinglePointSectionOrder
import Nyll.AlgebraicCurves.Divisors.Degree.DegreePoleDivisorEqFinrankAdjoin
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental

/-!
# A rational parameter on a genus-zero function field

Over an algebraically closed base, the Riemann–Roch dimension jumps at
each divisor consisting of a single place. A section realizing this jump
has one simple pole and generates the function field.
-/

namespace Q476.CurveGenusZeroRR

open AlgebraicCurve
open scoped IntermediateField

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

private theorem transcendental_of_not_constant {y : F}
    (notConstant : y ∉ LSpace (0 : Divisor K F)) : Transcendental K y := by
  classical
  intro algebraic
  have : FiniteDimensional K K⟮y⟯ := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact algebraic.isIntegral
  have : Algebra.IsIntegral K K⟮y⟯ := Algebra.IsIntegral.of_finite _ _
  have onto : Function.Bijective (algebraMap K K⟮y⟯) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨c, hc⟩ := onto.surjective ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩
  have eq : algebraMap K F c = y := congrArg (fun z : K⟮y⟯ => (z : F)) hc
  exact notConstant (eq ▸ algebraMap_mem_lSpace_zero (K := K) (F := F) c)

/-- A section that appears for the first time at P has precisely P as pole divisor. -/
theorem pole_divisor_of_jump (P : Place K F) {y : F}
    (bounded : y ∈ LSpace (Finsupp.single P 1))
    (jump : y ∉ LSpace (0 : Divisor K F)) :
    ∀ v : Place K F, (Finsupp.single P (1 : ℤ)) v = max 0 (-v.ord y) := by
  classical
  have nonzero : y ≠ 0 := by
    rintro rfl
    exact jump (LSpace (0 : Divisor K F)).zero_mem
  intro v
  by_cases same : v = P
  · subst v
    have exactOrder := ord_eq_neg_of_mem_lSpace_not_mem_sub_single P bounded
      (by simpa only [sub_self] using jump)
    rw [exactOrder, Finsupp.single_eq_same]
    norm_num
  · have order := (mem_lSpace_iff_ord.mp bounded).resolve_left nonzero v
    rw [Finsupp.single_eq_of_ne same] at order ⊢
    omega

/-- At a prescribed place, the parameter may be chosen with no other poles. -/
theorem parameter_at (x : F) (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ F] (genus : genusFF K F = 0) (P : Place K F) :
    ∃ y : F, Transcendental K y ∧ K⟮y⟯ = ⊤ ∧
      ∀ v : Place K F, (Finsupp.single P (1 : ℤ)) v = max 0 (-v.ord y) := by
  classical
  have : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental x hx
  have degree : Divisor.degree (Finsupp.single P 1) = 1 := by
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed P]
    norm_num
  obtain ⟨t, ht, finite, separable⟩ :=
    exists_separating_transcendental_of_perfectField hx inferInstance
  have dim := ell_eq_degree_add_one_sub_genusFF_of_isAlgClosed_of_isSeparable
    K t ht finite separable (Finsupp.single P 1) (by rw [genus, degree]; norm_num)
  rw [degree, genus] at dim
  have constants := ell_zero_eq_one_of_constantsAreBase
    (constantsAreBase_of_isAlgClosed_of_transcendental x hx)
  obtain ⟨y, bounded, jump⟩ :
      ∃ y : F, y ∈ LSpace (Finsupp.single P 1) ∧ y ∉ LSpace (0 : Divisor K F) := by
    by_contra none
    have same : LSpace (Finsupp.single P 1) = LSpace (0 : Divisor K F) := by
      apply le_antisymm
      · intro y hy
        exact Classical.byContradiction fun h => none ⟨y, hy, h⟩
      · apply lSpace_mono
        intro v
        by_cases hv : v = P
        · subst v
          simp
        · simp [Finsupp.single_eq_of_ne hv]
    have equal : ell (Finsupp.single P 1) = ell (0 : Divisor K F) :=
      congrArg (fun U : Submodule K F => Module.finrank K U) same
    omega
  have hy := transcendental_of_not_constant jump
  have poles := pole_divisor_of_jump P bounded jump
  have : FiniteDimensional K⟮y⟯ F := finiteDimensional_adjoin_of_transcendental x hy
  have rank := degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental
    y hy (Finsupp.single P 1) poles
  rw [degree] at rank
  have rankOne : Module.finrank K⟮y⟯ F = 1 := by omega
  have onto : Function.Bijective (algebraMap K⟮y⟯ F) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp rankOne
  refine ⟨y, hy, ?_, poles⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨w, hw⟩ := onto.surjective z
  rw [← hw]
  exact w.property

/-- No rational place or choice of a separating parameter is required as input. -/
theorem exists_parameter (x : F) (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ F] (genus : genusFF K F = 0) :
    ∃ y : F, Transcendental K y ∧ K⟮y⟯ = ⊤ := by
  have places : Nonempty (Place K F) := by
    by_contra empty
    have rank := degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental
      x hx (0 : Divisor K F) (fun v => (empty ⟨v⟩).elim)
    rw [map_zero] at rank
    have positive : 0 < Module.finrank K⟮x⟯ F := Module.finrank_pos
    omega
  obtain ⟨P⟩ := places
  obtain ⟨y, hy, generated, _⟩ := parameter_at x hx genus P
  exact ⟨y, hy, generated⟩

/-- The genus-zero classification at the level of function fields. -/
theorem rational_function_field (x : F) (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ F] (genus : genusFF K F = 0) :
    Nonempty (RatFunc K ≃ₐ[K] F) := by
  obtain ⟨y, hy, generated⟩ := exists_parameter x hx genus
  have equiv : Nonempty (RatFunc K ≃ₐ[K] K⟮y⟯) :=
    ⟨RatFunc.algEquivOfTranscendental y hy⟩
  rw [generated] at equiv
  obtain ⟨e⟩ := equiv
  exact ⟨e.trans (IntermediateField.topEquiv (F := K) (E := F))⟩

end Q476.CurveGenusZeroRR
