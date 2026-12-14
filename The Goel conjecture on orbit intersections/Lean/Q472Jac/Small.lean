import Q472Jac.Powers
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.Algebraic.Integral

/-! Relative algebraic closure of the field of small elements. -/

noncomputable section
namespace Q472Jac

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel

private lemma algebraic_pow_expansion {E K : Type} [Field E] [Field K] [Algebra E K]
    {x : K} (hx : IsAlgebraic E x) :
    ∃ (d : ℕ) (a : Fin d → E),
      x ^ ((∑ i : Fin d, i.val) + 1) =
        ∑ i : Fin d, algebraMap E K (a i) * x ^ i.val := by
  let b := Algebra.adjoin.powerBasis hx.isIntegral
  let n := (∑ i : Fin b.dim, i.val) + 1
  refine ⟨b.dim, fun i => b.basis.repr (b.gen ^ n) i, ?_⟩
  have h := congrArg (Algebra.adjoin E ({x} : Set K)).val
    (b.basis.sum_repr (b.gen ^ n)).symm
  simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes,
    b.basis_eq_pow, map_pow] at h
  exact h

universe u

/-- In the power basis, choose the exponent one larger than the sum of all
the basis exponents. After cancellation, the coefficient heights and the
cost of addition bound one copy of the height of the generator. -/
theorem small_of_algebraic {C : Type u} (M : ManySortedModel C) (F : Fam C)
    [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.Basic] [M.NumberFieldTheory F]
    {H : M.R} (hu : Unlimited H) {K : Type} [Field K] [CharZero K]
    (ev : K →+* M.ty F) (x : K) (hx : IsAlgebraic ((M.smallField F hu).comap ev) x) :
    ev x ∈ M.smallField F hu := by
  obtain ⟨d, a, ha⟩ := algebraic_pow_expansion hx
  have he := congrArg ev ha
  simp only [map_pow, map_sum, map_mul] at he
  change ev x ^ ((∑ i : Fin d, i.val) + 1) =
    ∑ i : Fin d, ev (a i : K) * ev x ^ i.val at he
  have hc : Little H (∑ i : Fin d, M.height (ev (a i : K))) :=
    Little.sum hu.nonneg fun i _ => (mem_smallField (h := hu)).mp (a i).property
  have h : M.height (ev x ^ ((∑ i : Fin d, i.val) + 1)) ≤
      (Finset.univ : Finset (Fin d)).card +
        ∑ i : Fin d, (M.height (ev (a i : K)) + M.height (ev x ^ i.val)) := by
    rw [he]
    refine (height_sum_le M Finset.univ
      (fun i : Fin d => ev (a i : K) * ev x ^ i.val)).trans ?_
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => M.height_mul_le _ _)
  simp only [height_pow, Nat.cast_add, Nat.cast_one, Nat.cast_sum,
    add_mul, one_mul, Finset.sum_add_distrib, ← Finset.sum_mul] at h
  rw [mem_smallField]
  apply (((Limited.natCast (Finset.univ : Finset (Fin d)).card).little hu).add hc).of_le
    (M.height_nonneg _)
  rw [add_comm _ (M.height (ev x)), ← add_assoc] at h
  exact le_of_add_le_add_right h

end Q472Jac
