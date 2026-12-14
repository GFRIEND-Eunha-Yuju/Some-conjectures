import Q474.Decision.TraceCoordinates
import Q474.Decision.TraceBudget
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! An explicit field discriminant bound using only the defining relation
of a primitive integral generator. -/

open Q474.Decision Q474.Decision.FieldCode
open scoped NumberField Classical

namespace Q474.Counter

variable {K : Type} [Field K] [NumberField K] {a : K} {rel : List Rational.Code}

theorem discr_le_integral_basis {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(NumberField.discr K : ℝ)| ≤ ‖algebraMap ℚ ℂ (Algebra.discr ℚ b)‖ := by
  let b' := b.reindex (b.indexEquiv (NumberField.integralBasis K))
  have hd : IsIntegral ℤ ((NumberField.integralBasis K).toMatrix b').det := by
    apply IsIntegral.det
    intro i j
    have hbj : IsIntegral ℤ (b' j) := by
      unfold b'
      rw [Module.Basis.coe_reindex]
      exact hb _
    let x : 𝓞 K := ⟨b' j, hbj⟩
    rw [Module.Basis.toMatrix_apply]
    change IsIntegral ℤ ((NumberField.integralBasis K).repr (algebraMap (𝓞 K) K x) i)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hd
  have he : Algebra.discr ℚ b = (z : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
    calc
      _ = Algebra.discr ℚ b' := by
        unfold b'
        rw [Module.Basis.coe_reindex, Algebra.discr_reindex]
      _ = _ := by
        rw [← (NumberField.integralBasis K).toMatrix_map_vecMul b',
          Algebra.discr_of_matrix_vecMul, ← NumberField.coe_discr, ← hz]
        simp
  have hn : z ≠ 0 := by
    intro h
    apply Algebra.discr_not_zero_of_basis ℚ b
    simp [he, h]
  have hle : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |z| from Int.add_one_le_of_lt (abs_pos.mpr hn))
  rw [he, map_mul, map_pow, map_intCast, map_intCast, norm_mul, norm_pow,
    Complex.norm_intCast, Complex.norm_intCast]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hle)

def discrBox (rel : List Rational.Code) : ℕ :=
  (((2 * Rational.rootBound rel) ^ 2) ^ rel.length) ^ rel.length

theorem discrBox_primrec : Primrec discrBox :=
  Rational.pow_nat_primrec.comp (Rational.pow_nat_primrec.comp
    (Rational.pow_nat_primrec.comp (Primrec.nat_mul.comp (Primrec.const 2)
      Rational.rootBound_primrec) (Primrec.const 2)) Primrec.list_length) Primrec.list_length

set_option maxHeartbeats 900000 in
theorem discrBox_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel) :
    |(NumberField.discr K : ℝ)| ≤ (discrBox rel : ℝ) := by
  let b := generatorPowerBasis a hgen
  have hb : b.dim = rel.length := hr.1.symm
  have he : Fintype.card (Fin b.dim) = Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card ℚ K ℂ, Module.finrank_eq_card_basis b.basis]
  let e := Fintype.equivOfCardEq he
  have hA : (1 : ℝ) ≤ Rational.rootBound rel := by
    exact_mod_cast (show 1 ≤ Rational.rootBound rel from Nat.succ_pos _)
  have hv (i : Fin b.dim) : ‖e i b.gen‖ ≤ (Rational.rootBound rel : ℝ) :=
    Rational.root_norm hr (e i).toRingHom
  have hB : (1 : ℝ) ≤ (2 * (Rational.rootBound rel : ℝ)) ^ 2 :=
    one_le_pow₀ (by linarith only [hA])
  refine (discr_le_integral_basis b.basis (fun i => ?_)).trans ?_
  · rw [b.basis_eq_pow]
    exact ha.pow _
  rw [Algebra.discr_powerBasis_eq_prod ℚ ℂ b e, norm_prod]
  unfold discrBox
  push_cast
  have hinner (i : Fin b.dim) :
      ‖∏ j ∈ Finset.Ioi i, (e j b.gen - e i b.gen) ^ 2‖ ≤
        ((2 * (Rational.rootBound rel : ℝ)) ^ 2) ^ rel.length := by
    rw [norm_prod]
    have h (j : Fin b.dim) (_ : j ∈ Finset.Ioi i) :
        ‖(e j b.gen - e i b.gen) ^ 2‖ ≤ (2 * (Rational.rootBound rel : ℝ)) ^ 2 := by
      rw [norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hv j) (hv i))
    refine (Finset.prod_le_prod₀ (s := Finset.Ioi i) (fun _ _ => norm_nonneg _) h).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hB ((Finset.card_le_univ _).trans
      (by rw [Fintype.card_fin, hb]))
  refine (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _)
    (fun i _ => hinner i)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hb]

end Q474.Counter
