import Q474.Counter.DiscrBox
import Q474.Counter.FamilyDen
import OAI.NumberTheory.Vojta.Statements

/-! Normalized discriminant and total bad prime weight from field codes.
An extra positive integer P allows one to include other prescribed primes. -/

open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence.Arith
open Q474.Decision Q474.Decision.FieldCode
open scoped Classical NumberField

namespace Q474.Counter

def discrBudget (rel : List Rational.Code) := rel.length * (2 * (2 * Rational.rootBound rel))

theorem discrBudget_primrec : Primrec discrBudget :=
  Primrec.nat_mul.comp Primrec.list_length (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.nat_mul.comp (Primrec.const 2) Rational.rootBound_primrec))

noncomputable def familyWidth (z : (List Rational.Code × List FieldCode.Code) × ℕ) : Part ℕ :=
  (familyDen z.1).map fun D => D + z.2 + discrBudget z.1.1

theorem familyWidth_partrec : Partrec familyWidth := by
  have h : Primrec (fun z : ((List Rational.Code × List FieldCode.Code) × ℕ) × ℕ =>
      z.2 + z.1.2 + discrBudget z.1.1.1) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
      (discrBudget_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  exact (familyDen_partrec.comp Computable.fst).map (Computable₂.mk h.to_comp)

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {a : K} {rel : List Rational.Code} {ps : List FieldCode.Code} {xs : List K}

theorem discrBudget_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel) (e : K ≃+* L) :
    normalizedLogDiscriminant L ≤ (discrBudget rel : ℝ) := by
  let f : K ≃ₗ[ℚ] L := { e.toAddEquiv with
    map_smul' := fun q x => by simp [Algebra.smul_def] }
  have hn : Module.finrank ℚ K = rel.length := by
    rw [Module.finrank_eq_card_basis (generatorBasis a hgen), Fintype.card_fin,hr.1]
  have hp : (0 : ℝ) < rel.length := by rw [← hn]; exact_mod_cast Module.finrank_pos
  have hd := Real.log_le_log (abs_pos.mpr
    (show (NumberField.discr K : ℝ) ≠ 0 by exact_mod_cast NumberField.discr_ne_zero K))
    (discrBox_correct hgen ha hr)
  have hA : (0 : ℝ) < Rational.rootBound rel := by
    exact_mod_cast (show 0 < Rational.rootBound rel from Nat.succ_pos _)
  have hl : Real.log (2 * (Rational.rootBound rel : ℝ)) ≤ 2 * (Rational.rootBound rel : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  rw [normalizedLogDiscriminant, ← NumberField.discr_eq_discr_of_ringEquiv K e,
    ← f.finrank_eq, hn, div_le_iff₀ hp, mul_comm, discrBudget]
  simp only [discrBox, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hd ⊢
  exact hd.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by norm_num)) hp.le) hp.le)

theorem familyWidth_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (hx : List.Forall₂ (Represents a) ps xs) (e : K ≃+* L) (P : ℕ) (hP : 0 < P) :
    ∃ W, familyWidth ((rel,ps),P) = Part.some W ∧
    ∃ T : Finset (FinPlace L), (∑ v ∈ T, primeWeight v) + normalizedLogDiscriminant L ≤ W ∧
      (∀ v : FinPlace L, v.resPrime.val ∣ P → v ∈ T) ∧
      ∀ v : FinPlace L, v ∉ T → ∀ x ∈ xs,
        v.abv (e x) ≤ 1 ∧ (x ≠ 0 → v.abv (e x) = 1) := by
  obtain ⟨D,hD,hd,hu⟩ := familyDen_correct hgen ha hr hx e.toRingHom
  have hdp := Nat.mul_pos hd hP
  refine ⟨D + P + discrBudget rel, by simp only [familyWidth,hD,Part.map_some],
    indexPlaces ∅ (D * P) hdp, ?_, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_add]
    refine add_le_add ((index_weight_outside _ _ hdp).trans ?_) (discrBudget_correct hgen ha hr e)
    have hd' : (0 : ℝ) < D := by exact_mod_cast hd
    have hp' : (0 : ℝ) < P := by exact_mod_cast hP
    rw [Nat.cast_mul, Real.log_mul hd'.ne' hp'.ne']
    exact add_le_add ((Real.log_le_sub_one_of_pos hd').trans (sub_le_self _ zero_le_one))
      ((Real.log_le_sub_one_of_pos hp').trans (sub_le_self _ zero_le_one))
  · intro v hv
    exact (mem_indexPlaces_iff_dvd _ _ _ _).mpr ⟨dvd_mul_of_dvd_right hv _, by simp⟩
  · intro v hv
    apply hu
    by_contra hn
    have h := (mem_indexPlaces_iff_dvd ∅ D hd v).mp
      ((mem_indexPlaces ∅ D hd v).mpr ⟨hn,by simp⟩)
    exact hv ((mem_indexPlaces_iff_dvd _ _ _ _).mpr ⟨dvd_mul_of_dvd_left h.1 _, by simp⟩)

end Q474.Counter
