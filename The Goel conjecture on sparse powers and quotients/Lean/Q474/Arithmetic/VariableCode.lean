import Q474.Arithmetic.PowerTail
import Q474.Arithmetic.StackEnum
import Q474.Arithmetic.StackSeries
import Q474.Arithmetic.EffectiveTrial
import OAI.NumberTheory.Transcendence.Eff.Algebraic

namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem effective_integral_generator [EnumQbar] :
    Can (ALL K : IntermediateField ℚ ℂ, nfData K ⟶ₑ
      FIND a : K, IntermediateField.adjoin ℚ ({a} : Set K) = ⊤ ∧ IsIntegral ℤ a) := by
  eff_intro K hK
  have : NumberField K := (can_nfData_iff K).mp hK.can
  eff_obtain z hz := can_nf_primitive K
  · eff
  have hex : ∃ w : ℤ × Polynomial ℤ, w.1 ≠ 0 ∧ w.2.Monic ∧
      Polynomial.aeval (w.1 • z) w.2 = 0 := by
    obtain ⟨r,hr,p,hp,he⟩ :=
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
        (IsIntegral.of_finite ℚ z).isAlgebraic).exists_integral_multiple
    exact ⟨(r,p),hr,hp,he⟩
  eff_obtain w hw := can_search _ _ hex
  · eff
  · eff_intro w
    eff_apply can_semi_of_decide
    eff
  eff_use (w.1 • z)
  · eff
  refine ⟨top_unique ?_, w.2, hw.2.1, hw.2.2⟩
  rw [← hz, IntermediateField.adjoin_simple_le_iff]
  let T := IntermediateField.adjoin ℚ ({w.1 • z} : Set K)
  have hm : w.1 • z ∈ T :=
    IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hn := (map_ne_zero_iff (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)).mpr hw.1
  have hn' := (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr hn
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ ℚ K] at hm
  simpa only [inv_mul_cancel_left₀ hn'] using
    T.mul_mem (T.inv_mem (T.algebraMap_mem (algebraMap ℤ ℚ w.1))) hm

theorem effective_generator_relation [EnumQbar] :
    Can (ALL K : IntermediateField ℚ ℂ, nfData K ⟶ₑ INPUT a : K,
      FIND rel : List Rational.Code, Rational.Relation a rel) := by
  eff_intro K hK a
  have : NumberField K := (can_nfData_iff K).mp hK.can
  eff_search
  · exact Rational.relation_exists a (IsIntegral.of_finite ℚ a)
  · eff
  · eff_intro rel
    eff_apply can_semi_of_decide
    eff_have : getE (Rational.eval a rel)
    · eff_apply effective_rational_eval K a rel <;> eff
    unfold Rational.Relation
    eff

theorem effective_generator_code :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel),
      INPUT x : K, FIND p : Code, Represents a p x) := by
  eff_intro' K a rel hgen hr x
  have hex : ∃ q : List Rational.Code, Rational.eval a q = x := by
    obtain ⟨p,hp⟩ := coverage a hgen x
    obtain ⟨q,hq⟩ := Rational.rowOK_exists hr hgen hp
    exact ⟨q, ((Rational.rowOK_iff hr hp q).mp hq).symm⟩
  eff_obtain q hq := can_search _ _ hex
  · eff
  · eff_intro q
    eff_apply can_semi_of_decide
    eff_have : getE (Rational.eval a q)
    · eff_apply effective_rational_eval K a q <;> eff
    eff
  eff_use polynomialCode q
  · eff_apply effective_polynomialCode q
    eff
  rw [← hq]
  exact polynomialCode_correct a q

set_option maxHeartbeats 1600000 in
theorem effective_variable_code [EnumQbar] :
    Can (ALL K : IntermediateField ℚ ℂ, nfData K ⟶ₑ INPUT terms : List (List K × K),
      FIND input : PisotInput, ∃ a : K, IntermediateField.adjoin ℚ ({a} : Set K) = ⊤ ∧
        IsIntegral ℤ a ∧ Rational.Relation a input.1 ∧
        SeriesRepresents a input.2.2 terms ∧ input.2.1 = 1) := by
  eff_intro K hK terms
  have : NumberField K := (can_nfData_iff K).mp hK.can
  eff_obtain a ha := effective_integral_generator K
  · eff
  eff_obtain rel hr := effective_generator_relation K a
  · eff
  · eff
  eff_obtain ps hp := can_list_choose (List K × K) (List Code × Code)
    (fun x p => List.Forall₂ (Represents a) p.1 x.1 ∧ Represents a p.2 x.2) terms
  · eff
  · eff_intro x _
    eff_obtain qs hq := can_list_choose K Code (fun y q => Represents a q y) x.1
    · eff
    · eff_intro y _
      eff_apply effective_generator_code K a rel ha.1 hr y <;> eff
    eff_obtain p h := effective_generator_code K a rel ha.1 hr x.2
    · eff
    · eff
    · eff
    · eff
    · eff
    eff_use (qs,p)
    · eff
    exact ⟨reverse_forall₂ hq,h⟩
  eff_use (rel,1,ps)
  · eff
  exact ⟨a,ha.1,ha.2,hr,reverse_forall₂ hp,rfl⟩

end
end Q474.Arithmetic.StackField
