import Q474.Arithmetic.MultiplierWitness

/-! Tag zero denotes the identically vanishing denominator. Tag one
means that even a tail identity is impossible. Tag two gives the monic
content followed by the terms of an exact quotient. -/
namespace Q474.Arithmetic
open Q474.Decision MonoidAlgebra OAI.NumberTheory.Transcendence.Effective
noncomputable section
variable {K : Type*} [Field K]

def ContentAnswer (F G : List (K × Polynomial K)) (v : ℕ × List (List K × K)) : Prop :=
  (G = [] ∧ v = (0, [])) ∨
    (G ≠ [] ∧
      ((¬ HasMultiplier F G (monicContent G) ∧ v = (1, toSeries [(1,monicContent G)])) ∨
        ∃ L, MultiplierWitness F G (monicContent G) L ∧ v = (2, toSeries ((1,monicContent G) :: L))))

theorem monicContent_degree {G : List (K × Polynomial K)} {H : Subgroup Kˣ}
    {Q : MonoidAlgebra (Polynomial K) H} (hg : Models H.subtype G Q) (h : G ≠ [])
    (hn : ∀ z ∈ G, z.2 ≠ 0) : (monicContent G).natDegree ≤ coefficientNatDegree Q := by
  have hq : Q ≠ 0 := mt (model_zero_iff hg).mp h
  obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr
    (show Q.coeff ≠ 0 from fun h => hq (MonoidAlgebra.coeff_eq_zero.mp h))
  have hd := (dvd_monicContent_iff h hn _).mp (dvd_refl _) _ (hg.2.1 x hx)
  exact (Polynomial.natDegree_le_of_dvd hd (Finsupp.mem_support_iff.mp hx)).trans
    (coeff_natDegree_le Q x)

theorem effective_content_answer :
    Can (ALL (K : Type*) [Field K] [NumberField K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (F G : List (K × Polynomial K)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (_ : ∀ z ∈ G, z.2 ≠ 0)
        (_ : ∃ H : Subgroup Kˣ, UniqueProds H ∧
          ∃ P Q, Models H.subtype F P ∧ Models H.subtype G Q),
      FIND v : ℕ × List (List K × K), ContentAnswer F G v) := by
  eff_intro' K a rel F G hgen ha hr hn hmodels
  eff_cases h : G = []
  · eff
  · eff_use (0,[])
    · eff
    · exact Or.inl ⟨h,rfl⟩
  eff_have : enumerate K
  · eff_apply effective_enumeration K a rel hgen hr <;> eff
  eff_have : getE (monicContent G)
  · eff_apply effective_monicContent K _ <;> eff
  eff_have : getE (scalarTerms (monicContent G) F)
  · unfold scalarTerms
    eff
  eff_obtain v hv := effective_division_answer K a rel (scalarTerms (monicContent G) F)
    G hgen ha hr
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  have hc := (monicContent_monic h hn).ne_zero
  have he : v = none ↔ ¬ HasMultiplier F G (monicContent G) := by
    obtain ⟨H,hH,P,Q,hf,hg⟩ := hmodels
    exact answer_none_iff hf hg hc hv
  eff_cases ht : v = none
  · eff
  · eff_have : getE (toSeries [(1,monicContent G)])
    · eff_apply effective_toSeries K _ <;> eff
    eff_use (1,toSeries [(1,monicContent G)])
    · eff
    · exact Or.inr ⟨h,Or.inl ⟨he.mp ht,rfl⟩⟩
  have hex : ∃ L, MultiplierWitness F G (monicContent G) L := by
    obtain ⟨H,hH,P,Q,hf,hg⟩ := hmodels
    exact bounded_multiplier hf hg (mt (model_zero_iff hg).mp h) hc
      (monicContent_degree hg h hn) (not_not.mp (mt he.mpr ht))
  eff_obtain L hL := effective_multiplier_search K F G (monicContent G) hex
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_have : getE (toSeries ((1,monicContent G) :: L))
  · eff_apply effective_toSeries K _ <;> eff
  eff_use (2,toSeries ((1,monicContent G) :: L))
  · eff
  exact Or.inr ⟨h,Or.inr ⟨L,hL,rfl⟩⟩

end
end Q474.Arithmetic
