import Q474.Arithmetic.ScalarPrime
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! Deciding prescribed multipliers and finding the least usable power. -/
namespace Q474.Arithmetic
open MonoidAlgebra Q474.Decision OAI.NumberTheory.Transcendence.Effective
noncomputable section
variable {K : Type*} [Field K]

theorem prescribed_list_test [CharZero K] {F G : List (K × Polynomial K)} {H : Subgroup Kˣ}
    [UniqueProds H] {P Q : MonoidAlgebra (Polynomial K) H}
    (hf : Models H.subtype F P) (hg : Models H.subtype G Q) (hne : G ≠ [])
    (q : Polynomial K) (hq : q ≠ 0) :
    (∃ n : ℕ, 0 < n ∧ HasMultiplier F G (q ^ n)) ↔
      HasMultiplier F G (q ^ (max 1 (termDegree G))) := by
  classical
  let : NormalizedGCDMonoid (Polynomial K) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid (Polynomial K)
  have hQ := mt (model_zero_iff hg).mp hne
  have hd : (coefficientContent Q).natDegree ≤ termDegree G := by
    obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr
      (show Q.coeff ≠ 0 from fun h => hQ (MonoidAlgebra.coeff_eq_zero.mp h))
    exact (Polynomial.natDegree_le_of_dvd (content_dvd_coeff Q x)
      (Finsupp.mem_support_iff.mp hx)).trans (termDegree_le G _ (hg.2.1 x hx))
  have he (n : ℕ) := scalar_dvd_iff hf hg (pow_ne_zero n hq)
  simp only [he]
  exact prescribed_without_promise P Q hQ q hq _ (max_le_max le_rfl hd)

theorem effective_has_multiplier :
    Can (ALL (K : Type*) [Field K] [NumberField K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (F G : List (K × Polynomial K)) (q : Polynomial K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : q ≠ 0)
        (_ : ∃ H : Subgroup Kˣ, UniqueProds H ∧
          ∃ P Q, Models H.subtype F P ∧ Models H.subtype G Q),
      getE (HasMultiplier F G q)) := by
  eff_intro' K a rel F G q hgen ha hr hq hmodels
  eff_have : getE (scalarTerms q F)
  · unfold scalarTerms
    eff
  eff_obtain v hv := effective_division_answer K a rel (scalarTerms q F) G hgen ha hr
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_via v ≠ none
  · eff
  · obtain ⟨H,hH,P,Q,hf,hg⟩ := hmodels
    apply propext
    rw [Ne, answer_none_iff hf hg hq hv, not_not]

def LeastPower (F G : List (K × Polynomial K)) (q : Polynomial K) (n : ℕ) : Prop :=
  0 < n ∧ HasMultiplier F G (q ^ n) ∧
    ∀ k ∈ List.range n, 0 < k → ¬ HasMultiplier F G (q ^ k)

theorem leastPower_exists {F G : List (K × Polynomial K)} {q : Polynomial K}
    (h : ∃ n : ℕ, 0 < n ∧ HasMultiplier F G (q ^ n)) : ∃ n, LeastPower F G q n := by
  classical
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun _ hk hk' he => Nat.find_min h (List.mem_range.mp hk) ⟨hk',he⟩⟩

def PrescribedAnswer (F G : List (K × Polynomial K)) (q : Polynomial K) (n : ℕ) : Prop :=
  (n = 0 ∧ ¬∃ k : ℕ, 0 < k ∧ HasMultiplier F G (q ^ k)) ∨ LeastPower F G q n

theorem effective_prescribed_answer :
    Can (ALL (K : Type*) [Field K] [NumberField K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (F G : List (K × Polynomial K)) (q : Polynomial K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : q ≠ 0) (_ : G ≠ [])
        (_ : ∃ H : Subgroup Kˣ, UniqueProds H ∧
          ∃ P Q, Models H.subtype F P ∧ Models H.subtype G Q),
      FIND n : ℕ, PrescribedAnswer F G q n) := by
  eff_intro' K a rel F G q hgen ha hr hq hne hmodels
  eff_have : enumerate K
  · eff_apply effective_enumeration K a rel hgen hr <;> eff
  eff_have : INPUT n : ℕ, getE (HasMultiplier F G (q ^ n))
  · eff_intro n
    eff_apply effective_has_multiplier K a rel F G (q ^ n) hgen ha hr (pow_ne_zero n hq)
      hmodels <;> eff
  eff_have : getE (termDegree G)
  · eff_apply effective_termDegree K _ <;> eff
  have he : (∃ n : ℕ, 0 < n ∧ HasMultiplier F G (q ^ n)) ↔
      HasMultiplier F G (q ^ (max 1 (termDegree G))) := by
    obtain ⟨H,hH,P,Q,hf,hg⟩ := hmodels
    exact prescribed_list_test hf hg hne q hq
  eff_cases h : HasMultiplier F G (q ^ (max 1 (termDegree G)))
  · eff
  · eff_obtain n hn : FIND n : ℕ, LeastPower F G q n
    · eff_search
      · exact leastPower_exists (he.mpr h)
      · eff
      · eff_intro n
        eff_apply can_semi_of_decide
        unfold LeastPower
        eff
    eff_use n
    · eff
    · exact Or.inr hn
  eff_use 0
  · eff
  · exact Or.inl ⟨rfl,mt he.mp h⟩

end
end Q474.Arithmetic
