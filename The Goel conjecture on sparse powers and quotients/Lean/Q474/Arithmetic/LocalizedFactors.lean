import Q474.Arithmetic.FactorList
import Q474.Arithmetic.ClearPrime

/-! Computing prime factors after inverting one element. The output
retains representatives in the original polynomial ring, so equality
of prime classes can still be tested there. -/
namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section
variable {R S ι K : Type} [CommRing R] [CommRing S] [Field K]

def LocalFactorList (f : R →+* S) (t : R) (x : S) (l : List R) : Prop :=
  Associated (f l.prod) x ∧ ∀ p ∈ l, Prime p ∧ ¬ p ∣ t ∧ Prime (f p)

theorem drop_inverted (f : R →+* S) (t : R) (ht : IsUnit (f t)) (l : List R) :
    Associated (f (l.filter fun p => decide (¬ p ∣ t)).prod) (f l.prod) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases he : p ∣ t
    · have hu : IsUnit (f p) := isUnit_of_dvd_one ((map_dvd f he).trans ht.dvd)
      simp only [List.filter_cons,he,not_true_eq_false,decide_false,Bool.false_eq_true,
        if_false,List.prod_cons,map_mul]
      exact ih.trans (associated_unit_mul_right _ _ hu)
    · simp only [List.filter_cons,he,not_false_eq_true,decide_true,if_true,List.prod_cons,map_mul]
      exact ih.mul_left (f p)

theorem localized_factors [IsDomain S] (f : MvPolynomial ι K →+* S) (t : MvPolynomial ι K)
    (hf : Function.Injective f) (ht : IsUnit (f t))
    (hden : ∀ x : S, ∃ (d : ℕ) (p : MvPolynomial ι K), x * f t ^ d = f p)
    {x : S} {d : ℕ} {p : MvPolynomial ι K} (he : x * f t ^ d = f p)
    {l : List (MvPolynomial ι K)} (hl : FactorList p l) :
    LocalFactorList f t x (l.filter fun q => decide (¬ q ∣ t)) := by
  constructor
  · apply (drop_inverted f t ht l).trans
    have h : Associated (f l.prod) (f p) :=
      associated_of_dvd_dvd (map_dvd f hl.1.dvd) (map_dvd f hl.1.dvd')
    rw [← he] at h
    exact h.trans (associated_mul_unit_left _ _ (ht.pow d))
  · intro q hq
    obtain ⟨hu,hn⟩ := List.mem_filter.mp hq
    have hn' := of_decide_eq_true hn
    exact ⟨hl.2 q hu,hn',clear_prime f t hf hden ht (hl.2 q hu) hn'⟩

theorem effective_localized_factors :
    Can (ALL (ι K S : Type) [Field K] [NumberField K] [CommRing S] [IsDomain S]
      [ERep ι] [ERep K] [ERep S],
      finData ι ⟶ₑ enumField K ⟶ₑ ringOps S ⟶ₑ decEqE S ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (f : MvPolynomial ι K →+* S)
        (t : MvPolynomial ι K) (x : S),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (_ : Function.Injective f) (_ : IsUnit (f t))
        (_ : ∀ y : S, ∃ (d : ℕ) (p : MvPolynomial ι K), y * f t ^ d = f p)
        (_ : x ≠ 0),
      FIND l : List (MvPolynomial ι K), LocalFactorList f t x l) := by
  eff_intro' ι K S a rel f t x hgen ha hr hf ht hden hx
  eff_obtain u hu : FIND u : ℕ × MvPolynomial ι K, x * f t ^ u.1 = f u.2
  · eff_search
    · obtain ⟨d,p,hp⟩ := hden x
      exact ⟨(d,p),hp⟩
    · eff_change enumerate (ℕ × AddMonoidAlgebra K (ι →₀ ℕ))
      eff
    · eff_intro u
      eff_apply can_semi_of_decide
      eff
  have hp : u.2 ≠ 0 := by
    intro he
    rw [he,map_zero] at hu
    exact mul_ne_zero hx (ht.pow u.1).ne_zero hu
  eff_obtain l hl := effective_factorList ι K a rel u.2 hgen ha hr hp
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_have : INPUT p : MvPolynomial ι K, getE (p ∣ t)
  · eff_intro p
    eff_apply effective_mv_dvd ι K p t <;> eff
  eff_use l.filter fun q => decide (¬ q ∣ t)
  · eff
  exact localized_factors f t hf ht hden hu hl

end
end Q474.Arithmetic
