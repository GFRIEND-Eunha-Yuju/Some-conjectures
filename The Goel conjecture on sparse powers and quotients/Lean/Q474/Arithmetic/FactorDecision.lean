import Q474.Arithmetic.FactorCandidates
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! A single cover tests primality simultaneously for all divisors.
The only tests on individual candidates are divisibility tests. -/
namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
variable {ι K : Type*} [Field K]

theorem field_unique_factorization (K : Type*) [Field K] : UniqueFactorizationMonoid K := by
  refine UniqueFactorizationMonoid.of_exists_prime_factors fun a ha => ⟨0,by simp,?_⟩
  obtain ⟨u,hu⟩ := isUnit_iff_ne_zero.mpr ha
  exact ⟨u,by simpa using hu⟩

theorem divisor_irreducible_iff {p : MvPolynomial ι K} {v : Finset (MvPolynomial ι K)}
    (hv : DivisorCover p v) {g : MvPolynomial ι K} (hd : g ∣ p) (hg : g ≠ 0) :
    Irreducible g ↔ (¬ g ∣ 1) ∧ ∀ z ∈ v, z ∣ g → z ∣ 1 ∨ g ∣ z := by
  constructor
  · intro hi
    refine ⟨fun h => hi.not_isUnit (isUnit_of_dvd_one h),fun z _ h => ?_⟩
    exact (hi.dvd_iff.mp h).imp (fun h => h.dvd) (fun h => h.dvd)
  · rintro ⟨hnu,ht⟩
    refine ⟨fun h => hnu h.dvd,?_⟩
    intro x y he
    have hx : x ∣ g := ⟨y,he⟩
    obtain ⟨z,hz,hxz⟩ := hv x (hx.trans hd)
    rcases ht z hz (hxz.dvd'.trans hx) with hu | hu
    · exact Or.inl (isUnit_of_dvd_one (hxz.dvd.trans hu))
    · obtain ⟨w,hw⟩ := hu.trans hxz.dvd'
      have hxn : x ≠ 0 := left_ne_zero_of_mul (he ▸ hg : x * y ≠ 0)
      right
      apply isUnit_of_dvd_one
      refine ⟨w,mul_left_cancel₀ hxn ?_⟩
      rw [mul_one,← mul_assoc,← he]
      exact hw

theorem mv_irreducible_iff_prime (p : MvPolynomial ι K) : Irreducible p ↔ Prime p := by
  letI := field_unique_factorization K
  exact UniqueFactorizationMonoid.irreducible_iff_prime

theorem effective_mv_dvd :
    Can (ALL (ι : Type*) (K : Type*) [Field K] [ERep ι] [ERep K],
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (g p : MvPolynomial ι K), getE (g ∣ p)) := by
  eff_intro' ι K g p
  rw [← Ideal.mem_span_singleton,
    show ({g} : Set (MvPolynomial ι K)) = {x | x ∈ [g]} by ext; simp]
  eff_apply Relations.mem_mvPoly <;> eff

theorem effective_mv_irreducible :
    Can (ALL (ι : Type*) (K : Type*) [Field K] [NumberField K] [ERep ι] [ERep K],
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (s : List ι) (p : MvPolynomial ι K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : ∀ i, i ∈ s),
      getE (Irreducible p)) := by
  eff_intro' ι K a rel s p hgen ha hr hs
  eff_cases h : p = 0
  · eff
  · eff_false
    exact fun hi => hi.ne_zero h
  eff_obtain v hv := effective_divisor_cover ι K a rel s p hgen ha hr hs h
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_have : INPUT x y : MvPolynomial ι K, getE (x ∣ y)
  · eff_intro x y
    eff_apply effective_mv_dvd ι K x y <;> eff
  rw [divisor_irreducible_iff hv (dvd_refl p) h]
  eff

end Q474.Arithmetic
