import Q474.Arithmetic.SupportBox
import Q474.Arithmetic.FactorBox

/-! A uniform finite list meeting every associate class of divisors
of any nonzero input multivariate polynomial over the coded field. -/
namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section

variable {ι K : Type*} [Field K]

def DivisorCover (p : MvPolynomial ι K) (v : Finset (MvPolynomial ι K)) : Prop :=
  ∀ g, g ∣ p → ∃ z ∈ v, Associated g z

theorem divisorBox_covers (s : List ι) (hs : ∀ i, i ∈ s)
    (p : MvPolynomial ι K) (hp : p ≠ 0) (xs : List K)
    (hx : ∀ g h : Polynomial K, kronecker K (p.totalDegree+1) s p = g * h →
      h.Monic → ∀ n, g.coeff n ∈ xs) :
    DivisorCover p (divisorBox s p.totalDegree xs) := by
  rintro g ⟨h,he⟩
  let φ := kronecker K (p.totalDegree+1) s
  have hh : h ≠ 0 := right_ne_zero_of_mul (he ▸ hp : g * h ≠ 0)
  have hd : h.totalDegree ≤ p.totalDegree :=
    MvPolynomial.totalDegree_le_of_dvd_of_isDomain ⟨g,he.trans (mul_comm _ _)⟩ hp
  let c := (φ h).leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
    (kronecker_ne s hs (Nat.lt_succ_of_le hd) hh)
  let G := g * MvPolynomial.C c
  let H := h * MvPolynomial.C c⁻¹
  have hprod : p = G * H := by
    unfold G H
    rw [mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ hc,map_one,mul_one]
    exact he
  have hm : (φ H).Monic := by
    change (φ H).leadingCoeff = 1
    unfold H φ
    rw [map_mul,kronecker_C,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C]
    exact mul_inv_cancel₀ hc
  have hb : G.totalDegree ≤ p.totalDegree :=
    MvPolynomial.totalDegree_le_of_dvd_of_isDomain ⟨H,hprod⟩ hp
  refine ⟨G,mem_divisorBox s hs _ xs G hb ?_,?_⟩
  · intro u hu
    rw [← kronecker_coeff s hs (Nat.lt_succ_of_le hb) hu]
    exact hx (φ G) (φ H) ((congrArg φ hprod).trans (map_mul φ G H)) hm _
  · obtain ⟨z,hz⟩ := (isUnit_iff_ne_zero.mpr hc).map (MvPolynomial.C (σ := ι))
    exact ⟨z,by rw [hz]⟩

theorem effective_divisor_cover :
    Can (ALL (ι : Type*) (K : Type*) [Field K] [NumberField K] [ERep ι] [ERep K],
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (s : List ι) (p : MvPolynomial ι K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (_ : ∀ i, i ∈ s) (_ : p ≠ 0),
      FIND v : Finset (MvPolynomial ι K), DivisorCover p v) := by
  eff_intro' ι K a rel s p hgen ha hr hs hp
  eff_have : getE (kronecker K (p.totalDegree+1) s p)
  · eff_apply effective_kronecker ι K _ _ _ <;> eff
  eff_obtain xs hx := effective_factorAlphabet K a rel (kronecker K (p.totalDegree+1) s p)
    hgen ha hr (kronecker_ne s hs (Nat.lt_succ_self _) hp)
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use divisorBox s p.totalDegree xs
  · eff_apply effective_divisorBox ι K _ _ _ <;> eff
  exact divisorBox_covers s hs p hp xs hx

end
end Q474.Arithmetic
