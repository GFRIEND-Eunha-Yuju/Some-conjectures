import Q474.Arithmetic.EffectiveDvd
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Radix substitution is faithful on the support of every divisor
of the input. Repeated entries in the variable list are harmless. -/
namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Effective
noncomputable section

variable {ι K : Type*} [Field K]

def exponentIndex (b : ℕ) (u : ι →₀ ℕ) : List ι → ℕ
  | [] => 0
  | i :: s => u i + b * exponentIndex b u s

theorem exponentIndex_inj (b : ℕ) (s : List ι) (hs : ∀ i, i ∈ s)
    {u v : ι →₀ ℕ} (hu : ∀ i, u i < b) (hv : ∀ i, v i < b)
    (he : exponentIndex b u s = exponentIndex b v s) : u = v := by
  have aux (l : List ι) (h : exponentIndex b u l = exponentIndex b v l) :
      ∀ i ∈ l, u i = v i := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [exponentIndex,exponentIndex] at h
      have hh := congrArg (fun n => n % b) h
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hu i),Nat.mod_eq_of_lt (hv i)] at hh
      rw [hh] at h
      have ht := Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt (hu i))
        (Nat.add_left_cancel h)
      exact List.forall_mem_cons.mpr ⟨hh,ih ht⟩
  exact Finsupp.ext fun i => aux s he i (hs i)

def exponentHom (b : ℕ) (s : List ι) : (ι →₀ ℕ) →+ ℕ where
  toFun u := exponentIndex b u s
  map_zero' := by induction s <;> simp_all [exponentIndex]
  map_add' := by
    intro u v
    induction s with
    | nil => simp [exponentIndex]
    | cons i s ih =>
      simp only [exponentIndex,Finsupp.add_apply,ih,mul_add]
      omega

def kronecker (K : Type*) [Field K] (b : ℕ) (s : List ι) :
    MvPolynomial ι K →+* Polynomial K :=
  (Polynomial.toFinsuppIso K).symm.toRingHom.comp
    (AddMonoidAlgebra.mapDomainRingHom K (exponentHom b s))

theorem kronecker_monomial (b : ℕ) (s : List ι) (u : ι →₀ ℕ) (c : K) :
    kronecker K b s (MvPolynomial.monomial u c) = Polynomial.monomial (exponentIndex b u s) c := by
  apply Polynomial.toFinsupp_injective
  rw [Polynomial.toFinsupp_monomial]
  exact AddMonoidAlgebra.mapDomain_single

theorem kronecker_C (b : ℕ) (s : List ι) (c : K) :
    kronecker K b s (MvPolynomial.C c) = Polynomial.C c := by
  rw [MvPolynomial.C_apply,kronecker_monomial,show exponentIndex b (0 : ι →₀ ℕ) s = 0 from
    map_zero (exponentHom b s)]
  rfl

theorem kronecker_sum (b : ℕ) (s : List ι) (p : MvPolynomial ι K) :
    kronecker K b s p =
      ∑ u ∈ p.support, Polynomial.monomial (exponentIndex b u s) (p.coeff u) := by
  calc
    _ = kronecker K b s (∑ u ∈ p.support, MvPolynomial.monomial u (p.coeff u)) :=
      congrArg _ (MvPolynomial.as_sum p)
    _ = _ := by simp only [map_sum,kronecker_monomial]

theorem kronecker_coeff (s : List ι) (hs : ∀ i, i ∈ s)
    {b : ℕ} {p : MvPolynomial ι K} (hb : p.totalDegree < b) {u : ι →₀ ℕ} (hu : u ∈ p.support) :
    (kronecker K b s p).coeff (exponentIndex b u s) = p.coeff u := by
  have hlt (v : ι →₀ ℕ) (hv : v ∈ p.support) (i : ι) : v i < b :=
    ((MvPolynomial.monomial_le_degreeOf i hv).trans (p.degreeOf_le_totalDegree i)).trans_lt hb
  rw [kronecker_sum,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem u hu]
  · exact Polynomial.coeff_monomial_same _ _
  · intro v hv hne
    rw [Polynomial.coeff_monomial,if_neg]
    exact fun h => hne (exponentIndex_inj b s hs (hlt v hv) (hlt u hu) h)

theorem kronecker_ne (s : List ι) (hs : ∀ i, i ∈ s) {p : MvPolynomial ι K}
    {b : ℕ} (hb : p.totalDegree < b) (hp : p ≠ 0) : kronecker K b s p ≠ 0 := by
  obtain ⟨u,hu⟩ := MvPolynomial.support_nonempty.mpr hp
  intro he
  have h := kronecker_coeff s hs hb hu
  rw [he,Polynomial.coeff_zero] at h
  exact (MvPolynomial.mem_support_iff.mp hu) h.symm

theorem effective_exponentIndex :
    Can (ALL (ι : Type*) [ERep ι], decEqE ι ⟶ₑ
      INPUT (b : ℕ) (u : ι →₀ ℕ) (s : List ι), getE (exponentIndex b u s)) := by
  eff_intro' ι b u
  eff_list_induction i s ih <;> rw [exponentIndex] <;> eff

theorem effective_kronecker :
    Can (ALL (ι K : Type*) [Field K] [ERep ι] [ERep K],
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (b : ℕ) (s : List ι) (p : MvPolynomial ι K), getE (kronecker K b s p)) := by
  eff_intro' ι K b s p
  eff_have : INPUT u : ι →₀ ℕ, getE (exponentIndex b u s)
  · eff_intro u
    eff_apply effective_exponentIndex ι _ _ _ <;> eff
  rw [kronecker_sum]
  eff

end
end Q474.Arithmetic
