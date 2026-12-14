import Q472.Arithmetic.Entries
import Q472.Arithmetic.GrowthBound

/-! A natural root cutoff computed exclusively from the integer table and
the supplied degree bound. No complex embedding is used at run time. -/

namespace Q472.Univariate.EffectiveRoots

open Q472.Arithmetic

def bound (L d : ℕ) : ℕ :=
  ((L + 1) + d * (L + 1)) * (L + 1)

variable {K : Type*} [Field K] [NumberField K]

/-- Apply the growth test to a singleton family, using the same polynomial
for both arguments. The certificate bounds coefficients and reciprocals. -/
theorem root_le_of_cross (σ : K →+* ℂ) (p : Polynomial K) (hp : p ≠ 0)
    {L d : ℕ} (h : SafeTail.Cross σ L d p)
    {n : ℕ} (hn : p.eval (n : K) = 0) : n ≤ bound L d := by
  let family : Unit → Unit → Polynomial K := fun _ _ => p
  have hg : Tail.growth σ family family ≤ bound L d :=
    GrowthBound.growth_le σ family family (B := L + 1) (d := d)
      (Nat.succ_pos L) (fun _ _ => h.degree)
      (fun _ _ k => Certificates.norm_le (h.value k))
      (fun _ _ k => Certificates.norm_le (h.inverse k))
      (fun _ _ k => Certificates.norm_le (h.inverse k))
  by_contra! hgt
  have hcut : Q472.Linear.Growth.cutoff (p.map σ) (p.map σ) < (n : ℝ) :=
    (Tail.growth_le σ family family () ()).trans_lt
      (Nat.cast_lt.mpr (hg.trans_lt hgt))
  have heval : (p.map σ).eval (n : ℂ) = 0 := by
    rw [← map_natCast σ n, Polynomial.eval_map_apply, hn, map_zero]
  rcases Q472.Linear.Growth.constant_or_large (p.map σ) (p.map σ) n hcut with
    hconst | hlarge
  · rw [hconst, Polynomial.eval_C] at heval
    rw [heval, map_zero] at hconst
    have hlead : (p.map σ).coeff p.natDegree = 0 := by
      rw [hconst, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map] at hlead
    exact (Polynomial.leadingCoeff_ne_zero.mpr hp)
      (σ.injective (hlead.trans (map_zero σ).symm))
  · rw [heval, norm_zero] at hlarge
    exact (not_lt_of_ge (zero_le_one.trans (le_max_left _ _))) hlarge

/-- For the root test the table only needs to cover the coefficients.
The supplied list of automorphisms can be arbitrary, including empty. -/
theorem natRoot_le_bound [DecidableEq K] (σ : K →+* ℂ) (p : Polynomial K)
    (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree ≤ d)
    (xs : List K) (hc : ∀ k ≤ d, p.coeff k ∈ xs) (autos : List (K →ₐ[ℚ] K))
    {n : ℕ} (hn : p.eval (n : K) = 0) :
    n ≤ bound (Catalog.limit (Entries.table autos xs)) d :=
  root_le_of_cross σ p hp (Entries.cross_cert (autos := autos) σ hd hc) hn

end Q472.Univariate.EffectiveRoots
