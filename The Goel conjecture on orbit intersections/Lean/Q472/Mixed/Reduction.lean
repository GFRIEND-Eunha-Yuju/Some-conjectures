import Q472.Mixed.IntegralRay
import Q472.Mixed.Denominator
import Q472.Mixed.Step
import Q472.Mixed.Recovery
import Q472.Mixed.Degree

/-!
Finite search on a progression where the curve identity holds (§4).
The polynomial certificates are just the readout and one coordinate
before and after applying the step map. A finite quotient tracks the
numerator of the readout modulo its fixed denominator.
-/

namespace Q472.Mixed.Reduction

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- With N states, test 2N starting positions and return
lengths at most N. Length zero includes every isolated initial hit. -/
def test (state : ℕ → S) (x : ℕ → ℚ) (num : ℕ → ℤ) (D : ℤ) : Bool :=
  (List.range (2 * Fintype.card S)).any fun s =>
    (List.range (Fintype.card S + 1)).any fun p =>
      decide (state (s + p) = state s ∧ D ∣ num s ∧
        (0 ≤ x s ∨ 0 ≤ x (s + (p + p)) ∨ x (s + (p + p)) < x (s + (p + p) * 2)))

omit [Fintype S] [DecidableEq S] in
private theorem on_ray (state : ℕ → S) (step : S → S)
    (hstep : ∀ n, state (n + 1) = step (state n))
    (x : ℕ → ℚ) (num : ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hnum : ∀ n, x n * (D : ℚ) = (num n : ℚ))
    (hmod : ∀ i j, state i = state j → D ∣ num i - num j)
    {a b : ℚ} (hx : ∀ n, x (n + 1) = a * x n + b)
    (s p : ℕ) (he : state (s + p) = state s) :
    (∃ k, 0 ≤ x (s + (p + p) * k) ∧ D ∣ num (s + (p + p) * k)) ↔
      D ∣ num s ∧ (0 ≤ x s ∨ 0 ≤ x (s + (p + p)) ∨
        x (s + (p + p)) < x (s + (p + p) * 2)) := by
  have hshift (n : ℕ) : state (s + n + p) = state (s + n) := by
    induction n with
    | zero => exact he
    | succ n ih =>
      rw [show s + n.succ + p = s + n + p + 1 by omega,
        show s + n.succ = s + n + 1 by omega, hstep (s + n + p), hstep (s + n), ih]
  have hsame (k : ℕ) : state (s + (p + p) * k) = state s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show s + (p + p) * k.succ = s + ((p + p) * k + p) + p by
        rw [Nat.mul_succ]; omega, hshift, ← Nat.add_assoc s, hshift, ih]
  have hdvd (k : ℕ) : D ∣ num (s + (p + p) * k) ↔ D ∣ num s := by
    constructor
    · intro h
      simpa only [sub_add_cancel] using dvd_add (hmod _ _ (hsame k).symm) h
    · intro h
      simpa only [sub_add_cancel] using dvd_add (hmod _ _ (hsame k)) h
  have htest (h : D ∣ num s) := IntegralRay.sampled_test hx s p
    (fun k => (Denominator.integral_iff_dvd hD (hnum _)).mpr ((hdvd k).mpr h))
  constructor
  · rintro ⟨k, hk, h⟩
    have h₀ := (hdvd k).mp h
    exact ⟨h₀, (htest h₀).mp ⟨k, hk⟩⟩
  · rintro ⟨h, hs⟩
    obtain ⟨k, hk⟩ := (htest h).mpr hs
    exact ⟨k, hk, (hdvd k).mpr h⟩

theorem test_iff (state : ℕ → S) (step : S → S)
    (hstep : ∀ n, state (n + 1) = step (state n))
    (x : ℕ → ℚ) (num : ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hnum : ∀ n, x n * (D : ℚ) = (num n : ℚ))
    (hmod : ∀ i j, state i = state j → D ∣ num i - num j)
    {a b : ℚ} (hx : ∀ n, x (n + 1) = a * x n + b) :
    test state x num D = true ↔ ∃ n, 0 ≤ x n ∧ D ∣ num n := by
  simp only [test, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨s, _, p, _, he, h⟩
    obtain ⟨k, hk⟩ := (on_ray state step hstep x num D hD hnum hmod hx s p he).mpr h
    exact ⟨s + (p + p) * k, hk⟩
  · rintro ⟨n, hn, hdiv⟩
    obtain ⟨b₀, p, hp, hb, hperiod⟩ := Denominator.state_period state step hstep
    by_cases hsmall : n < b₀
    · exact ⟨n, by omega, 0, by omega, rfl, hdiv, Or.inl hn⟩
    have hmodlt := Nat.mod_lt (n - b₀) (show 0 < p + p by omega)
    have he := hperiod (b₀ + (n - b₀) % (p + p)) (by omega)
    refine ⟨b₀ + (n - b₀) % (p + p), by omega, p, by omega, he, ?_⟩
    apply (on_ray state step hstep x num D hD hnum hmod hx _ p he).mp
    refine ⟨(n - b₀) / (p + p), ?_⟩
    rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le (by omega : b₀ ≤ n)]
    exact ⟨hn, hdiv⟩

/-- Decision of a whole progression. The readout, maximal coordinate,
step polynomials and finite-state certificate are supplied by the orbit
reduction. The search uses none of the polynomial coefficients. -/
theorem mixed_hit_iff {V : Type*} (f : V → V) (y : V) (b d : ℕ)
    (P : ℚ → V) (read coord : V → ℚ) (hread : ∀ t, read (P t) = t)
    (hcurve : ∀ k : ℕ, P (read (f^[b + d * k] y)) = f^[b + d * k] y)
    (hinf : Set.Infinite (Set.range (fun k : ℕ => f^[b + d * k] y)))
    (p R q : Polynomial ℚ) (hp : 0 < p.natDegree) (hq : q.natDegree ≤ p.natDegree)
    (hpval : ∀ t, p.eval t = coord (P t))
    (hRval : ∀ t, R.eval t = read (f^[d] (P t)))
    (hqval : ∀ t, q.eval t = coord (f^[d] (P t)))
    (state : ℕ → S) (step : S → S) (hstep : ∀ n, state (n + 1) = step (state n))
    (num : ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hnum : ∀ n, read (f^[b + d * n] y) * (D : ℚ) = (num n : ℚ))
    (hmod : ∀ i j, state i = state j → D ∣ num i - num j) :
    test state (fun k => read (f^[b + d * k] y)) num D = true ↔
      ∃ k n : ℕ, P n = f^[b + d * k] y := by
  have heval (k : ℕ) :
      p.eval (R.eval (read (f^[b + d * k] y))) = q.eval (read (f^[b + d * k] y)) := by
    rw [hpval, hRval, hqval, Step.curve_step f y b d P read hcurve k]
  have hupdate (k : ℕ) :
      read (f^[b + d * (k + 1)] y) = R.eval (read (f^[b + d * k] y)) := by
    rw [hRval]
    exact Step.readout_succ f y b d P read hcurve k
  obtain ⟨a, c, _, hx⟩ := Degree.nonzero_slope_of_infinite_orbit p R q
    (fun k => read (f^[b + d * k] y)) hp hq heval
    (Step.infinite_readouts f y b d P read hcurve hinf) hupdate
  rw [test_iff state step hstep (fun k => read (f^[b + d * k] y)) num D hD hnum hmod hx]
  constructor
  · rintro ⟨k, hk, hdiv⟩
    exact ⟨k, (Recovery.hit_iff P read hread _).mpr
      ⟨hcurve k, hk, (Denominator.integral_iff_dvd hD (hnum k)).mpr hdiv⟩⟩
  · rintro ⟨k, h⟩
    obtain ⟨_, hk, hint⟩ := (Recovery.hit_iff P read hread _).mp h
    exact ⟨k, hk, (Denominator.integral_iff_dvd hD (hnum k)).mp hint⟩

end Q472.Mixed.Reduction
