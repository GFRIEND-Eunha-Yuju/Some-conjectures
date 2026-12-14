import Q472.Mixed.Reduction

/-!
Decision on an arithmetic progression contained in the parametrized curve.
The progression search supplies the identity on the whole progression.
Only the readout and the data for testing integrality occur in the program.
-/

namespace Q472.Univariate.Curve

variable {S V : Type*}

theorem infinite_of_injective (f : V → V) (y : V) (b d : ℕ) (hd : 0 < d)
    (hinj : Function.Injective (fun n : ℕ => f^[n] y)) :
    Set.Infinite (Set.range (fun k : ℕ => f^[b + d * k] y)) := by
  apply Set.infinite_range_of_injective
  intro i j hij
  have he : b + d * i = b + d * j := hinj hij
  exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)

/-- A single infinite-order root separates all indices, including those of
every positive-step subprogression. -/
theorem infinite_of_root {K : Type*} [Field K] (f : V → V) (y : V)
    (b d : ℕ) (hd : 0 < d) (project : V → K) (a : Kˣ) (ha : ¬ IsOfFinOrder a)
    (hroot : ∀ n : ℕ, project (f^[n] y) = (↑(a ^ n) : K)) :
    Set.Infinite (Set.range (fun k : ℕ => f^[b + d * k] y)) := by
  apply infinite_of_injective f y b d hd
  intro i j hij
  have he : project (f^[i] y) = project (f^[j] y) := congrArg project hij
  rw [hroot, hroot] at he
  exact (injective_pow_iff_not_isOfFinOrder.mpr ha) (Units.ext he)

structure RayData (S : Type*) (V : Type*) where
  read : V → ℚ
  state : ℕ → S
  num : ℕ → ℤ
  D : ℤ

namespace RayData

structure Valid (r : RayData S V) (f : V → V) (y : V) (b d : ℕ) (P : ℚ → V) : Prop where
  hread : ∀ t, r.read (P t) = t
  hinf : Set.Infinite (Set.range (fun k : ℕ => f^[b + d * k] y))
  hpoly : ∃ (coord : V → ℚ) (p R q : Polynomial ℚ),
    0 < p.natDegree ∧ q.natDegree ≤ p.natDegree ∧
    (∀ t, p.eval t = coord (P t)) ∧
    (∀ t, R.eval t = r.read (f^[d] (P t))) ∧
    (∀ t, q.eval t = coord (f^[d] (P t)))
  hstep : ∃ step : S → S, ∀ n, r.state (n + 1) = step (r.state n)
  hD : r.D ≠ 0
  hnum : ∀ n, r.read (f^[b + d * n] y) * (r.D : ℚ) = (r.num n : ℚ)
  hmod : ∀ i j, r.state i = r.state j → r.D ∣ r.num i - r.num j

variable [Fintype S] [DecidableEq S]

def run (r : RayData S V) (f : V → V) (y : V) (b d : ℕ) : Bool :=
  Q472.Mixed.Reduction.test r.state (fun k => r.read (f^[b + d * k] y)) r.num r.D

theorem run_iff (r : RayData S V) (f : V → V) (y : V) (b d : ℕ) (P : ℚ → V)
    (h : r.Valid f y b d P)
    (hcurve : ∀ k : ℕ, P (r.read (f^[b + d * k] y)) = f^[b + d * k] y) :
    r.run f y b d = true ↔ ∃ k n : ℕ, P n = f^[b + d * k] y := by
  obtain ⟨coord, p, R, q, hp, hq, hpval, hRval, hqval⟩ := h.hpoly
  obtain ⟨step, hstep⟩ := h.hstep
  exact Q472.Mixed.Reduction.mixed_hit_iff f y b d P r.read coord h.hread hcurve
    h.hinf p R q hp hq hpval hRval hqval r.state step hstep r.num r.D h.hD h.hnum h.hmod

end RayData
end Q472.Univariate.Curve
