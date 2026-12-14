import Q472.Residual.Clear
import Q472.Linear.Pair

/-!
After matching primary blocks, the remaining vector polynomials can be
written in ascending degree order and read by additive rational coordinates.
The choice of a separating family of coordinates is a separate input.
-/

namespace Q472.Residual.Vector

variable {V : Type*} [AddCommGroup V]

def eval : List V → ℤ → V
  | [], _ => 0
  | v :: vs, n => v + n • eval vs n

theorem read_eval (f : V →+ ℚ) (p : List V) (n : ℤ) :
    Clear.eval (p.map f) n = f (eval p n) := by
  induction p with
  | nil => simp [Clear.eval, eval]
  | cons v p ih =>
    simp only [List.map_cons, Clear.eval, eval, ih, map_add, map_zsmul, zsmul_eq_mul]

theorem smul_eval [Module ℂ V] (c : ℂ) (p : List V) (n : ℤ) :
    eval (p.map (fun v => c • v)) n = c • eval p n := by
  induction p with
  | nil => simp [eval]
  | cons v p ih =>
    simp only [List.map_cons, eval, ih, smul_add]
    rw [smul_comm n c]

/-- Adding coefficient lists preserves the unmatched tail of the longer list. -/
def add : List V → List V → List V
  | [], q => q
  | v :: p, [] => v :: p
  | v :: p, w :: q => (v + w) :: add p q

theorem eval_add (p q : List V) (n : ℤ) :
    eval (add p q) n = eval p n + eval q n := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons v p ih =>
    cases q with
    | nil => simp [add, eval]
    | cons w q =>
      simp only [add, eval, ih, smul_add]
      ac_rfl

theorem exists_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ → V)
    (h : ∀ i, ∃ p : List V, ∀ n : ℕ, eval p (n : ℤ) = a i n) :
    ∃ p : List V, ∀ n : ℕ, eval p (n : ℤ) = ∑ i ∈ s, a i n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], fun n => by simp [eval]⟩
  | @insert i s hi ih =>
    obtain ⟨p, hp⟩ := h i
    obtain ⟨q, hq⟩ := ih
    refine ⟨add p q, ?_⟩
    intro n
    rw [eval_add, hp, hq, Finset.sum_insert hi]

variable [Module ℂ V]

theorem exists_pow (v : V) (k : ℕ) :
    ∃ p : List V, ∀ n : ℕ, eval p (n : ℤ) = (n : ℂ) ^ k • v := by
  induction k with
  | zero => exact ⟨[v], fun n => by simp [eval]⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨0 :: p, ?_⟩
    intro n
    rw [eval, zero_add, hp, pow_succ', mul_smul]
    have cast_action (w : V) (j : ℕ) : (j : ℤ) • w = (j : ℂ) • w := by
      induction j with
      | zero => simp
      | succ j h => simp only [Nat.cast_succ, add_smul, one_smul, h]
    exact cast_action _ n

theorem exists_polynomial (v : V) (f : Polynomial ℂ) :
    ∃ p : List V, ∀ n : ℕ, eval p (n : ℤ) = f.eval (n : ℂ) • v := by
  have h (i : ℕ) : ∃ p : List V, ∀ n : ℕ,
      eval p (n : ℤ) = (f.coeff i * (n : ℂ) ^ i) • v := by
    obtain ⟨p, hp⟩ := exists_pow (f.coeff i • v) i
    refine ⟨p, ?_⟩
    intro n
    rw [hp, mul_comm, mul_smul]
  obtain ⟨p, hp⟩ := exists_sum (Finset.range (f.natDegree + 1))
    (fun i n => (f.coeff i * (n : ℂ) ^ i) • v) h
  refine ⟨p, ?_⟩
  intro n
  rw [hp, Polynomial.eval_eq_sum_range, Finset.sum_smul]

theorem exists_vectorPolynomial {ι : Type*} [Fintype ι] (v : ι → V)
    (f : ι → Polynomial ℂ) :
    ∃ p : List V, ∀ n : ℕ, eval p (n : ℤ) = Linear.Pair.vectorPolynomial v f n := by
  exact exists_sum Finset.univ (fun i n => (f i).eval (n : ℂ) • v i)
    (fun i => exists_polynomial (v i) (f i))

end Q472.Residual.Vector
