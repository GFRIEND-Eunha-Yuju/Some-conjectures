import Q472.Univariate.ReaderSearch
import Q472.Univariate.Tail

/-! Finite search using only rational matrix and vector data and natural
period and cutoff, with a proof that the reader search terminates. -/
namespace Q472.Univariate.MatrixDecision

open RightOrbit

variable {r D : ℕ} (c : Fin (D+1) → Fin r → ℚ)

def left (t : ℚ) (j : Fin r) : ℚ := ∑ k, c k j * t ^ k.val

def weights (hD : 1 ≤ D) (hli : LinearIndependent ℚ c) : Fin r → ℚ :=
  ReaderSearch.search c ⟨1, Nat.lt_succ_of_le hD⟩ hli

def run (hD : 1 ≤ D) (hli : LinearIndependent ℚ c)
    (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ) (d limit : ℕ) : Bool :=
  Probe.run A y (left c) (weights c hD hli) d limit

noncomputable def polynomial (j : Fin r) : Polynomial ℚ :=
  ∑ k : Fin (D+1), Polynomial.monomial k.val (c k j)

theorem left_eq (t : ℚ) : left c t = Residual.eval (polynomial c) t := by
  funext j
  simp only [left, Residual.eval, polynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

theorem read_correct (hD : 1 ≤ D) (hli : LinearIndependent ℚ c) (t : ℚ) :
    Residual.read (weights c hD hli) (Residual.eval (polynomial c) t) = t := by
  rw [← left_eq]
  unfold Residual.read left
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have he (k : Fin (D+1)) :
      (∑ j, weights c hD hli j * c k j * t ^ k.val) =
      (if k = ⟨1, Nat.lt_succ_of_le hD⟩ then 1 else 0) * t ^ k.val := by
    rw [← Finset.sum_mul, weights, ReaderSearch.search_correct]
  simp only [he]
  rw [Finset.sum_eq_single_of_mem (⟨1, Nat.lt_succ_of_le hD⟩ : Fin (D+1))
    (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    simp [hk]

variable {K : Type*} [Field K] [DecidableEq K] [_root_.NumberField K]

theorem correctness {ι : Type*}
    (hh : Arithmetic.ProjectiveInput (Q472.Arithmetic.FinitePlaces.standard K))
    (hD : 1 ≤ D) (hli : LinearIndependent ℚ c)
    (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (s : Finset ι) (a : ι → Kˣ) (p : Fin r → ι → Polynomial K)
    (hex : ∀ m j, (Integral.vectorQ (values A y m) j : K) =
      ∑ i ∈ s, (p j i).eval (m : K) * (a i : K) ^ m)
    (project : (Fin r → ℤ) → K) (u : Kˣ) (hu : ¬ IsOfFinOrder u)
    (hroot : ∀ m, project (values A y m) = ((u ^ m : Kˣ) : K))
    (B : ℕ) (hB : Module.finrank ℚ K ≤ B) :
    ∃ (supports : ℕ → Fin r → Finset Kˣ) (E L C : ℕ),
      Concrete.Certificate A y (polynomial c) (weights c hD hli)
        supports (Period.degreePeriod B) E L C ∧
      ∀ limit ≥ Bound.cutoff E L C,
      (run c hD hli A y (Period.degreePeriod B) limit = true ↔
        ∃ m n : ℕ, left c n = Integral.vectorQ ((A ^ m).mulVec y)) := by
  obtain ⟨supports,E,L,C,hcert,hsolve⟩ :=
    Tail.from_expansion hh A y (polynomial c) (weights c hD hli)
      (read_correct c hD hli) s a p hex project u hu hroot B hB
  exact ⟨supports,E,L,C,hcert,hsolve (left c) (left_eq c)⟩

end Q472.Univariate.MatrixDecision
