import Q472.Abelian.Chart
import Q472.Abelian.Integral

/-!
Executable codes for the univariate eliminants in a finite affine chart.
The enumeration of field elements can come from FieldRoots.Data.operations.
Only the proof of completeness chooses a preimage for each coefficient.
-/

namespace Q472.Abelian.Codes

open Polynomial Q472.Presentation

variable {K : Type*} [Field K] [DecidableEq K]

private abbrev Coefficients := Σ n : ℕ, Fin n → ℕ

private def decodePolynomial (enumerate : ℕ → K) (i : ℕ) : K[X] :=
  let c := (Encodable.decode (α := Coefficients) i).getD ⟨0, Fin.elim0⟩
  Polynomial.ofFn c.1 (fun j => enumerate (c.2 j))

private theorem decode_complete (enumerate : ℕ → K) (surj : Function.Surjective enumerate)
    (p : K[X]) : ∃ i, decodePolynomial enumerate i = p := by
  choose u hu using surj
  let c : Coefficients := ⟨p.natDegree + 1, fun j => u (Polynomial.toFn _ p j)⟩
  refine ⟨Encodable.encode c, ?_⟩
  unfold decodePolynomial
  rw [Encodable.encodek]
  change Polynomial.ofFn (p.natDegree + 1)
    (fun j => enumerate (u (Polynomial.toFn _ p j))) = p
  simp only [hu]
  rw [ofFn_comp_toFn_eq_id_of_natDegree_lt (p := p) (Nat.lt_succ_self _)]

/-- Invalid codes and a zero coefficient vector both give the unit polynomial. -/
def polynomial (enumerate : ℕ → K) (i : ℕ) : K[X] :=
  let p := decodePolynomial enumerate i
  if p.support = ∅ then Polynomial.ofFn 1 (fun _ => (1 : K)) else p

theorem polynomial_ne (enumerate : ℕ → K) (i : ℕ) : polynomial enumerate i ≠ 0 := by
  simp only [polynomial, support_eq_empty]
  split
  · have h : (fun _ : Fin 1 => (1 : K)) = Polynomial.toFn 1 (1 : K[X]) := by
      funext j
      have hj : j.val = 0 := by omega
      change 1 = (1 : K[X]).coeff j.val
      simp [hj]
    rw [h, ofFn_comp_toFn_eq_id_of_natDegree_lt (p := (1 : K[X]))
      (show (1 : K[X]).natDegree < 1 by simp)]
    exact one_ne_zero
  · assumption

theorem complete (enumerate : ℕ → K) (surj : Function.Surjective enumerate)
    (p : K[X]) (hp : p ≠ 0) : ∃ i, polynomial enumerate i = p := by
  obtain ⟨i, hi⟩ := decode_complete enumerate surj p
  exact ⟨i, by simp [polynomial, hi, support_eq_empty, hp]⟩

section Evaluation

variable {S : Type*} [CommRing S] [Algebra K S]

/-- Only powers in the target algebra occur at runtime. -/
def substitute (p : K[X]) (z : S) : S :=
  ∑ i ∈ p.support, algebraMap K S (p.coeff i) * z ^ i

omit [DecidableEq K] in
theorem substitute_spec (p : K[X]) (z : S) :
    substitute p z = Polynomial.aeval z p := by
  change substitute p z = p.eval₂ (algebraMap K S) z
  rw [eval₂_eq_sum]
  rfl

end Evaluation

def ofSurjection (S : Type*) [CommRing S] [Algebra K S]
    (enumerate : ℕ → K) (surj : Function.Surjective enumerate) : Chart.Codes K S where
  polynomial := polynomial enumerate
  nonzero := polynomial_ne enumerate
  complete := complete enumerate surj
  substitute i := substitute (polynomial enumerate i)
  substitute_spec i z := substitute_spec (polynomial enumerate i) z

def ofOperations (K S : Type*) [Field K] [DecidableEq K] [Integral.Operations K]
    [CommRing S] [Algebra K S] : Chart.Codes K S :=
  ofSurjection S Integral.Operations.enumerate Integral.Operations.enumerates

end Q472.Abelian.Codes
