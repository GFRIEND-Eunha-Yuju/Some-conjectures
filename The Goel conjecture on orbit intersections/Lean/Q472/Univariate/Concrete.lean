import Q472.Univariate.RightOrbit
import Q472.Univariate.Arithmetic
import Q472.Univariate.Certificate
import Q472.Arithmetic.FinitePlaces

/-!
Mixed search from integer matrix data. The executable function consumes
the evaluated polynomial, rational reader and arithmetic search bounds.
The existence proof for these data is separate from their evaluation.
-/

namespace Q472.Univariate.Concrete

open RightOrbit

variable {r : ℕ} {K : Type*} [Field K] [DecidableEq K] [_root_.NumberField K]

def run (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (left : ℚ → Fin r → ℚ) (w : Fin r → ℚ)
    (supports : ℕ → Fin r → Finset Kˣ) (d E L C : ℕ) : Bool :=
  letI : NeZero (Clear.denominator w) := ⟨(Clear.denominator_pos w).ne'⟩
  Search.solve supports d E L C left (Residual.read w) (Integral.matrixQ A).mulVec
    (Integral.vectorQ y) (data A y w d)

structure Certificate (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (P : Fin r → Polynomial ℚ) (w : Fin r → ℚ)
    (supports : ℕ → Fin r → Finset Kˣ) (d E L C : ℕ) : Prop where
  read : ∀ t : ℚ, Residual.read w (Residual.eval P t) = t
  injective : Function.Injective (values A y)
  series : ∃ x : Fin r → Search.Series K, Search.Valid x supports d E L C ∧
    ∀ m j, (x j).value m =
      (Residual.eval P (Residual.read w (Integral.vectorQ (values A y m))) j : K) -
      (Integral.vectorQ (values A y m) j : K)

theorem run_iff (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (P : Fin r → Polynomial ℚ) (w : Fin r → ℚ)
    (supports : ℕ → Fin r → Finset Kˣ) (d E L C : ℕ)
    (h : Certificate A y P w supports d E L C)
    (left : ℚ → Fin r → ℚ) (hleft : ∀ t, left t = Residual.eval P t) :
    run A y left w supports d E L C = true ↔
      ∃ m n : ℕ, left n = Integral.vectorQ ((A ^ m).mulVec y) := by
  have hl := funext hleft
  subst left
  let : NeZero (Clear.denominator w) := ⟨(Clear.denominator_pos w).ne'⟩
  obtain ⟨x, hv, hex⟩ := h.series
  have ht := Search.solve_iff hv (Residual.eval P) (Residual.read w)
    (Integral.matrixQ A).mulVec (Integral.vectorQ y) (data A y w d) h.read
    (Residual.coord K) (Residual.coord_injective K)
    (fun m j => by rw [Integral.iterate_matrixQ]; exact hex m j)
    (fun b _ _ => ⟨rfl, valid A y w P h.read h.injective d b hv.pos⟩)
  simpa only [run, Integral.iterate_matrixQ] using ht

/-- Starting from an actual coordinate expansion, the only arithmetic
theorem used here is the nondegenerate projective estimate for the
standard finite places. The spectral data include a readout for one
infinite-order root. This theorem proves that valid finite data exist.
The algorithm using the data is run, with correctness given by run_iff. -/
theorem exists_certificate {ι : Type*} {D : ℕ}
    (hheight : Arithmetic.ProjectiveInput (Q472.Arithmetic.FinitePlaces.standard K))
    (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ) (P : Fin r → Polynomial ℚ)
    (hD : 1 ≤ D) (hdeg : ∀ j, (P j).natDegree ≤ D)
    (hlin : LinearIndependent ℚ (fun k : Fin (D + 1) => fun j : Fin r => (P j).coeff k.val))
    (s : Finset ι) (a : ι → Kˣ) (p : Fin r → ι → Polynomial K)
    (hex : ∀ m j, (Integral.vectorQ (values A y m) j : K) =
      ∑ i ∈ s, (p j i).eval (m : K) * (a i : K) ^ m)
    (project : (Fin r → ℤ) → K) (u : Kˣ) (hu : ¬ IsOfFinOrder u)
    (hroot : ∀ m, project (values A y m) = ((u ^ m : Kˣ) : K))
    (B : ℕ) (hB : Module.finrank ℚ K ≤ B) :
    ∃ (w : Fin r → ℚ) (supports : ℕ → Fin r → Finset Kˣ) (E L C : ℕ),
      Certificate A y P w supports (Period.degreePeriod B) E L C := by
  obtain ⟨w, hw⟩ := Readout.exists_weights P hD hdeg hlin
  have hinj : Function.Injective (values A y) := by
    intro i j h
    have he := congrArg project h
    rw [hroot, hroot] at he
    exact (injective_pow_iff_not_isOfFinOrder.mpr hu) (Units.ext he)
  have hY (j : Fin r) :
      Closure.IsExp (fun m => (Integral.vectorQ (values A y m) j : K)) :=
    Closure.of_expansion s a (p j) (fun m => hex m j)
  obtain ⟨x, hx⟩ := Residual.series K P w (fun m => Integral.vectorQ (values A y m)) hY
  obtain ⟨E,L,C,hvalid⟩ := Q472.Univariate.Certificate.common_estimates
    (Arithmetic.minimalInput _ hheight) x (Period.degreePeriod B)
    (Period.degreePeriod_pos B)
    (fun j => Period.clears_degreePeriod (x j).s (x j).a B hB)
  exact ⟨w, _, E, L, C, hw, hinj, x, hvalid, hx⟩

end Q472.Univariate.Concrete
