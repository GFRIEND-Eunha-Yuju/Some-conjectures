import Q472.Univariate.Probe

/-!
Any upward approximation to the bound gives the same correct answer.
The input to the program consists of rational coordinates, integer matrix
data and two natural numbers for the period and cutoff.
-/

namespace Q472.Univariate.Tail

open RightOrbit

variable {r : ℕ} {K : Type*} [Field K] [DecidableEq K] [_root_.NumberField K]

theorem run_of_upper (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (P : Fin r → Polynomial ℚ) (w : Fin r → ℚ)
    (supports : ℕ → Fin r → Finset Kˣ) (d E L C : ℕ)
    (h : Concrete.Certificate A y P w supports d E L C)
    (left : ℚ → Fin r → ℚ) (hleft : ∀ t, left t = Residual.eval P t)
    (limit : ℕ) (hle : Bound.cutoff E L C ≤ limit) :
    Probe.run A y left w d limit = true ↔
      ∃ m n : ℕ, left n = Integral.vectorQ ((A ^ m).mulVec y) := by
  obtain ⟨he, hc⟩ := max_le_iff.mp hle
  have h' : Concrete.Certificate A y P w supports d limit L C := by
    obtain ⟨x,hv,hx⟩ := h.series
    exact ⟨h.read, h.injective, x,
      ⟨hv.pos, hv.grouped, fun b hb j =>
        Assembly.enlarge (hv.bounds b hb j) he le_rfl le_rfl⟩, hx⟩
  simpa only [Bound.cutoff, max_eq_left hc] using
    Probe.run_iff A y P w supports d limit L C h' left hleft

theorem from_expansion {ι : Type*}
    (hh : Arithmetic.ProjectiveInput (Q472.Arithmetic.FinitePlaces.standard K))
    (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (P : Fin r → Polynomial ℚ) (w : Fin r → ℚ)
    (hw : ∀ t : ℚ, Residual.read w (Residual.eval P t) = t)
    (s : Finset ι) (a : ι → Kˣ) (p : Fin r → ι → Polynomial K)
    (hex : ∀ m j, (Integral.vectorQ (values A y m) j : K) =
      ∑ i ∈ s, (p j i).eval (m : K) * (a i : K) ^ m)
    (project : (Fin r → ℤ) → K) (u : Kˣ) (hu : ¬ IsOfFinOrder u)
    (hroot : ∀ m, project (values A y m) = ((u ^ m : Kˣ) : K))
    (B : ℕ) (hB : Module.finrank ℚ K ≤ B) :
    ∃ (supports : ℕ → Fin r → Finset Kˣ) (E L C : ℕ),
      Concrete.Certificate A y P w supports (Period.degreePeriod B) E L C ∧
      ∀ (left : ℚ → Fin r → ℚ), (∀ t, left t = Residual.eval P t) →
      ∀ limit ≥ Bound.cutoff E L C,
      (Probe.run A y left w (Period.degreePeriod B) limit = true ↔
        ∃ m n : ℕ, left n = Integral.vectorQ ((A ^ m).mulVec y)) := by
  have hinj : Function.Injective (values A y) := by
    intro i j h
    have he := congrArg project h
    rw [hroot, hroot] at he
    exact (injective_pow_iff_not_isOfFinOrder.mpr hu) (Units.ext he)
  have hY (j : Fin r) :
      Closure.IsExp (fun m => (Integral.vectorQ (values A y m) j : K)) :=
    Closure.of_expansion s a (p j) (fun m => hex m j)
  obtain ⟨x,hx⟩ := Residual.series K P w (fun m => Integral.vectorQ (values A y m)) hY
  obtain ⟨E,L,C,hvalid⟩ := Certificate.common_estimates
    (Arithmetic.minimalInput _ hh) x (Period.degreePeriod B)
    (Period.degreePeriod_pos B)
    (fun j => Period.clears_degreePeriod (x j).s (x j).a B hB)
  have hc : Concrete.Certificate A y P w (fun b j => (x j).support b (Period.degreePeriod B))
      (Period.degreePeriod B) E L C := ⟨hw, hinj, x, hvalid, hx⟩
  exact ⟨_, E, L, C, hc, run_of_upper A y P w _ _ E L C hc⟩

end Q472.Univariate.Tail
