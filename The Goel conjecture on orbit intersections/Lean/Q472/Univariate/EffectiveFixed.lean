import Q472.Univariate.EffectiveCutoff
import Q472.Univariate.EffectiveResidual
import Q472.Univariate.EffectiveSchedule
import Q472.Univariate.RightOrbit

/-!
Fixed targets and finite strips. The integer orbit supplies the equality
test. The expansion in the number field supplies the common cutoff on the
residue classes for a single target. Different targets may use different
height estimates.
-/

namespace Q472.Univariate.EffectiveFixed

variable {r : ℕ} {K : Type*} [Field K] [NumberField K] [DecidableEq K]

def ok (A : Matrix (Fin r) (Fin r) ℤ) (y u : Fin r → ℤ) (m : ℕ) : Bool :=
  decide (u = RightOrbit.values A y m)

def zeros (A : Matrix (Fin r) (Fin r) ℤ) (y u : Fin r → ℤ)
    (data : Fin r → List (Kˣ × List K)) (w H L : ℕ) : List (ℕ × ℕ) :=
  EffectiveSchedule.zeros (Period.degreePeriod w)
    (EffectiveCutoff.limit (EffectiveSeries.fixedResidual (Integral.vectorQ u) data) w H L)
    (ok A y u)

def run (A : Matrix (Fin r) (Fin r) ℤ) (y u : Fin r → ℤ)
    (data : Fin r → List (Kˣ × List K)) (w H L : ℕ) : Bool :=
  EffectiveSchedule.search (Period.degreePeriod w)
    (EffectiveCutoff.limit (EffectiveSeries.fixedResidual (Integral.vectorQ u) data) w H L)
    (ok A y u)

def strip (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (targets : List (Fin r → ℤ)) (data : Fin r → List (Kˣ × List K))
    (w : ℕ) (H L : (Fin r → ℤ) → ℕ) : Bool :=
  targets.any fun u => run A y u data w (H u) (L u)

omit [DecidableEq K] in
theorem ok_iff (A : Matrix (Fin r) (Fin r) ℤ) (y u : Fin r → ℤ)
    (data : Fin r → List (Kˣ × List K))
    (hdata : ∀ m j, EffectiveSeries.eval (data j) m =
      (Integral.vectorQ (RightOrbit.values A y m) j : K)) (m : ℕ) :
    ok A y u m = true ↔ ∀ j,
      EffectiveSeries.eval (EffectiveSeries.fixedResidual (Integral.vectorQ u) data j) m = 0 := by
  have he := EffectiveSeries.eval_fixedResidual (Integral.vectorQ u) data
    (fun n => Integral.vectorQ (RightOrbit.values A y n)) hdata m
  rw [ok, decide_eq_true_eq]
  constructor
  · intro hu j
    rw [he j, hu, sub_self]
  · intro hz
    apply Integral.vectorQ_injective
    apply Residual.coord_injective K
    funext j
    exact sub_eq_zero.mp ((he j).symm.trans (hz j))

theorem zeros_iff (σ : K →+* ℂ) (A : Matrix (Fin r) (Fin r) ℤ) (y u : Fin r → ℤ)
    (data : Fin r → List (Kˣ × List K)) (w H L : ℕ)
    (hdata : ∀ m j, EffectiveSeries.eval (data j) m =
      (Integral.vectorQ (RightOrbit.values A y m) j : K))
    (hw : Module.finrank ℚ K ≤ w)
    (hh : EffectiveLimit.Projective K
      (EffectiveCutoff.terms (EffectiveSeries.fixedResidual (Integral.vectorQ u) data)) H)
    (hl : EffectiveLimit.Lower
      (EffectiveCutoff.values (EffectiveSeries.fixedResidual (Integral.vectorQ u) data) w) L)
    (m : ℕ) :
    Schedule.contains (zeros A y u data w H L) m ↔ u = RightOrbit.values A y m := by
  have hc := EffectiveCutoff.classify σ (EffectiveSeries.fixedResidual (Integral.vectorQ u) data)
    w H L hw hh hl (ok A y u) (ok_iff A y u data hdata)
  unfold zeros
  rw [EffectiveSchedule.zeros_iff (Period.degreePeriod_pos w) hc m, ok, decide_eq_true_eq]

theorem run_iff (σ : K →+* ℂ) (A : Matrix (Fin r) (Fin r) ℤ) (y u : Fin r → ℤ)
    (data : Fin r → List (Kˣ × List K)) (w H L : ℕ)
    (hdata : ∀ m j, EffectiveSeries.eval (data j) m =
      (Integral.vectorQ (RightOrbit.values A y m) j : K))
    (hw : Module.finrank ℚ K ≤ w)
    (hh : EffectiveLimit.Projective K
      (EffectiveCutoff.terms (EffectiveSeries.fixedResidual (Integral.vectorQ u) data)) H)
    (hl : EffectiveLimit.Lower
      (EffectiveCutoff.values (EffectiveSeries.fixedResidual (Integral.vectorQ u) data) w) L) :
    run A y u data w H L = true ↔ ∃ m, u = RightOrbit.values A y m := by
  have hc := EffectiveCutoff.classify σ (EffectiveSeries.fixedResidual (Integral.vectorQ u) data)
    w H L hw hh hl (ok A y u) (ok_iff A y u data hdata)
  unfold run
  rw [EffectiveSchedule.search_iff (Period.degreePeriod_pos w) hc]
  simp only [ok, decide_eq_true_eq]

theorem strip_iff (σ : K →+* ℂ) (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (targets : List (Fin r → ℤ)) (data : Fin r → List (Kˣ × List K))
    (w : ℕ) (H L : (Fin r → ℤ) → ℕ)
    (hdata : ∀ m j, EffectiveSeries.eval (data j) m =
      (Integral.vectorQ (RightOrbit.values A y m) j : K))
    (hw : Module.finrank ℚ K ≤ w)
    (hh : ∀ u ∈ targets, EffectiveLimit.Projective K
      (EffectiveCutoff.terms (EffectiveSeries.fixedResidual (Integral.vectorQ u) data)) (H u))
    (hl : ∀ u ∈ targets, EffectiveLimit.Lower
      (EffectiveCutoff.values (EffectiveSeries.fixedResidual (Integral.vectorQ u) data) w) (L u)) :
    strip A y targets data w H L = true ↔ ∃ u ∈ targets, ∃ m, u = RightOrbit.values A y m := by
  rw [strip, List.any_eq_true]
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, (run_iff σ A y u data w (H u) (L u) hdata hw (hh u hu) (hl u hu)).mp h⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, (run_iff σ A y u data w (H u) (L u) hdata hw (hh u hu) (hl u hu)).mpr h⟩

end Q472.Univariate.EffectiveFixed
