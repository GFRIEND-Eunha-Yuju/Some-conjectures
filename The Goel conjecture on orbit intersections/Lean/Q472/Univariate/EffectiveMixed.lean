import Q472.Univariate.EffectiveCutoff
import Q472.Univariate.EffectiveResidual
import Q472.Univariate.EffectiveRay

/-!
Section 6. Compute the common cutoff from the residual expansion and apply
the mixed orbit search. The projective estimate is required only up to
the number of terms in a coordinate of the residual. The lower height
estimate concerns only the finite table built from these coordinates.
-/

namespace Q472.Univariate.EffectiveMixed

variable {K : Type*} [Field K] [_root_.NumberField K] {r : ℕ}

theorem ok_iff (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (left : ℚ → Fin r → ℚ) (w : Fin r → ℚ)
    (data : Fin r → List (Kˣ × List K))
    (hdata : ∀ m j, EffectiveSeries.eval (data j) m =
      (Integral.vectorQ (RightOrbit.values A y m) j : K))
    (p : Fin r → List ℚ) (hp : ∀ j t, EffectiveSeries.evalPoly (p j) t = left t j)
    (m : ℕ) :
    EffectiveRay.ok A y left w m = true ↔
      ∀ j, EffectiveSeries.eval (EffectiveSeries.residual w p data j) m = 0 := by
  have he (j : Fin r) :
      EffectiveSeries.eval (EffectiveSeries.residual w p data j) m =
        (left (Residual.read w (Integral.vectorQ (RightOrbit.values A y m))) j : K) -
        (Integral.vectorQ (RightOrbit.values A y m) j : K) := by
    rw [EffectiveSeries.eval_residual w p data
      (fun n => Integral.vectorQ (RightOrbit.values A y n)) hdata m j, hp]
  rw [EffectiveRay.ok, decide_eq_true_eq]
  constructor
  · intro h j
    rw [he, h, sub_self]
  · intro hz
    funext j
    have hj := hz j
    rw [he] at hj
    exact (Rat.castHom K).injective (sub_eq_zero.mp hj)

variable [DecidableEq K]

theorem run_iff (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (left : ℚ → Fin r → ℚ) (w : Fin r → ℚ) (P : Fin r → Polynomial ℚ)
    (hle : ∀ t, left t = Residual.eval P t) (hw : ∀ t, Residual.read w (left t) = t)
    (hinj : Function.Injective (RightOrbit.values A y))
    (data : Fin r → List (Kˣ × List K))
    (hdata : ∀ m j, EffectiveSeries.eval (data j) m =
      (Integral.vectorQ (RightOrbit.values A y m) j : K))
    (p : Fin r → List ℚ) (hp : ∀ j t, EffectiveSeries.evalPoly (p j) t = left t j)
    (wdeg H L : ℕ) (σ : K →+* ℂ) (hdeg : Module.finrank ℚ K ≤ wdeg)
    (hproj : EffectiveLimit.Projective K
      (EffectiveCutoff.terms (EffectiveSeries.residual w p data)) H)
    (hlow : EffectiveLimit.Lower
      (EffectiveCutoff.values (EffectiveSeries.residual w p data) wdeg) L) :
    Probe.run A y left w (Period.degreePeriod wdeg)
      (EffectiveCutoff.limit (EffectiveSeries.residual w p data) wdeg H L) = true ↔
      ∃ m n : ℕ, left n = Integral.vectorQ ((A ^ m).mulVec y) :=
  EffectiveRay.run_iff A y left w P _ _ (Period.degreePeriod_pos wdeg) hle hw hinj
    (EffectiveCutoff.classify σ (EffectiveSeries.residual w p data) wdeg H L
      hdeg hproj hlow (EffectiveRay.ok A y left w) (ok_iff A y left w data hdata p hp))

/-- With ascending coefficient lists the polynomial presentation and its
agreement with the executable left curve follow directly from evaluation. -/
theorem list_run_iff (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (p : Fin r → List ℚ) (w : Fin r → ℚ)
    (hw : ∀ t, Residual.read w (fun j => EffectiveSeries.evalPoly (p j) t) = t)
    (hinj : Function.Injective (RightOrbit.values A y))
    (data : Fin r → List (Kˣ × List K))
    (hdata : ∀ m j, EffectiveSeries.eval (data j) m =
      (Integral.vectorQ (RightOrbit.values A y m) j : K))
    (wdeg H L : ℕ) (σ : K →+* ℂ) (hdeg : Module.finrank ℚ K ≤ wdeg)
    (hproj : EffectiveLimit.Projective K
      (EffectiveCutoff.terms (EffectiveSeries.residual w p data)) H)
    (hlow : EffectiveLimit.Lower
      (EffectiveCutoff.values (EffectiveSeries.residual w p data) wdeg) L) :
    Probe.run A y (fun t j => EffectiveSeries.evalPoly (p j) t) w (Period.degreePeriod wdeg)
      (EffectiveCutoff.limit (EffectiveSeries.residual w p data) wdeg H L) = true ↔
      ∃ m n : ℕ, (fun j => EffectiveSeries.evalPoly (p j) (n : ℚ)) =
        Integral.vectorQ ((A ^ m).mulVec y) :=
  run_iff A y (fun t j => EffectiveSeries.evalPoly (p j) t) w
    (fun j => EffectiveSeries.poly (p j))
    (fun t => funext fun j => (EffectiveSeries.poly_eval (p j) t).symm)
    hw hinj data hdata p (fun _ _ => rfl) wdeg H L σ hdeg hproj hlow

end Q472.Univariate.EffectiveMixed
