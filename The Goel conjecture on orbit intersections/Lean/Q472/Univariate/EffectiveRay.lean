import Q472.Univariate.Probe
import Q472.Univariate.EffectiveSchedule

/-!
Section 6. The residual equality determines the full progressions. On
each full progression the ray test also checks integrality and sign.
Outside them the exact point test suffices up to the supplied cutoff.
-/

namespace Q472.Univariate.EffectiveRay

variable {r : ℕ}

def ok (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (left : ℚ → Fin r → ℚ) (w : Fin r → ℚ) (m : ℕ) : Bool :=
  decide (left (Residual.read w (Integral.vectorQ (RightOrbit.values A y m))) =
    Integral.vectorQ (RightOrbit.values A y m))

theorem whole_eq (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (left : ℚ → Fin r → ℚ) (w : Fin r → ℚ) (d limit : ℕ) :
    Probe.whole A y left w d limit = EffectiveSchedule.full d limit (ok A y left w) := by
  ext b
  simp only [Probe.whole, EffectiveSchedule.full, Finset.mem_filter, ok, decide_eq_true_eq]

theorem ok_iff (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (left : ℚ → Fin r → ℚ) (w : Fin r → ℚ) (m : ℕ) :
    ok A y left w m = true ↔
      left (Residual.read w (((Integral.matrixQ A).mulVec)^[m] (Integral.vectorQ y))) =
        ((Integral.matrixQ A).mulVec)^[m] (Integral.vectorQ y) := by
  rw [Integral.iterate_matrixQ]
  unfold ok RightOrbit.values
  exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

theorem run_eq (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (left : ℚ → Fin r → ℚ) (w : Fin r → ℚ) (d limit : ℕ)
    [NeZero (Clear.denominator w)] :
    Probe.run A y left w d limit =
      EffectiveSchedule.mixedSearch d limit (ok A y left w)
        (Search.point left (Residual.read w) (Integral.matrixQ A).mulVec (Integral.vectorQ y))
        (fun b => (RightOrbit.data A y w d b).run
          (Integral.matrixQ A).mulVec (Integral.vectorQ y) b d) := by
  simp only [Probe.run, EffectiveSchedule.mixedSearch, whole_eq]

theorem run_iff (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (left : ℚ → Fin r → ℚ) (w : Fin r → ℚ) (P : Fin r → Polynomial ℚ)
    (d limit : ℕ) (hd : 0 < d) (hle : ∀ t, left t = Residual.eval P t)
    (hw : ∀ t, Residual.read w (left t) = t)
    (hinj : Function.Injective (RightOrbit.values A y))
    (h : ∀ b < d, (∀ k, ok A y left w (b + d * k) = true) ∨
      (∀ k, ok A y left w (b + d * k) = true → k ≤ limit)) :
    Probe.run A y left w d limit = true ↔
      ∃ m n : ℕ, left n = Integral.vectorQ ((A ^ m).mulVec y) := by
  have hl := funext hle
  subst left
  let : NeZero (Clear.denominator w) := ⟨(Clear.denominator_pos w).ne'⟩
  have hpoint := Search.point_iff (Residual.eval P) (Residual.read w)
    (Integral.matrixQ A).mulVec (Integral.vectorQ y) hw
  have hm := EffectiveSchedule.mixedSearch_iff
    (eligible := Search.point (Residual.eval P) (Residual.read w)
      (Integral.matrixQ A).mulVec (Integral.vectorQ y))
    (ray := fun b => (RightOrbit.data A y w d b).run
      (Integral.matrixQ A).mulVec (Integral.vectorQ y) b d)
    hd h
    (by
      intro m hp
      apply (ok_iff A y (Residual.eval P) w m).mpr
      obtain ⟨n, hn⟩ := (hpoint m).mp hp
      rw [← hn, hw])
    (by
      intro b _ hall
      have hv := RightOrbit.valid A y w P hw hinj d b hd
      have hc (k : ℕ) : Residual.eval P ((RightOrbit.data A y w d b).read
          (((Integral.matrixQ A).mulVec)^[b + d * k] (Integral.vectorQ y))) =
          ((Integral.matrixQ A).mulVec)^[b + d * k] (Integral.vectorQ y) :=
        (ok_iff A y (Residual.eval P) w (b + d * k)).mp (hall k)
      rw [Curve.RayData.run_iff (RightOrbit.data A y w d b)
        (Integral.matrixQ A).mulVec (Integral.vectorQ y) b d (Residual.eval P) hv hc]
      simp only [hpoint])
  rw [run_eq]
  simpa only [hpoint, Integral.iterate_matrixQ] using hm

end Q472.Univariate.EffectiveRay
