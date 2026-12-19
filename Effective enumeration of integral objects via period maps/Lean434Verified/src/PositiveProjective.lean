import PositiveProjectiveNorm
import PositiveProjectiveHom
import PositiveProjectiveUnit

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local
namespace Q478.External
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false
variable {p : Nat.Primes} {ι : Type}

open MvPolynomial

theorem positive_projective_chart {R ρ κ : Type} [CommRing R]
    [Fintype ι] [Fintype ρ] [Fintype κ]
    (φ : R →+* integers (Qpbar p)) (x : ι → Qpbar p) (hx : x ≠ 0)
    (P : ρ → MvPolynomial ι R) (d : ρ → ℕ) (hP : ∀ l, (P l).IsHomogeneous (d l))
    (hz : ∀ l, (P l).eval₂ ((integers (Qpbar p)).subtype.comp φ) x = 0)
    (H : κ → MvPolynomial ι R)
    (hchart : ∀ i, ∃ (U : κ → MvPolynomial ι R) (V : ρ → MvPolynomial ι R) (n : ℕ),
      (∑ j, U j * H j) + (∑ l, V l * P l) = X i ^ n) :
    ∃ i : ι, x i ≠ 0 ∧ (∀ j, ‖x j‖ ≤ ‖x i‖) ∧
      ∃ y : ι → integers (Qpbar p), y i = 1 ∧ (∀ j, (y j : Qpbar p) = x j / x i) ∧
        (∀ l, (P l).eval₂ φ y = 0) ∧ (∃ j, IsUnit ((H j).eval₂ φ y)) ∧
        ∀ σ : GQp p, (∀ j, σ (x j) * x i = x j * σ (x i)) →
          ∀ j, inertiaMap σ (y j) = y j := by
  obtain ⟨i, hi, hm, y, hyi, hy⟩ := positive_projective_normalize x hx
  have hpy : ∀ l, (P l).eval₂ φ y = 0 := fun l =>
    homogeneous_projective_zero (integers (Qpbar p)).toSubring φ x y (x i) hy
      (P l) (d l) (hP l) (hz l)
  obtain ⟨U, V, n, hu⟩ := hchart i
  exact ⟨i, hi, hm, y, hyi, hy, hpy, positive_projective_unit φ y P H U V i n hyi hu hpy,
    positive_projective_fixed x i hi y hy⟩

#print axioms positive_projective_chart
end
end Q478.External
