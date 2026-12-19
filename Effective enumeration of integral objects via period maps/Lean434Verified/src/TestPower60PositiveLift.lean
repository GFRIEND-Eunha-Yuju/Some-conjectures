import TestPower60Positive
import TestVanish57Log

/-! Lift a given log loss to a positive refinement, using the same klt data
and the pullback of the original finite étale cover. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56 Q478.Vanish57 Positive.TheoremSix.Descent56
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000

variable {X : ComplexVariety} [IsAffine X.scheme] (hX : X.IsNormal)
    (Y : BirationalModel X) (x : X.scheme)

/-- Refine a log loss without changing its base point. The boundary on the
new model is exactly the complement of the ample unit open above `D(r)`. -/
theorem positive_lift (bad : LogLossAt hX Y x) :
    ∃ (W : BirationalModel X) (q : W.variety.scheme ⟶ Y.variety.scheme),
      IsProjective q ∧ Surjective q ∧ Birat q ∧ W.morphism = q ≫ Y.morphism ∧
      LogLossAt hX W x ∧
      ∃ r : Γ(X.scheme, ⊤), r ≠ 0 ∧
        Scheme.AmpleUnit (W.morphism ⁻¹ᵁ X.scheme.basicOpen r : Set W.variety.scheme) ∧
        ∃ (n : ℕ) (D : Fin n → W.variety.scheme.IdealSheafData),
          W.variety.structural.SNC D ∧
          (∀ E : PrimeDivisor W.variety.scheme, (∀ k, E.1 ∉ (D k).support) →
            Order.coheight (W.morphism E.1) = 1 ∧ W.morphism E.1 ≠ x) ∧
          (∀ z, W.morphism z ∈ X.scheme.basicOpen r ↔ ∀ k, z ∉ (D k).support) := by
  obtain ⟨hx, hg, py, sy, _, d, dim, ω, K, hQ, hk, _, Z, iz, nz, p, fp, ep, defect⟩ := bad
  obtain ⟨W, q, pq, sq, bq, eq, pw, sw, log, r, nr, _, _, _, _, aw, n, D, snc, _, off, hr, _⟩ :=
    log_refinement_positive Y x hx hg
  refine ⟨W, q, pq, sq, bq, eq, ?_, r, nr, aw, n, D, snc, off, hr⟩
  have wall := fixed_wall hX W x hx hg log d ω K hQ hk
  obtain ⟨it, nt, hdeg, hbr⟩ := refine_cover Y W q bq eq p x
  refine ⟨hx, hg, pw, sw, log, d, dim, ω, K, hQ, hk, wall,
    _, it, nt, pullback.fst q p, inferInstance, inferInstance, ?_⟩
  dsimp only
  rw [hbr, hdeg]
  exact defect

#print axioms positive_lift
end Q478.Power60
