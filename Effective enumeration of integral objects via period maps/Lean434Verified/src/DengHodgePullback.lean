import DengRadius

/-! # The boundary-growth step in Deng's equation (6.3)

Combine the local equation comparison with stability of zero-weight slow
metric growth under pullback. This is the scalar local estimate used before
identifying the resulting growth class with a canonical Hodge extension.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng

variable {Z Y : SchFT ℂ} {μ : Z ⟶ Y} {E : Set Y.X} {z : Z.ratPt}

/-- A zero-weight section with sub-power growth downstairs still has
sub-power growth upstairs, measured in an equation of the reduced inverse
boundary. This is the scalar estimate behind Deng (6.3); it does not itself
construct the canonical Hodge-bundle extension. -/
theorem Slow.pullback_equation (hE : IsClosed E)
    (a : Equation E (μ.pt z)) (b : Equation (μ.hom ⁻¹' E) z)
    {N : ℕ} (hN : 0 < N)
    (hpow : boundaryIdeal (μ.hom ⁻¹' E) ^ N ≤ (boundaryIdeal E).comap μ.hom)
    {d : Y.ratPt → ℝ}
    (hd : Slow (away E (μ.pt z)) (Equation.radius a) d) :
    Slow (away (μ.hom ⁻¹' E) z) (Equation.radius b) (d ∘ μ.pt) := by
  obtain ⟨C, hC, hbound⟩ := Equation.local_bound a b hpow
  apply hd.pullback_dvd (away_map μ E z) hC hN
    (Equation.pos b (hE.preimage μ.hom.continuous))
  exact hbound.filter_mono nhdsWithin_le_nhds

/-- For closed boundaries there is no extra multiplicity hypothesis. -/
theorem Slow.pullback_reduced (hE : IsClosed E)
    (a : Equation E (μ.pt z)) (b : Equation (μ.hom ⁻¹' E) z)
    {d : Y.ratPt → ℝ} (hd : Slow (away E (μ.pt z)) a.radius d) :
    Slow (away (μ.hom ⁻¹' E) z) b.radius (d ∘ μ.pt) := by
  obtain ⟨N, hN, hpow⟩ := reduced_power μ hE
  exact hd.pullback_equation hE a b hN hpow

/-- Pull back a local frame of zero-weight sections and take arbitrary
linear combinations with coefficients continuous at the new centre.
The normed spaces depend on the point: no uniform metric is assumed. -/
theorem Slow.pullback_frame (hE : IsClosed E)
    (a : Equation E (μ.pt z)) (b : Equation (μ.hom ⁻¹' E) z)
    {ι : Type*} [Fintype ι] {V : Y.ratPt → Type*}
    [∀ y, SeminormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    (v : ι → (y : Y.ratPt) → V y) (u : ι → Z.ratPt → ℂ)
    (hv : ∀ i, Slow (away E (μ.pt z)) a.radius fun y => ‖v i y‖)
    (hu : ∀ i, ContinuousAt (u i) z) :
    Slow (away (μ.hom ⁻¹' E) z) b.radius fun p => ‖∑ i, u i p • v i (μ.pt p)‖ := by
  apply Slow.combination (V := fun p => V (μ.pt p)) (v := fun i p => v i (μ.pt p))
    (u := u) (t := fun i => u i z) (b.pos (hE.preimage μ.hom.continuous))
  · exact fun i => (hv i).pullback_reduced hE a b
  · exact fun i => (hu i).continuousWithinAt

#print axioms Slow.pullback_equation
#print axioms Slow.pullback_reduced
#print axioms Slow.pullback_frame
end Positive.Active.Deng
end
