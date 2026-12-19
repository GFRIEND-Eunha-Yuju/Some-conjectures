import DengRoundedGrowth

/-! # A single local scalar estimate gives all prolongations

The input is the local estimate in Deng (3.6) in logarithmic form,
for one frame of the original line at each boundary point. No estimates
at neighbouring centres and no transition functions across the divisor
are part of the input. The holomorphic coefficients are on the complement.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false
universe u
namespace HolCocycle
open RoundGauge MetricCocycle
variable {Y : SchFT ℂ} {D : Set Y.X} {I : Type u} (C : HolCocycle (Off D) I)
    (m : I → Off D → ℝ)

/-- The signs convention is: a pole of order `b` contributes `-b` in
an upper bound for the length, and `b` in one for the inverse length. -/
def HasLogGauge : Prop :=
  ∀ y : Y.ratPt, y.val.support ∈ D →
    ∃ (a : Equation D y) (d : ℕ) (φ : Y.ratPt → Fin d → ℂ)
      (c : I → Off D → ℂ) (l : Off D → ℝ) (b k t : Fin d → ℝ) (A B : ℝ),
      HolAt φ y ∧ (∀ p, a.evalFn p = ∏ i, φ p i) ∧ 0 < A ∧ 0 < B ∧
      ∀ᶠ p in punct D y,
        (∀ i, p ∈ C.domain i → HolAt (c i) p ∧ c i p ≠ 0 ∧
          l p = ‖c i p‖ * Real.sqrt (m i p)) ∧
        (∀ i j, p ∈ C.domain i → p ∈ C.domain j → c i p * C.factor i j p = c j p) ∧
        l p ≤ A * logFrameSize (fun i => -b i) k (φ p.val) ∧
        (l p)⁻¹ ≤ B * logFrameSize b t (φ p.val)

/-- Shrink once to spread all the inequalities. The same integer correction
is used across every change of frame on this open set. -/
theorem rounded_gauge (hD : IsClosed D) (hs : C.HasLogGauge m) (n : ℕ) :
    C.HasPowerGauge m n := by
  intro y hy
  obtain ⟨a,d,φ,c,l,b,k,t,A,B,hφ,he,hA,hB,h⟩ := hs y hy
  have h' := ((punct_val D y).eventually (a.pos hD)).and h
  rw [punct,away,eventually_comap,eventually_nhdsWithin_iff] at h'
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (inter_mem (a.logLocus_mem hφ) h')
  have hp (p : Off D) (hv : p.val ∈ U) := (hU hv).2 p.property p rfl
  have hne (p : Off D) (hv : p.val ∈ U) (i : Fin d) : φ p.val i ≠ 0 := by
    have hpos := (hp p hv).1
    change 0 < a.radius p.val at hpos
    rw [a.radius_eq_prod_norm he] at hpos
    exact norm_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hpos.ne' i (Finset.mem_univ i))
  let g (p : Off D) := adjust (order b n) (φ p.val)
  refine ⟨U,fun i p => g p * c i p ^ n,fun p => ‖g p‖ * l p ^ n,ho,hu,?_,?_,?_⟩
  · intro i p hv hi
    obtain ⟨hc,hn,hl⟩ := (hp p hv).2.1 i hi
    have hg : HolAt g p := (hol_adjust (hU hv).1.1 (hne p hv) (order b n)).comp regAt_subtype_val
    refine ⟨hg.mul (hc.pow _), mul_ne_zero (adjust_ne (hne p hv) _) (pow_ne_zero _ hn),?_⟩
    dsimp only
    rw [hl,mul_pow,norm_mul,norm_pow,mul_assoc]
  · intro i j p hv hi hj
    rw [mul_assoc, ← mul_pow, (hp p hv).2.2.1 i j hi hj]
  · refine adapted_of_bounds hD a ho he (fun _ hv => (hU hv).1) l b k t hA hB ?_ ?_ ?_ n
    · intro p hv
      rw [((hp p hv).2.1 (C.anchor p) (C.mem_anchor p)).2.2]
      exact mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    · exact fun p hv => (hp p hv).2.2.2.1
    · exact fun p hv => (hp p hv).2.2.2.2

theorem powers_of_log [Smooth Y.π] [IsProjective Y.π] (hD : SNC Y.π D)
    (hp : ∀ i p, p ∈ C.domain i → 0 < m i p)
    (hg : ∀ i j p, p ∈ C.domain i → p ∈ C.domain j →
      m i p = ‖C.factor i j p‖ ^ 2 * m j p) (hs : C.HasLogGauge m) (n : ℕ) :
    ∃ M : Y.X.Line, (restrictLine D (Y.holLine cxPt M)).Isomorphic (C.line ^ n) :=
  C.algebraic_power m n hD hp hg (C.rounded_gauge m hD.isClosed hs n)

#print axioms rounded_gauge
#print axioms powers_of_log
end HolCocycle
end Positive.Active.Deng
end
