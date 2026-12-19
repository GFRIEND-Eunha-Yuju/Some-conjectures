import DengOffFrame

/-! # Changing the equation in a single real-power bound

Unlike `Slow.offOn_equation_iff`, this comparison preserves one given exponent.
It needs neither a family of estimates nor any restriction on the exponent.
-/
open Filter Topology AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng

variable {Y : SchFT ℂ} {E : Set Y.X} {y : Y.ratPt} {U : Set Y.ratPt}

/-- For negative powers use the opposite comparison of the local equations. -/
theorem Equation.rpow_compare (hE : IsClosed E) (a b : Equation E y) (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in away E y, a.radius p ^ t ≤ K * b.radius p ^ t := by
  rcases le_total 0 t with ht | ht
  · obtain ⟨A, hA, ha⟩ := b.local_compare a
    refine ⟨A ^ t, Real.rpow_pos_of_pos hA t, ?_⟩
    filter_upwards [a.pos hE, b.pos hE, ha.filter_mono nhdsWithin_le_nhds] with p hap hbp hp
    rw [← Real.mul_rpow hA.le hbp.le]
    exact Real.rpow_le_rpow hap.le hp ht
  · obtain ⟨A, hA, hb⟩ := a.local_compare b
    have hi := inv_pos.mpr hA
    refine ⟨(A⁻¹) ^ t, Real.rpow_pos_of_pos hi t, ?_⟩
    filter_upwards [b.pos hE, hb.filter_mono nhdsWithin_le_nhds] with p hbp hp
    rw [← Real.mul_rpow hi.le hbp.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hi hbp) ((inv_mul_le_iff₀ hA).mpr hp) ht

/-- A sub-polar estimate passes to any other generator without spending any
of the gap to the first pole. The result holds even without `ε < 1`. -/
theorem offOn_subpolar_change (hE : IsClosed E) (a b : Equation E y)
    {f : OffOn E U → ℝ} {ε C : ℝ} (hC : 0 < C)
    (hb : ∀ᶠ p in punctOn E y U, f p ≤ C * a.radius p.val.val ^ (-ε)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in punctOn E y U, f p ≤ B * b.radius p.val.val ^ (-ε) := by
  obtain ⟨K, hK, hk⟩ := Equation.rpow_compare hE a b (-ε)
  have ht := (punct_val E y).comp (punctOn_val E y U)
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  filter_upwards [hb, ht.eventually hk] with p hp hkp
  rw [mul_assoc]
  exact hp.trans (mul_le_mul_of_nonneg_left hkp hC.le)

/-- Equation independence at a fixed exponent, including zero and negative weights. -/
theorem offOn_subpolar_iff (hE : IsClosed E) (a b : Equation E y) (f : OffOn E U → ℝ) (ε : ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ p in punctOn E y U, f p ≤ C * a.radius p.val.val ^ (-ε)) ↔
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ p in punctOn E y U, f p ≤ B * b.radius p.val.val ^ (-ε)) := by
  constructor
  · rintro ⟨C, hC, hb⟩
    exact offOn_subpolar_change hE a b hC hb
  · rintro ⟨B, hB, hb⟩
    exact offOn_subpolar_change hE b a hB hb

#print axioms Equation.rpow_compare
#print axioms offOn_subpolar_change
#print axioms offOn_subpolar_iff
end Positive.Active.Deng
