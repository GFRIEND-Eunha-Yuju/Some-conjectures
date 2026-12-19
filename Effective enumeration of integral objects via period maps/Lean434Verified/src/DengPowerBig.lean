import DengProlongProduct

/-! # The algebraic asymptotic step in Deng, Proposition 3.5

For the zero-weight prolongations, a single big positive degree implies bigness
after any fixed twist, in every sufficiently large degree, not just in a
subsequence. The growth bounds alone do not give the initial big degree.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

namespace PowerBig
variable {X : Scheme.{0}} [IsIntegral X] {M : ℕ → X.Line}

/-- Multiplications may vanish. Their products are nevertheless nonzero on
an irreducible scheme. No trivialization of `M 0` is used. -/
theorem repeated (hm : ∀ m n, Eff (M (m+n) / (M m * M n))) (d q r : ℕ) :
    Eff (M (d*q+r) / (M d ^ q * M r)) := by
  induction q with
  | zero => simpa only [mul_zero,zero_add,pow_zero,one_mul,div_self'] using (eff_one (X := X))
  | succ q ih =>
    have e := (hm d (d*q+r)).mul ih
    rw [div_mul_div_comm,mul_right_comm (M d) (M (d*q+r)),
      ← div_mul_div_comm, div_self',mul_one] at e
    rw [Nat.mul_succ,add_comm (d*q) d,add_assoc,pow_succ',mul_assoc]
    exact e

variable [CompactSpace X] [QuasiSeparatedSpace X]

/-- One simultaneous threshold, obtained by taking the maximum of the
thresholds in the residue classes modulo the big degree. -/
theorem eventually_div (hm : ∀ m n, Eff (M (m+n) / (M m * M n))) {d : ℕ} (hd : 0 < d)
    (hb : Big (M d)) (B : X.Line) : ∀ᶠ n in atTop, Big (M n / B) := by
  choose t _ he using fun r => hb.exists_eff_div (B / M r)
  let k := (Finset.range d).sup t + 1
  filter_upwards [eventually_ge_atTop (k*d)] with n hn
  have hk := (Nat.le_div_iff_mul_le hd).mpr hn
  have ht : t (n%d) < n/d := (Nat.lt_succ_of_le
    (Finset.le_sup (f := t) (Finset.mem_range.mpr (Nat.mod_lt n hd)))).trans_le hk
  have h := (hb.pow (Nat.sub_pos_of_lt ht)).mul_eff (he (n%d))
  rw [← mul_div_assoc, ← pow_add, Nat.sub_add_cancel ht.le,div_div_eq_mul_div] at h
  have g := (repeated hm d (n/d) (n%d))
  rw [Nat.div_add_mod] at g
  simpa only [mul_comm (M d ^ (n/d) * M (n%d) / B),div_mul_div_cancel] using h.mul_eff g

theorem iff_fixed_twists (hm : ∀ m n, Eff (M (m+n) / (M m * M n))) :
    (∃ d, 0 < d ∧ Big (M d)) ↔ ∀ B : X.Line, ∀ᶠ n in atTop, Big (M n / B) := by
  constructor
  · rintro ⟨d,hd,hb⟩; exact eventually_div hm hd hb
  · intro h
    obtain ⟨n,hn,hb⟩ := ((eventually_gt_atTop 0).and (h 1)).exists
    exact ⟨n,hn,by rwa [div_one] at hb⟩
end PowerBig

namespace MetricCocycle
variable {Y : SchFT ℂ} {D : Set Y.X} [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
    {L : HolLine (Off D)} {w : Off D → ℝ} {M : ℕ → Y.X.Line}

omit [Smooth Y.π] [IsProjective Y.π] in
theorem exists_off (hD : SNC Y.π D) : Nonempty (Off D) := by
  obtain ⟨x,_⟩ := SFT.exists_ratPt_mem (X := Y) (Set.univ_nonempty (α := Y.X))
    isOpen_univ.isLocallyClosed
  by_contra hempty
  have e := ExtendCocycle.equality hD isOpen_univ (f := fun _ => (0 : ℂ)) (g := fun _ => 1)
    (fun _ _ => continuousAt_const) (fun _ _ => continuousAt_const)
    (fun p _ => (hempty ⟨p⟩).elim)
  exact zero_ne_one (e (Set.mem_univ x))

theorem Prolongs.big_iff (hD : SNC Y.π D) (hw : ∀ p, 0 < w p)
    (h : ∀ n, Prolongs D (L ^ n) (w ^ n) (M n)) :
    (∃ d, 0 < d ∧ Big (M d)) ↔ ∀ B : Y.X.Line, ∀ᶠ n in atTop, Big (M n / B) := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  obtain ⟨p⟩ := exists_off hD
  exact PowerBig.iff_fixed_twists (fun m n => Prolongs.power_eff hD hw p (h m) (h n) (h _))

end MetricCocycle
#print axioms PowerBig.repeated
#print axioms PowerBig.eventually_div
#print axioms PowerBig.iff_fixed_twists
#print axioms MetricCocycle.Prolongs.big_iff
end Positive.Active.Deng
end
