import TestPower60Tie

/-! # The rational, reduced, and generated parts of the detected layer -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {W : ComplexVariety} {P : RationalWeilDivisor W.scheme} {M K R : WeilDivisor W.scheme}
    {v u : ℚ} {m : ℕ}

/-- The integral part of the boundary has coefficient one, *not* a fractional
coefficient.  Its support is disjoint from the fractional part as a set of
prime divisors; we do not assert disjointness of their geometric loci. -/
structure Separate (W : ComplexVariety) (K M R : WeilDivisor W.scheme)
    (P : RationalWeilDivisor W.scheme) (v : ℚ) (m : ℕ) (T B L : WeilDivisor W.scheme) : Prop where
  part : T = ties (rationalize W.scheme K - P) M R v
  reduced : ∀ F, T F = 0 ∨ T F = 1
  vertical : ∀ F, T F ≠ 0 → 0 < M F
  frac : ∀ F, 0 ≤ B F ∧ B F < (m : ℤ)
  disjoint : ∀ F, T F = 1 → B F = 0
  clear : Cleared W K M (R - T) P v m B L
  exact_eq : m • (R - K) = m • T + B + L

theorem separate (pos : ∀ F, 0 ≤ M F) (win : window (rationalize W.scheme K - P) M R v)
    (same : ∀ F, M F = 0 → R F = rounded (rationalize W.scheme K - P) M u F)
    {B L : WeilDivisor W.scheme}
    (h : Cleared W K M (rounded (rationalize W.scheme K - P) M v) P v m B L) :
    Separate W K M R P v m (ties (rationalize W.scheme K - P) M R v) B L := by
  let T := ties (rationalize W.scheme K - P) M R v
  have e : R - T = rounded (rationalize W.scheme K - P) M v := sub_sub_cancel _ _
  refine ⟨rfl,fun F ↦ (tie_spec win F).1,?_,h.bounds,?_,e.symm ▸ h,?_⟩
  · intro F hn
    exact lt_of_le_of_ne (pos F) fun hF ↦ hn (vertical_ties same F hF.symm)
  · intro F hp
    have hb : (B F : ℚ) = (m : ℚ) * delta (rationalize W.scheme K - P) M v F :=
      DFunLike.congr_fun h.boundary F
    rw [(tie_spec win F).2.2 hp,mul_zero] at hb
    exact_mod_cast hb
  · rw [add_assoc,← h.integral,← e,← smul_add]
    congr 1
    abel

variable {X : ComplexVariety} [IsAffine X.scheme]
    (hX : X.IsNormal) (Y : BirationalModel X) (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme))
    (log : LogPoint Y x hx) (KX : WeilDivisor X.scheme)
    (hQ : IsQCartier X.scheme (rationalize X.scheme KX + 0))
    (KY N : WeilDivisor Y.variety.scheme) (hm : ∀ E, IsLeast (ordersAt Y.morphism x E) (N E))
    (pos : ∀ E, 0 ≤ N E) (hw : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme) [IsFinite p] [Etale p]

include log hm pos hw in
theorem separate_cover (hv : 0 ≤ v) (u : ℚ) (R : WeilDivisor W.scheme) :
    letI := dominant p
    let P := pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme KX + 0) hQ
    let A := rationalize W.scheme (lift p KY) - P
    window A (lift p N) R v → (∀ F, lift p N F = 0 → R F = rounded A (lift p N) u F) →
    ∃ B L, Separate W (lift p KY) (lift p N) R P v (hQ.data.index * v.den)
      (ties A (lift p N) R v) (lift p B) (lift p L) := by
  have := dominant p
  intro P A w eq
  have hf := free_point Y x hx log.1 (M := N) hm
  obtain ⟨B,L,h⟩ := clear_at hX Y.morphism hQ Y.normal KY hf hv (Nat.mul_pos hQ.data.index_pos v.den_pos)
    (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hc := h.cover hX Y.morphism hQ Y.normal hw p
  refine ⟨B,L,separate (fun F ↦ pos (down p F)) w eq ?_⟩
  rw [hc.wall]
  exact hc

#print axioms separate
#print axioms separate_cover
end Q478.Power60
