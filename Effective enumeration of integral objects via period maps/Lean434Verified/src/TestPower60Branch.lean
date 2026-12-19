import TestPower60Weighted
import TestPower60General

/-! # Branch sections for the fractional ample root

The new component is cut by an actual Bertini section in the given moving
line. Affineness concerns the complement of the *whole* branch locus, proved
using the ample line A^n*I, not the complement of the new cut alone. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 650000

variable {Z : Scheme.{0}} {ι : Type} [Fintype ι] {f : Z ⟶ Sp ℂ}
    {D : ι → Z.IdealSheafData} {b : ι → ℕ} {m : ℕ} {a : Z.Raw} {I A U : Z.Line}

structure Branch (f : Z ⟶ Sp ℂ) (U : Z.Line) (m : ℕ) (D : ι → Z.IdealSheafData)
    (b : ι → ℕ) (a : Z.Raw) : Prop where
  order : 1 < m
  snc : f.SNC D
  degrees : ∀ i, 0 < b i ∧ b i < m
  reg : (U^m).Reg a
  weighted : Weighted D b a
  affine : IsAffineOpen (Z.unitOpen a)

lemma Branch.regular (h : Branch f U m D b a) (x : Z) : a x ∈ (Z.Os x)⁰ := by
  have hc : (∏ i, D i ^ b i).IsCartier := isCartier_prod fun i _ ↦ (h.snc.isCartier i).pow _
  exact (hc.principal x).of_le_span (h.weighted x).le

lemma Branch.complement (h : Branch f U m D b a) (x : Z) :
    x ∈ Z.unitOpen a ↔ ∀ i, x ∉ (D i).support := by
  exact h.reg.mem_unitOpen.trans (h.weighted.unit_iff (fun i ↦ (h.degrees i).1) x)

/-- Simultaneous choice, allowing any further eventual bound on n. -/
theorem branch_sections [IsProjective f] (snc : f.SNC D) (hp : U^m = I * A)
    (hm : 0 < m) (ha : A.IsAmple) (hi : I.Reg a) (hw : Weighted D b a)
    (hb : ∀ i, 0 < b i ∧ b i < m) :
    ∀ᶠ n : ℕ in atTop, 1 < n ∧ ∃ (t : Z.Raw) (J : Z.IdealSheafData),
      (A^n).Reg t ∧ (∀ x, J.stalk x = Ideal.span {t x}) ∧
      Branch f U (m*n) (Option.elim · J D) (Option.elim · 1 (fun i ↦ b i*n)) (t*a^n) := by
  have := IsProjective.isProper f
  filter_upwards [eventually_gt_atTop 1, general_power snc ha,
    ha.eventually_isAmple_mul I] with n hn cut amp
  obtain ⟨t,J,ht,hJ,snc',_⟩ := cut
  obtain ⟨hs,hs',eq⟩ := combine_sections ht hi hp (by omega)
  refine ⟨hn,t,J,ht,hJ,hn.trans_le (Nat.le_mul_of_pos_left n hm),snc',
    extend_bounds hm hn hb,hs,hw.extend hJ n,?_⟩
  rw [eq]
  exact affine_of_ampleUnit f ⟨_,_,amp,hs',fun _ ↦ hs'.mem_unitOpen.symm⟩

#print axioms Branch.regular
#print axioms Branch.complement
#print axioms branch_sections
end Q478.Power60
