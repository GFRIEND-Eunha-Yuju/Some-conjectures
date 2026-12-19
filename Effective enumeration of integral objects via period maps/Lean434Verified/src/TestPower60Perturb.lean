import TestPower60Splice
import TestPower60AdjunctionStratum

/-! # A small effective perturbation preserving the *initial* rounded divisor

The later wall time must be selected again. No assertion is made that a tie at
that later time survives the perturbation. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {S : Scheme.{0}} {P : RationalWeilDivisor S} {K M D B L E : WeilDivisor S}
    {u : ℚ} {n m : ℕ}

theorem strict_bound (E : WeilDivisor S) : ∃ n : ℕ, 0 < n ∧ ∀ F, E F < (n : ℤ) := by
  obtain ⟨z,hz⟩ := (E.support.finite_toSet.image (fun F ↦ E F)).bddAbove
  refine ⟨z.toNat+1,Nat.succ_pos _,fun F ↦ ?_⟩
  by_cases hf : E F = 0
  · omega
  have : E F ≤ z := hz ⟨F,Finsupp.mem_support_iff.mpr hf,rfl⟩
  omega

def shiftBy (P : RationalWeilDivisor S) (E : WeilDivisor S) (k : ℕ) :=
  P + (k : ℚ)⁻¹ • rationalize S E

theorem small_boundary (hb : ∀ F, 0 ≤ B F ∧ B F < (m : ℤ)) (he : ∀ F, 0 ≤ E F)
    (hn : 0 < n) (hs : ∀ F, E F < (n : ℤ)) :
    (∀ F, 0 ≤ (n • B + E) F ∧ (n • B + E) F < ((n*m : ℕ) : ℤ)) ∧
    (n • B + E).support = B.support ∪ E.support := by
  have pos : (0 : ℤ) < n := by exact_mod_cast hn
  constructor
  · intro F
    simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_mul]
    have up : B F + 1 ≤ (m : ℤ) := by have := (hb F).2; omega
    exact ⟨add_nonneg (mul_nonneg pos.le (hb F).1) (he F),by
      have hi := mul_le_mul_of_nonneg_left up pos.le
      rw [mul_add,mul_one] at hi
      exact (add_lt_add_right (hs F) _).trans_le hi⟩
  · ext F
    simp only [Finset.mem_union,Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.smul_apply,
      nsmul_eq_mul]
    have hz := mul_nonneg pos.le (hb F).1
    have hi := he F
    have ht : (n : ℤ) * B F = 0 ↔ B F = 0 := by simp [hn.ne']
    omega

/-- Recover the round-up from an exact integral decomposition. Does not require
that the moving divisor already be generated. -/
theorem wall_from_parts (hm : 0 < m) (hb : ∀ F, 0 ≤ B F ∧ B F < (m : ℤ))
    (hi : m • (D - K) = B + L) (hl : rationalize S L = (m : ℚ) • semi P M u) :
    rounded (rationalize S K - P) M u = D := by
  ext F
  rw [rounded_apply]
  have eq := DFunLike.congr_fun hi F
  simp only [Finsupp.smul_apply,nsmul_eq_mul,Finsupp.sub_apply,Finsupp.add_apply] at eq
  have hq : (m : ℚ) * ((D F : ℚ) - K F) = (B F : ℚ) + L F := by exact_mod_cast eq
  have he : (L F : ℚ) = (m : ℚ) * (-(P F) - u * (M F : ℚ)) := DFunLike.congr_fun hl F
  let z := (rationalize S K - P) F - u * (M F : ℚ)
  have hh : (m : ℚ) * ((D F : ℚ) - z) = B F := by
    change (m : ℚ) * ((D F : ℚ) - ((K F : ℚ) - P F - u * (M F : ℚ))) = _
    rw [he] at hq
    linear_combination hq
  have hp : (0 : ℚ) < m := by exact_mod_cast hm
  have blo : (0 : ℚ) ≤ B F := by exact_mod_cast (hb F).1
  have bhi : (B F : ℚ) < m := by exact_mod_cast (hb F).2
  have lo : 0 ≤ (D F : ℚ) - z := nonneg_of_mul_nonneg_right (hh.symm ▸ blo) hp
  have up : (D F : ℚ) - z < 1 := (mul_lt_mul_iff_right₀ hp).mp (by rwa [hh,mul_one])
  change ⌈z⌉ = D F
  refine le_antisymm (Int.ceil_le.mpr (sub_nonneg.mp lo)) ?_
  have hu : (D F : ℚ) < (⌈z⌉ : ℚ) + 1 := by linarith [Int.le_ceil z]
  have : D F < ⌈z⌉ + 1 := by exact_mod_cast hu
  omega

theorem shift_mult (hm : 0 < m) (hn : 0 < n)
    (hl : rationalize S L = (m : ℚ) • semi P M u) (E : WeilDivisor S) :
    rationalize S (n • L - E) = ((n*m : ℕ) : ℚ) • semi (shiftBy P E (n*m)) M u := by
  ext F
  have he : (L F : ℚ) = (m : ℚ) * (-(P F) - u * (M F : ℚ)) := DFunLike.congr_fun hl F
  change ((n • L - E : WeilDivisor S) F : ℚ) =
    ((n*m : ℕ) : ℚ) * (-(P F + ((n*m : ℕ) : ℚ)⁻¹ * (E F : ℚ)) - u * (M F : ℚ))
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Nat.cast_mul,he]
  field_simp
  ring

variable {W : ComplexVariety} {K M D B L E : WeilDivisor W.scheme} {P : RationalWeilDivisor W.scheme}

theorem perturb (h : Cleared W K M D P u m B L) (he : ∀ F, 0 ≤ E F)
    (hn : 0 < n) (hs : ∀ F, E F < (n : ℤ)) :
    rounded (rationalize W.scheme K - shiftBy P E (n*m)) M u = D ∧
    (n*m) • (D - K) = (n • B + E) + (n • L - E) ∧
    (∀ F, 0 ≤ (n • B + E) F ∧ (n • B + E) F < ((n*m : ℕ) : ℤ)) ∧
    (n • B + E).support = B.support ∪ E.support := by
  obtain ⟨bd,supp⟩ := small_boundary h.bounds he hn hs
  have hi : (n*m) • (D - K) = (n • B + E) + (n • L - E) := by
    rw [mul_smul,h.integral,smul_add]; abel
  exact ⟨wall_from_parts (Nat.mul_pos hn h.pos) bd hi (shift_mult h.pos hn h.mult E),hi,bd,supp⟩

#print axioms strict_bound
#print axioms small_boundary
#print axioms wall_from_parts
#print axioms shift_mult
#print axioms perturb
end Q478.Power60
