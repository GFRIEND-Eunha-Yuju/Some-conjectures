import TreeGap
import TreeCountsAux
import TreeBridge

noncomputable section
namespace Walsh
open Finset
theorem rHeight_discrete (n h : ℕ) : rHeight n h = 0 ∨ 1 ≤ rHeight n h :=
  rHeight_gap (fun j hd m => (treeBridge m j hd).1) n h
private theorem fullBridge (n h : ℕ) :     (∑ k ∈ range (n+1), rLe k h * rHeight (n-k) h) ≤ rHeight n (h+1) ∧
    rHeight n (h+1) ≤ (∑ k ∈ range (n+1), rLe k (h+1) * rHeight (n-k) h) ∧
    (∑ k ∈ range (n+1), rLe k h * bHeight (n-k) h) ≤ cHeight n (h+1) ∧
    cHeight n (h+1) ≤ (∑ k ∈ range (n+1), rLe k (h+1) * bHeight (n-k) h) :=
  treeBridge n h (fun d => rHeight_discrete d h)

theorem rHeight_upper (n h : ℕ) :
    rHeight n (h+1) ≤ ∑ k ∈ range (n+1), r k * rHeight (n-k) h :=
  Aux.rHeight_upper fullBridge n h

theorem insert_upper (n h : ℕ) :
    cHeight n (h+1) ≤ ∑ k ∈ range (n+1), r k * bHeight (n-k) h :=
  Aux.insert_upper fullBridge n h

theorem insert_lower (n h : ℕ) :
    (∑ k ∈ (range (n+1)).filter (fun k => k ≤ h+1), r k * bHeight (n-k) h) ≤ cHeight n (h+1) :=
  Aux.insert_lower fullBridge n h

theorem cHeight_nonneg (n h : ℕ) : 0 ≤ cHeight n h :=
  Aux.cHeight_nonneg fullBridge n h

theorem cHeight_eq_zero (n h : ℕ) (he : n ≤ h) : cHeight n h = 0 :=
  Aux.cHeight_eq_zero fullBridge n h he

theorem bHeight_shift (n h : ℕ) : bHeight n h ≤ rHeight (n+1) (h+1) :=
  Aux.bHeight_shift fullBridge n h

theorem bHeight_upper (n h : ℕ) :
    bHeight n h ≤ ∑ k ∈ range (n+1), rHeight k h * rHeight (n-k) h :=
  Aux.bHeight_upper rHeight_discrete n h

end Walsh

