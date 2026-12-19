import Q478.ConeFib
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Q478.Cone

variable {K : Type*} [Field K]

def reflectPoint (p : K × K × K × K × K) : K × K × K × K × K :=
  (1 - p.1, p.2.1, p.2.2.1, -p.2.2.2.1, -p.2.2.2.2)

theorem reflectPoint_involutive :
    Function.Involutive (reflectPoint (K := K)) := by
  rintro ⟨t,a,b,c,d⟩
  simp [reflectPoint]

theorem reflectPoint_params (p : K × K × K × K × K) :
    coneParams (reflectPoint p) = coneParams p := by
  rcases p with ⟨t,a,b,c,d⟩
  simp [reflectPoint, coneParams, mul_comm]

def coneOpen (p : K × K × K × K × K) : Prop :=
  onCone p ∧ (coneParams p).1 ≠ 0 ∧
    (coneParams p).2.1 ≠ 0 ∧ (coneParams p).2.1 ≠ 1 ∧
    (coneParams p).2.2 ≠ 0 ∧ (coneParams p).2.2 ≠ 1

theorem reflectPoint_open (p : K × K × K × K × K) :
    coneOpen (reflectPoint p) ↔ coneOpen p := by
  unfold coneOpen
  rw [reflectPoint_params]
  rcases p with ⟨t,a,b,c,d⟩
  simp [reflectPoint, onCone]

theorem coneOpen_preimage_finite {S : Set (K × K × K)} (hS : S.Finite) :
    {p | coneOpen p ∧ coneParams p ∈ S}.Finite :=
  (cone_preimage_finite hS).subset fun _ h => ⟨h.1.1, h.2⟩

theorem reflectPoint_fixed [CharZero K] {t a b c d : K}
    (h : onCone (t,a,b,c,d)) :
    reflectPoint (t,a,b,c,d) = (t,a,b,c,d) ↔
    2*t = 1 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  change c^2 = a^2 + b^2 ∧ d^2 = a^2 + 2*b^2 at h
  rcases h with ⟨hc,hd⟩
  simp only [reflectPoint, Prod.mk.injEq, eq_self, true_and]
  constructor
  · rintro ⟨ht,hc',hd'⟩
    have cz : c = 0 := by
      apply (mul_eq_zero.mp (show (2 : K)*c = 0 by linear_combination -hc')).resolve_left
      norm_num
    have dz : d = 0 := by
      apply (mul_eq_zero.mp (show (2 : K)*d = 0 by linear_combination -hd')).resolve_left
      norm_num
    rw [cz] at hc
    rw [dz] at hd
    have bz : b*b = 0 := by linear_combination hc - hd
    have az : a*a = 0 := by linear_combination hd - 2*hc
    exact ⟨by linear_combination -ht, mul_self_eq_zero.mp az, mul_self_eq_zero.mp bz, cz, dz⟩
  · rintro ⟨ht,_,_,rfl,rfl⟩
    exact ⟨by linear_combination -ht, neg_zero, neg_zero⟩

end Q478.Cone


