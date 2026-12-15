import Q478.TwelveSum
import Q478.TwelveDiff
import Q478.TwelveRep
import Q478.TwelveSquare
import Mathlib

namespace Q478.Twelve

def DyadicUnit (x : ℚ) : Prop := ∃ n : ℤ, x = 2^n ∨ x = -(2^n)

def legendreJ (t : ℚ) : ℚ := 256*(1-t+t^2)^3/(t^2*(1-t)^2)

theorem parameters (t : ℚ) :
    DyadicUnit t ∧ DyadicUnit (1-t) ↔ t = -1 ∨ t = 1/2 ∨ t = 2 := by
  constructor
  · rintro ⟨⟨a, ha | ha⟩, ⟨b, hb | hb⟩⟩
    · right
      left
      exact ha.trans (sum_case a b (by linarith))
    · right
      right
      exact ha.trans (diff_case a b (by linarith))
    · left
      have := diff_case b a (by linarith)
      linarith
    · have hp : 0 < (2:ℚ)^a := by positivity
      have hq : 0 < (2:ℚ)^b := by positivity
      linarith
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, Or.inr (by norm_num)⟩, ⟨1, Or.inl (by norm_num)⟩⟩
    · exact ⟨⟨-1, Or.inl (by norm_num)⟩, ⟨-1, Or.inl (by norm_num)⟩⟩
    · exact ⟨⟨1, Or.inl (by norm_num)⟩, ⟨0, Or.inr (by norm_num)⟩⟩

theorem parameter_j (t : ℚ) (h : DyadicUnit t ∧ DyadicUnit (1-t)) :
    legendreJ t = 1728 := by
  rcases (parameters t).mp h with rfl | rfl | rfl <;> norm_num [legendreJ]

def representatives : List (ℚ × ℚ) :=
  [(-1,1),(-1,-1),(-1,2),(-1,-2),
   (1/2,1),(1/2,-1),(1/2,2),(1/2,-2),
   (2,1),(2,-1),(2,2),(2,-2)]

theorem list_check : representatives.length = 12 ∧ representatives.Nodup := by
  norm_num [representatives, List.nodup_cons, Prod.mk.injEq]

theorem mem_iff (t a : ℚ) : (t,a) ∈ representatives ↔
    (t = -1 ∨ t = 1/2 ∨ t = 2) ∧ (a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2) := by
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  have dist₁ (A B C : Prop) : (A ∨ B) ∧ C ↔ (A ∧ C) ∨ (B ∧ C) := by tauto
  have dist₂ (A B C : Prop) : A ∧ (B ∨ C) ↔ (A ∧ B) ∨ (A ∧ C) := by tauto
  simp only [dist₁, dist₂, or_assoc]

theorem listed_valid (t a : ℚ) (h : (t,a) ∈ representatives) :
    DyadicUnit t ∧ DyadicUnit (1-t) ∧ DyadicUnit a ∧ legendreJ t = 1728 := by
  obtain ⟨ht,ha⟩ := (mem_iff t a).mp h
  have hp := (parameters t).mpr ht
  refine ⟨hp.1,hp.2,?_,parameter_j t hp⟩
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨0, Or.inl (by norm_num)⟩
  · exact ⟨0, Or.inr (by norm_num)⟩
  · exact ⟨1, Or.inl (by norm_num)⟩
  · exact ⟨1, Or.inr (by norm_num)⟩

theorem exactly_once (t x : ℚ) (ht : DyadicUnit t) (hu : DyadicUnit (1-t))
    (hx : DyadicUnit x) :
    ∃! p : ℚ × ℚ, p ∈ representatives ∧ p.1 = t ∧ ∃ q : ℚ, q ≠ 0 ∧ x = p.2*q^2 := by
  obtain ⟨a,ha,n,hn⟩ := square_rep x hx
  refine ⟨(t,a), ⟨(mem_iff t a).mpr ⟨(parameters t).mp ⟨ht,hu⟩,ha⟩,
    rfl, (2:ℚ)^n, by positivity, hn⟩, ?_⟩
  rintro ⟨s,b⟩ ⟨hm,hs,q,hq,hxq⟩
  change s = t at hs
  change x = b*q^2 at hxq
  have hb := ((mem_iff s b).mp hm).2
  have hab : a = b := by
    apply square_unique a b (q / (2:ℚ)^n) ha hb
    have hnz : (2:ℚ)^n ≠ 0 := by positivity
    rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hnz)]
    exact hn.symm.trans hxq
  exact Prod.ext hs hab.symm

end Q478.Twelve



