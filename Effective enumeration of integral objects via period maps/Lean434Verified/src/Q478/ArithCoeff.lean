import Mathlib

namespace Q478.Arith

variable {K : Type*} [Field K] [CharZero K]

def powerCodeEval (α : K) (q : List (ℤ × ℕ)) : K :=
  q.foldr (fun r y => (r.1 : K) / (r.2 : K) + α * y) 0

private theorem rat_code_value (q : ℚ) :
    (q.num : K) / (q.den : K) = (q : K) := by
  exact (Rat.cast_def q).symm

private theorem powerCode_add (α : K) (l r : List (ℤ × ℕ)) :
    ∃ t, powerCodeEval α t = powerCodeEval α l + powerCodeEval α r := by
  induction l generalizing r with
  | nil => exact ⟨r, by simp [powerCodeEval]⟩
  | cons a l ih =>
    cases r with
    | nil => exact ⟨a :: l, by simp [powerCodeEval]⟩
    | cons b r =>
      obtain ⟨t, ht⟩ := ih r
      let q := (a.1 : ℚ) / a.2 + (b.1 : ℚ) / b.2
      refine ⟨(q.num, q.den) :: t, ?_⟩
      simp only [powerCodeEval, List.foldr_cons] at ht ⊢
      rw [ht, rat_code_value]
      dsimp [q]
      push_cast
      ring

private theorem powerCode_scale (α : K) (q : ℚ) (l : List (ℤ × ℕ)) :
    ∃ t, powerCodeEval α t = (q : K) * powerCodeEval α l := by
  induction l with
  | nil => exact ⟨[], by simp [powerCodeEval]⟩
  | cons a l ih =>
    obtain ⟨t, ht⟩ := ih
    let p := q * ((a.1 : ℚ) / a.2)
    refine ⟨(p.num, p.den) :: t, ?_⟩
    simp only [powerCodeEval, List.foldr_cons] at ht ⊢
    rw [ht, rat_code_value]
    dsimp [p]
    push_cast
    ring

private theorem powerCode_mul (α : K) (l r : List (ℤ × ℕ)) :
    ∃ t, powerCodeEval α t = powerCodeEval α l * powerCodeEval α r := by
  induction l with
  | nil => exact ⟨[], by simp [powerCodeEval]⟩
  | cons a l ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := powerCode_scale α ((a.1 : ℚ) / a.2) r
    obtain ⟨v, hv⟩ := powerCode_add α u ((0, 1) :: t)
    refine ⟨v, ?_⟩
    rw [hv, hu]
    simp only [powerCodeEval, List.foldr_cons] at ht ⊢
    rw [ht]
    push_cast
    ring

theorem powerCode_surjective (α : K) (h : Algebra.adjoin ℚ ({α} : Set K) = ⊤) :
    Function.Surjective (powerCodeEval α) := by
  intro x
  have hx : x ∈ Algebra.adjoin ℚ ({α} : Set K) := by rw [h]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨[(0, 1), (1, 1)], by simp [powerCodeEval]⟩
  | algebraMap q =>
    exact ⟨[(q.num, q.den)], by simp [powerCodeEval, rat_code_value]⟩
  | add x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨r, rfl⟩ := hy
    exact powerCode_add α l r
  | mul x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨r, rfl⟩ := hy
    exact powerCode_mul α l r

end Q478.Arith
