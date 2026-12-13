import Perturb
import UpInd
import UpCount
import UpFloor

namespace EES
open Q400
private def label {p : ℕ} (v : Fin p ⊕ Bool) : ℕ :=
  Sum.elim Fin.val (fun _ => 0) v

private def clones (p q : ℕ) (hq : 0 < q) : SimpleGraph (Fin p ⊕ Bool) where
  Adj i j := (q : ℤ) ≤ |(label i : ℤ) - label j| ∧ |(label i : ℤ) - label j| ≤ (p : ℤ)-q
  symm := by constructor; intro i j h; change (q : ℤ) ≤ |(label j : ℤ) - label i| ∧ |(label j : ℤ) - label i| ≤ (p : ℤ)-q; rwa [abs_sub_comm]
  loopless := by
    constructor
    intro i h
    simp at h
    omega

private theorem separated {p q : ℕ} (hp : 2*q < p) (hq : 0 < q)
    (x : Fin p ⊕ Bool → ℝ) (hin : Function.Injective x)
    (he : ∀ i j, (clones p q hq).Adj i j →
      (q : ℝ) ≤ |x i - x j| ∧ |x i - x j| ≤ (p : ℝ)-q)
    (u v : Fin p ⊕ Bool) (hu : label u = 0) (hv : label v = 0) (hne : u ≠ v) :
    (p : ℝ) ≤ |x u - x v| := by
  apply floor_eq hp hq _ _ _ (hin.ne hne)
  intro t j
  let z : Fin p := ⟨0, by omega⟩
  let sel (a : Fin p ⊕ Bool) (i : Fin p) : Fin p ⊕ Bool := if i = z then a else .inl i
  let block (w : Fin p ⊕ Bool) := (⌊x w+t⌋ - (j.val : ℤ)) % (p : ℤ) < (q : ℤ)
  have size (a : Fin p ⊕ Bool) (ha : label a = 0) :
      (Finset.univ.filter (fun i => block (sel a i))).card = q := by
    have hl (i : Fin p) : label (sel a i) = i.val := by
      by_cases h : i = z
      · subst i; simpa [sel, z] using ha
      · simp [sel, h, label]
    apply saturated hp hq (fun i => ⌊x (sel a i)+t⌋) _ j
    intro k
    apply independent hp hq
    intro i hi l hl' hadj
    have had : (clones p q hq).Adj (sel a i) (sel a l) := by
      change (q : ℤ) ≤ |(label (sel a i) : ℤ) - label (sel a l)| ∧
        |(label (sel a i) : ℤ) - label (sel a l)| ≤ (p : ℤ)-q
      rwa [hl, hl]
    exact floor_block hp hq _ _ t (he _ _ had) k (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hl').2
  have imp (a b : Fin p ⊕ Bool) (ha : label a = 0) (hb : label b = 0)
      (h : block a) : block b := by
    by_contra h'
    have sub : Finset.univ.filter (fun i => block (sel b i)) ⊂
        Finset.univ.filter (fun i => block (sel a i)) := by
      constructor
      · intro i hi
        by_cases hi' : i = z
        · simpa [sel, hi'] using h
        · simpa [sel, hi'] using hi
      · intro hsub
        have hh := hsub (show z ∈ Finset.univ.filter (fun i => block (sel a i)) by
          simpa [sel] using h)
        exact h' (by simpa [sel] using hh)
    have hlt := Finset.card_lt_card sub
    rw [size b hb, size a ha] at hlt
    exact (lt_irrefl _) hlt
  exact ⟨imp u v hu hv, imp v u hv hu⟩

private theorem span (a b c : ℝ) (r : ℝ)
    (h1 : r ≤ |a-b|) (h2 : r ≤ |a-c|) (h3 : r ≤ |b-c|)
    (h4 : |a-b| < 2*r) (h5 : |a-c| < 2*r) (h6 : |b-c| < 2*r) : False := by
  rw [le_abs] at h1 h2 h3
  rw [abs_lt] at h4 h5 h6
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases h3 with h3|h3 <;> linarith

theorem upper (p q : ℕ) (hq : 0 < q) (hp : 2*q < p) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Fintype.card V = p+2 ∧
      Fails G ((p:ℝ)/q-1) := by
  refine ⟨Fin p ⊕ Bool, inferInstance, clones p q hq, by simp, ?_, ?_⟩
  · intro δ hδ
    refine perturb _ _ (fun i => (label i : ℝ)/q) ?_ δ hδ
    intro i j hij
    change (q : ℤ) ≤ |(label i : ℤ) - label j| ∧
      |(label i : ℤ) - label j| ≤ (p : ℤ)-q at hij
    have h : (q : ℝ) ≤ |(label i : ℝ) - label j| ∧
        |(label i : ℝ) - label j| ≤ (p : ℝ)-q := by exact_mod_cast hij
    have hq' : (0 : ℝ) < q := by positivity

    rw [← sub_div, abs_div, abs_of_pos hq', le_div_iff₀ hq', le_sub_iff_add_le,
      le_div_iff₀ hq']
    constructor; · simpa using h.1
    rw [add_mul, div_mul_cancel₀ _ hq'.ne']
    linarith [h.2]
  · rintro ⟨y, hy, he⟩
    let x (i : Fin p ⊕ Bool) := (q : ℝ) * y i
    have hq' : (0 : ℝ) < q := by positivity
    have hin : Function.Injective x := fun _ _ h => hy (mul_left_cancel₀ hq'.ne' h)
    have hx (i j) (h : (clones p q hq).Adj i j) :
        (q : ℝ) ≤ |x i - x j| ∧ |x i - x j| ≤ (p : ℝ)-q := by
      obtain ⟨h1,h2⟩ := he i j h
      dsimp [x]
      rw [← mul_sub, abs_mul, abs_of_pos hq']
      have h3 := (le_div_iff₀ hq').mp (le_sub_iff_add_le.mp h2)
      constructor <;> nlinarith
    let w : Fin p ⊕ Bool := .inl ⟨q, by omega⟩
    let a : Fin p ⊕ Bool := .inl ⟨0, by omega⟩
    let b : Fin p ⊕ Bool := .inr false
    let c : Fin p ⊕ Bool := .inr true
    have close (i j : Fin p ⊕ Bool) (hi : label i = 0) (hj : label j = 0) :
        |x i - x j| < 2*(p : ℝ) := by
      have near (k : Fin p ⊕ Bool) (hk : label k = 0) : |x k - x w| ≤ (p : ℝ)-q := by
        apply (hx k w ?_).2
        change (q : ℤ) ≤ |(label k : ℤ) - q| ∧ |(label k : ℤ) - q| ≤ (p : ℤ)-q
        simp [hk]
        omega
      have h1 := near i hi
      have h2 := near j hj
      rw [abs_le] at h1 h2
      rw [abs_lt]
      constructor <;> linarith
    have sep := separated hp hq x hin hx
    exact span (x a) (x b) (x c) p (sep a b rfl rfl (by simp [a,b]))
      (sep a c rfl rfl (by simp [a,c])) (sep b c rfl rfl (by simp [b,c]))
      (close a b rfl rfl) (close a c rfl rfl) (close b c rfl rfl)
end EES


