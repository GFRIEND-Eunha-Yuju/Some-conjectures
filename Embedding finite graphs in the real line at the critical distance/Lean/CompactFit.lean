import Base

namespace EES
open Set
variable {V : Type} [Fintype V]

private lemma wrapFit (G : SimpleGraph V) (d : ℝ) (hd : 1 < d) (x : V → ℝ)
    (hx : ∀ u v, G.Adj u v → 1 ≤ |x u - x v| ∧ |x u - x v| ≤ d) :
    ∃ y : V → ℝ, (∀ u, 0 ≤ y u ∧ y u < d+1) ∧
      ∀ u v, G.Adj u v → 1 ≤ |y u - y v| ∧ |y u - y v| ≤ d := by
  let n (u : V) : ℤ := ⌊x u / (d+1)⌋
  let y (u : V) := x u - (n u : ℝ)*(d+1)
  have hp : 0 < d+1 := by linarith
  have hy (u : V) : 0 ≤ y u ∧ y u < d+1 := by
    have ha : (n u : ℝ)*(d+1) ≤ x u := (le_div_iff₀ hp).mp (Int.floor_le _)
    have hb : x u < ((n u : ℝ)+1)*(d+1) := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
    unfold y
    constructor <;> linarith
  refine ⟨y, hy, ?_⟩
  intro u v h
  obtain ⟨h₁,h₂⟩ := hx u v h
  rw [le_abs] at h₁
  rw [abs_le] at h₂
  have aux (i j : V) (hij : 1 ≤ x i - x j) (hij' : x i - x j ≤ d) :
      1 ≤ |y i - y j| ∧ |y i - y j| ≤ d := by
    have hi := hy i
    have hj := hy j
    unfold y at *
    have lo : n j ≤ n i := by
      by_contra! h'
      have h'' : (n i : ℝ) + 1 ≤ n j := by exact_mod_cast (show n i + 1 ≤ n j by omega)
      nlinarith
    have hi' : n i ≤ n j + 1 := by
      by_contra! h'
      have h'' : (n j : ℝ) + 2 ≤ n i := by exact_mod_cast (show n j + 2 ≤ n i by omega)
      nlinarith
    rw [le_abs, abs_le]
    rcases show n i = n j ∨ n i = n j + 1 by omega with e|e
    · rw [e]
      exact ⟨Or.inl (by linarith), by constructor <;> linarith⟩
    · rw [e]
      push_cast
      exact ⟨Or.inr (by linarith), by constructor <;> linarith⟩
  rcases h₁ with hpos|hneg
  · exact aux u v hpos h₂.2
  · rw [abs_sub_comm]
    exact aux v u (by linarith) (by linarith)

theorem compactFit (G : SimpleGraph V) (d : ℝ) (hd : 1 < d) (hf : Fails G d) :
    ∃ x : V → ℝ, (∀ u, 0 ≤ x u ∧ x u < d+1) ∧
      ∀ u v, G.Adj u v → 1 ≤ |x u - x v| ∧ |x u - x v| ≤ d := by
  let box : Set (ℝ × (V → ℝ)) := Icc d (d+1) ×ˢ Icc 0 (fun _ => d+2)
  let K := box ∩ {z | ∀ u v, G.Adj u v →
      1 ≤ |z.2 u - z.2 v| ∧ |z.2 u - z.2 v| ≤ z.1}
  have hc : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    simp only [ofPred_forall]
    refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ => ?_
    rw [ofPred_and]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_fst)
  have mem (r : ℝ) (hr : d < r) (hr' : r ≤ d+1) : r ∈ Prod.fst '' K := by
    obtain ⟨x, -, hx⟩ := hf.1 r hr
    obtain ⟨y, hy, h⟩ := wrapFit G r (by linarith) x hx
    exact ⟨(r,y), ⟨⟨⟨hr.le, hr'⟩, ⟨fun u => (hy u).1,
      fun u => show y u ≤ d+2 by linarith [(hy u).2]⟩⟩, h⟩, rfl⟩
  have hd' : d ∈ Prod.fst '' K := by
    apply (hc.image continuous_fst).isClosed.closure_subset
    apply closure_mono (show Ioc d (d+1) ⊆ Prod.fst '' K from fun r h => mem r h.1 h.2)
    rw [closure_Ioc (by linarith : d ≠ d+1)]
    exact ⟨le_rfl, by linarith⟩
  obtain ⟨⟨r,y⟩, hy, he⟩ := hd'
  change r = d at he
  subst r
  exact wrapFit G d hd y hy.2

end EES

