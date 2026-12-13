import HamiltonBase

namespace Q404
open scoped Classical
variable {α : Type} [Fintype α]

private noncomputable def Layer (R : ℕ → α → α → Prop) (x : α) (b m : ℕ) : Finset α :=
  Finset.univ.filter fun y => x ≠ y → ∀ B : Finset α, B.card + m ≤ b →
    ∃ f : ℕ → α, f 0 = x ∧ f m = y ∧ Set.InjOn f (Set.Iic m) ∧
      (∀ i < m, R i (f i) (f (i+1))) ∧ ∀ i, 0 < i → i < m → f i ∉ B

private theorem layer_succ (R : ℕ → α → α → Prop) (x y : α) (b m : ℕ)
    (hm : 1 ≤ m)
    (h : b + 2 < ((Layer R x b m).filter fun z => R m z y).card) :
    y ∈ Layer R x b (m+1) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hxy B hB
  have hc : (insert x (insert y B)).card ≤ b + 2 := by
    have h1 := Finset.card_insert_le x (insert y B)
    have h2 := Finset.card_insert_le y B
    omega
  obtain ⟨z, hz, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hc h)
  simp only [Finset.mem_insert, not_or] at hn
  obtain ⟨hl, he⟩ := Finset.mem_filter.mp hz
  obtain ⟨f, hf, hfm, hi, hr, ha⟩ :=
    (Finset.mem_filter.mp hl).2 (Ne.symm hn.1) (insert y B) (by
      have := Finset.card_insert_le y B
      omega)
  have hy : ∀ i ≤ m, f i ≠ y := by
    intro i him
    by_cases h0 : i = 0
    · simpa [h0, hf] using hxy
    by_cases ht : i = m
    · simpa [ht, hfm] using hn.2.1
    intro hiy
    exact ha i (by omega) (by omega) (by simp [hiy])
  refine ⟨fun i => if i ≤ m then f i else y, by simp [hf], by simp, ?_, ?_, ?_⟩
  · intro i hi' j hj' hij
    change i ≤ m+1 at hi'
    change j ≤ m+1 at hj'
    dsimp only at hij
    split_ifs at hij with hx hj
    · exact hi hx hj hij
    · exact (hy i hx hij).elim
    · exact (hy j (by omega) hij.symm).elim
    · omega
  · intro i him
    by_cases ht : i = m
    · simpa [ht, hfm] using he
    · simpa [show i ≤ m by omega, show i+1 ≤ m by omega] using hr i (by omega)
  · intro i hi' hi''
    by_cases ht : i = m
    · simpa [ht, hfm] using hn.2.2
    · simp only [ite_eq_left (show i ≤ m by omega)]
      exact fun hmem => ha i hi' (by omega) (Finset.mem_insert_of_mem hmem)

theorem robustPath (R : ℕ → α → α → Prop) (x y : α) (B : Finset α) (k : ℕ) (ν τ γ : ℝ)
    (hxy : x ≠ y) (hν : 0 < ν) (hτ : ν ≤ τ) (hγ : 2*τ ≤ γ)
    (hk : 1 ≤ (k:ℝ)*ν) (hb : (B.card:ℝ)+k+3 < ν*Fintype.card α)
    (ho : ∀ i, Robust (R i) ν τ) (hd : ∀ i, MinDegree (R i) γ)
    (hd' : ∀ i, MinDegree (flip (R i)) γ) :
    ∃ f : ℕ → α, f 0 = x ∧ f (k+1) = y ∧ Set.InjOn f (Set.Iic (k+1)) ∧
      (∀ i < k+1, R i (f i) (f (i+1))) ∧ ∀ i, 0 < i → i < k+1 → f i ∉ B := by
  let b := B.card+k+1
  let n : ℝ := Fintype.card α
  have hn : 0 ≤ n := by unfold n; positivity
  have ha : ((b+2:ℕ):ℝ) < ν*n := by unfold b n; push_cast; linarith
  have hk' : 1 ≤ k := by
    by_contra! h
    norm_num [show k = 0 by omega] at hk
  have hνn := mul_le_mul_of_nonneg_right hτ hn
  have hγn := mul_le_mul_of_nonneg_right hγ hn
  have full (m : ℕ) (hm : 1 ≤ m) (hc : (1-τ)*n ≤ ((Layer R x b m).card:ℝ))
      (z : α) : z ∈ Layer R x b (m+1) := by
    apply layer_succ R x z b m hm
    let T := Finset.univ.filter (flip (R m) z)
    let S := Layer R x b m
    have hc' : (1-τ)*n ≤ (S.card:ℝ) := hc
    have hu : ((S ∪ T).card:ℝ) ≤ n := by unfold n; exact_mod_cast Finset.card_le_univ _
    have hv : γ*n ≤ (T.card:ℝ) := hd' m z
    have hi : ((S ∪ T).card:ℝ) + (S ∩ T).card = S.card + (T.card:ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter S T
    have he : S ∩ T = S.filter (fun i => R m i z) := by ext; simp [T, flip]
    rw [he] at hi
    have hw : ((b+2:ℕ):ℝ) < ((S.filter (fun i => R m i z)).card:ℝ) := by linarith
    exact_mod_cast hw
  have grow (m : ℕ) (hm : 1 ≤ m) :
      (τ*n ≤ ((Layer R x b m).card:ℝ) ∧ m * ν * n ≤ ((Layer R x b m).card:ℝ)) ∨
      (1-τ)*n ≤ ((Layer R x b m).card:ℝ) := by
    induction m, hm using Nat.le_induction with
    | base =>
      have hs : Finset.univ.filter (R 0 x) ⊆ Layer R x b 1 := by
        intro z hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h _ _
        refine ⟨fun i => if i = 0 then x else z, by simp, by simp, ?_, ?_, ?_⟩
        · intro i hi j hj he
          change i ≤ 1 at hi
          change j ≤ 1 at hj
          dsimp only at he
          split_ifs at he <;> first | omega | exact (h he).elim | exact (h he.symm).elim
        · intro i hi
          simpa [show i = 0 by omega] using (Finset.mem_filter.mp hz).2
        · intro i hi hj; omega
      have hw : γ*n ≤ ((Layer R x b 1).card:ℝ) :=
        (hd 0 x).trans (by exact_mod_cast Finset.card_le_card hs)
      left
      push_cast
      constructor <;> linarith
    | succ m hm ih =>
      by_cases h : (1-τ)*n ≤ ((Layer R x b m).card:ℝ)
      · right
        have he : Layer R x b (m+1) = Finset.univ :=
          Finset.eq_univ_of_forall (full m hm h)
        rw [he, Finset.card_univ]
        change (1-τ)*n ≤ n
        have : 0 ≤ τ*n := mul_nonneg (by linarith) hn
        linarith
      obtain ⟨ih1,ih2⟩ := ih.resolve_right h
      have he := ho m _ ih1 (le_of_not_ge h)
      have hs : (Layer R x b m).card + ν*n ≤ ((Layer R x b (m+1)).card:ℝ) := by
        refine he.trans ?_
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro z hz
        apply layer_succ R x z b m hm
        exact_mod_cast ha.trans_le (Finset.mem_filter.mp hz).2
      left
      push_cast
      constructor <;> linarith [mul_le_mul_of_nonneg_right hν.le hn]
  have hlast : (1-τ)*n ≤ ((Layer R x b k).card:ℝ) := by
    rcases grow k hk' with h|h
    · linarith [mul_le_mul_of_nonneg_right hk hn, mul_nonneg (hν.le.trans hτ) hn]
    · exact h
  exact (Finset.mem_filter.mp (full k hk' hlast y)).2 hxy B (by unfold b; omega)
end Q404

