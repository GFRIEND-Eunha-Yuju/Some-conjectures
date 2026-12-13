import JoinChoose
namespace Q404
def primeEdge (i j : ℕ) : Prop := Nat.Prime (2*i+2*j+3)

theorem attach {N h K : ℕ} [NeZero h] (T : Finset (Fin N)) (last : Fin N) (hl : last ∈ T)
    (hk : T.card ≤ K)
    (g : Equiv.Perm (Fin N))
    (ho : ∀ t ∈ T, 2*h ≤ t.val ∧ (t ≠ last → t.val % 2 = 1))
    (he : ∀ t ∈ T, 2*h ≤ (g t).val ∧ (g t).val % 2 = 0)
    (neighbors : ∀ v : ℕ, 2*h ≤ v → v < N → ∀ b : ℕ, b < 2 → v % 2 + b = 1 →
      K+1 ≤ (Finset.univ.filter (fun i : Fin h => Nat.Prime (v+2*i.val+b+2))).card) :
    ∃ a b : T → Fin h, Function.Injective a ∧ Function.Injective b ∧
      a ⟨last,hl⟩ = 0 ∧
      (∀ t : T, t.val ≠ last → Nat.Prime (t.val.val+2*(a t).val+2)) ∧
      (∀ t : T, Nat.Prime ((g t.val).val+2*(b t).val+1+2)) := by
  classical
  have hk' : Fintype.card T ≤ K := by simpa using hk
  obtain ⟨b,hb,hb'⟩ := injective_choices (fun (t : T) (i : Fin h) =>
    Nat.Prime ((g t.val).val+2*i.val+1+2)) (by
      intro t
      exact hk'.trans ((Nat.le_succ K).trans (neighbors _ (he _ t.property).1
        (g t.val).isLt 1 (by decide) (by rw [(he _ t.property).2]))))
  let S := T.erase last
  obtain ⟨c,hc,hc'⟩ := injective_choices (fun (t : S) (i : Fin h) =>
    Nat.Prime (t.val.val+2*i.val+2) ∧ i ≠ 0) (by
      intro t
      obtain ⟨hne,ht⟩ := Finset.mem_erase.mp t.property
      have hz := neighbors t.val.val (ho _ ht).1 t.val.isLt 0 (by decide)
        (by simp [(ho _ ht).2 hne])
      simp only [Nat.add_zero] at hz
      have heq : (Finset.univ.filter (fun i : Fin h =>
        Nat.Prime (t.val.val+2*i.val+2) ∧ i ≠ 0)) =
          (Finset.univ.filter (fun i : Fin h => Nat.Prime (t.val.val+2*i.val+2))).erase 0 := by
        ext; simp [and_comm]
      rw [heq, Fintype.card_coe]
      exact Finset.card_erase_le.trans (hk.trans
        ((Nat.le_sub_one_of_lt hz).trans (Finset.pred_card_le_card_erase))))
  let a (t : T) : Fin h := if ht : t.val = last then 0 else
    c ⟨t.val,Finset.mem_erase.mpr ⟨ht,t.property⟩⟩
  refine ⟨a,b,?_,hb,by simp [a],?_,hb'⟩
  · intro t u eq
    unfold a at eq
    split at eq <;> split at eq
    · exact Subtype.ext (by grind)
    · exact False.elim ((hc' _).2 eq.symm)
    · exact False.elim ((hc' _).2 eq)
    · exact Subtype.ext (congrArg (fun s : S => s.val) (hc eq))
  · intro t ht
    simp only [a, dite_eq_right ht]
    exact (hc' ⟨t.val,Finset.mem_erase.mpr ⟨ht,t.property⟩⟩).1
end Q404


