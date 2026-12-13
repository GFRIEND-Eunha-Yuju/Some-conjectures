import HamiltonAbsZigDef
import HamiltonAbsPath
namespace Q404
variable {α : Type} [DecidableEq α]

theorem zigSegment (E : α → α → Prop) (f : ℕ → α) (n : ℕ)
    (hf : Set.InjOn f (Set.Iic n))
    (he : ∀ i < n, if i % 2 = 0 then E (f i) (f (i+1)) else E (f (i+1)) (f i))
    (k a b : ℕ) (ha : a % 2 = 0) (hb : b = a + 4*k + 1) (hn : b ≤ n) :
    ∃ S, Zig E (f a) (f b) S ∧ S.card ≤ 4*k+2 ∧
      ∀ z ∈ S, ∃ j, a ≤ j ∧ j ≤ b ∧ f j = z := by
  induction k generalizing a b with
  | zero =>
    have h : b = a + 1 := by omega
    subst b
    refine ⟨_, Zig.edge (fun ht => ?_) (by simpa [ha] using he a (by omega)), ?_, ?_⟩
    · have := hf (show a ≤ n by omega) hn ht
      omega
    · have := Finset.card_insert_le (f a) ({f (a+1)} : Finset α)
      simpa using this
    · intro z hz
      simp at hz
      rcases hz with rfl|rfl
      · exact ⟨a, by omega, by omega, rfl⟩
      · exact ⟨a+1, by omega, by omega, rfl⟩
  | succ k ih =>
    obtain ⟨S,hS,hc,hm⟩ := ih (a+2) (b-2) (by omega) (by omega) (by omega)
    have hne : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → f i ≠ f j :=
      fun _ h _ g t hfg => t (hf h g hfg)
    have h₁ := he a (by omega)
    have h₂ := he (a+1) (by omega)
    have h₃ := he (b-1) (by omega)
    have h₄ := he (b-2) (by omega)
    rw [ite_eq_left ha] at h₁
    rw [ite_eq_right (by omega)] at h₂
    rw [ite_eq_left (by omega), show b-1+1 = b by omega] at h₃
    rw [ite_eq_right (by omega), show b-2+1 = b-1 by omega] at h₄
    refine ⟨_, Zig.step hS h₁ h₂ h₃ h₄ ?_ ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      repeat' first | constructor | apply hne <;> omega
    · refine Finset.disjoint_left.mpr ?_
      intro z hz hg
      obtain ⟨j,hj,hj',rfl⟩ := hm z hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with h|h|h|h <;> exact hne j (by omega) _ (by omega) (by omega) h
    · have hcard : ∀ x y z w : α, ({x,y,z,w} : Finset α).card ≤ 4 := by
        intro x y z w
        have h := Finset.card_insert_le x ({y,z,w} : Finset α)
        have g := Finset.card_insert_le y ({z,w} : Finset α)
        have t := Finset.card_insert_le z ({w} : Finset α)
        rw [Finset.card_singleton] at t
        omega
      exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (hcard _ _ _ _) hc).trans (by omega))
    · intro z hz
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with (h|h|h|h)|hg
      · exact ⟨a, by omega, by omega,h.symm⟩
      · exact ⟨b, by omega, by omega,h.symm⟩
      · exact ⟨a+1, by omega, by omega,h.symm⟩
      · exact ⟨b-1, by omega, by omega,h.symm⟩
      · obtain ⟨j,hj,hj',hj''⟩ := hm z hg
        exact ⟨j, by omega, by omega,hj''⟩
end Q404

namespace Q404
theorem robustZig {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop)
    (x y : α) (B : Finset α) (k : ℕ) (ν τ γ : ℝ)
    (hxy : x ≠ y) (hν : 0 < ν) (hτ : ν ≤ τ) (hγ : 2*τ ≤ γ)
    (hk : 1 ≤ (k:ℝ)*ν) (hb : (B.card:ℝ)+4*k+3 < ν*Fintype.card α)
    (ho : Robust E ν τ) (hi : Robust (flip E) ν τ) (hd : MinDegree E γ)
    (hd' : MinDegree (flip E) γ) :
    ∃ S, Zig E x y S ∧ S.card ≤ 4*k+2 ∧ Disjoint (S \ {x,y}) B := by
  let R := fun i : ℕ => if i % 2 = 0 then E else flip E
  obtain ⟨f, hx, hy, hf, he, ha⟩ := robustPath R x y B (4*k) ν τ γ hxy hν hτ hγ
    (by push_cast; linarith)
    (by push_cast; exact hb)
    (by intro i; unfold R; split <;> assumption)
    (by intro i; unfold R; split <;> assumption)
    (by intro i; unfold R; split; exact hd'; exact hd)
  obtain ⟨S,hS,hc,hm⟩ := zigSegment E f _ hf (by
    intro i h
    have h' := he i h
    unfold R at h'
    split_ifs at * <;> exact h') k 0 (4*k+1) rfl (by omega) le_rfl
  rw [hx,hy] at hS
  refine ⟨S,hS,hc, Finset.disjoint_left.mpr ?_⟩
  intro z hz
  obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨j,_,hj,rfl⟩ := hm z h
  by_cases h0 : j = 0
  · exact (hn (by simp [h0,hx])).elim
  by_cases ht : j = 4*k+1
  · exact (hn (by simp [ht,hy])).elim
  exact ha j (by omega) (by omega)
end Q404
#print axioms Q404.robustZig

