import Base404
namespace Q404
open Equiv Equiv.Perm
variable {N h M : ℕ} (sz : 2*(h+M) ≤ N)
def mE (i : Fin M) : Fin N := ⟨2*(h+i.val)+1, by omega⟩
def mO (i : Fin M) : Fin N := ⟨2*(h+i.val), by omega⟩
theorem main_split (x : Fin N) (l : 2*h ≤ x.val) (r : x.val < 2*(h+M)) :
    (∃ i, x = mE sz i) ∨ ∃ i, x = mO sz i := by
  let i : Fin M := ⟨x.val / 2 - h, by omega⟩
  by_cases b : x.val % 2 = 1
  · left; exact ⟨i, Fin.ext (by simp only [mE,i]; omega)⟩
  · right; exact ⟨i, Fin.ext (by simp only [mO,i]; omega)⟩
variable (p : Perm (Fin M) × Perm (Fin M))
private theorem main_exists :
    ∃ g : Perm (Fin N), (∀ i, g (mE sz i) = mO sz (p.2 i)) ∧
      (∀ i, g (mO sz (p.1 i)) = mE sz i) ∧
      (∀ x : Fin N, x.val < 2*h ∨ 2*(h+M) ≤ x.val → g x = x) := by
  have ex : ∀ x : Fin N, ∃ y : Fin N,
      (∀ i, x = mE sz i → y = mO sz (p.2 i)) ∧
      (∀ i, x = mO sz (p.1 i) → y = mE sz i) ∧
      (x.val < 2*h ∨ 2*(h+M) ≤ x.val → y = x) := by
    intro x
    by_cases b : x.val < 2*h ∨ 2*(h+M) ≤ x.val
    · refine ⟨x, ?_, ?_, fun _ => rfl⟩
      · rintro i rfl; simp only [mE] at b; omega
      · rintro i rfl; simp only [mO] at b; omega
    rcases main_split sz x (by omega) (by omega) with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · refine ⟨mO sz (p.2 i), ?_, ?_, fun h => (b h).elim⟩
      · intro j e
        have : i = j := Fin.ext (by simp only [mE,Fin.mk.injEq] at e; omega)
        rw [this]
      · intro j e; simp only [mE,mO,Fin.mk.injEq] at e; omega
    · obtain ⟨i,rfl⟩ := p.1.surjective j
      refine ⟨mE sz i, ?_, ?_, fun h => (b h).elim⟩
      · intro j e; simp only [mE,mO,Fin.mk.injEq] at e; omega
      · intro j e
        have : i = j := p.1.injective (Fin.ext (by simp only [mO,Fin.mk.injEq] at e; omega))
        rw [this]
  choose f hf using ex
  have sur : Function.Surjective f := by
    intro x
    by_cases b : x.val < 2*h ∨ 2*(h+M) ≤ x.val
    · exact ⟨x,(hf x).2.2 b⟩
    rcases main_split sz x (by omega) (by omega) with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact ⟨_, (hf _).2.1 i rfl⟩
    · obtain ⟨i,rfl⟩ := p.2.surjective j
      exact ⟨_, (hf _).1 i rfl⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr sur, sur⟩,
    fun i => (hf _).1 i rfl, fun i => (hf _).2.1 i rfl, fun x => (hf x).2.2⟩
noncomputable def mainPerm : Perm (Fin N) := (main_exists sz p).choose
theorem mainPerm_E (i : Fin M) : mainPerm sz p (mE sz i) = mO sz (p.2 i) :=
  (main_exists sz p).choose_spec.1 i
theorem mainPerm_O (i : Fin M) : mainPerm sz p (mO sz (p.1 i)) = mE sz i :=
  (main_exists sz p).choose_spec.2.1 i
theorem mainPerm_fix (x : Fin N) (hx : x.val < 2*h ∨ 2*(h+M) ≤ x.val) : mainPerm sz p x = x :=
  (main_exists sz p).choose_spec.2.2 x hx
theorem mainPerm_injective : Function.Injective (mainPerm sz) := by
  intro a b e
  apply Prod.ext
  · apply Equiv.ext
    intro i
    have t := mainPerm_O sz a i
    rw [e, ← mainPerm_O sz b i] at t
    have u := (mainPerm sz b).injective t
    simp only [mO,Fin.mk.injEq] at u
    exact Fin.ext (by omega)
  · apply Equiv.ext
    intro i
    have t := mainPerm_E sz a i
    rw [e, mainPerm_E] at t
    simp only [mO,Fin.mk.injEq] at t
    exact Fin.ext (by omega)

theorem mainPerm_cycle {i j : Fin M} (hc : (p.1⁻¹*p.2).SameCycle i j) :
    (mainPerm sz p).SameCycle (mE sz i) (mE sz j) := by
  obtain ⟨n,rfl⟩ := hc.exists_nat_pow_eq
  clear hc
  induction n with
  | zero => rw [pow_zero]; exact SameCycle.rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    refine ih.trans ?_

    generalize ((p.1⁻¹*p.2)^n) i = x
    rw [← sameCycle_apply_left, mainPerm_E, ← sameCycle_apply_left]
    have ht := mainPerm_O sz p (p.1⁻¹ (p.2 x))
    rw [show p.1 (p.1⁻¹ (p.2 x)) = p.2 x from p.1.apply_symm_apply _] at ht
    rw [ht]
    exact SameCycle.rfl



theorem mainPerm_reps (sz' : N ≤ 2*(h+M)+1) (p : Perm (Fin M) × Perm (Fin M)) (R : Finset (Fin M)) (hr : ∀ x, ∃ y ∈ R, (p.1⁻¹*p.2).SameCycle x y)
    (last : Fin N) (hl : last.val+1=N) (hu : 2*h ≤ last.val) :
    ∃ T : Finset (Fin N), T.card ≤ R.card+1 ∧ last ∈ T ∧
    (∀ t ∈ T, (∃ i, t=mE sz i) ∨ t.val=2*(h+M)) ∧
    (∀ x : Fin N, 2*h ≤ x.val → ∃ t ∈ T, (mainPerm sz p).SameCycle x t) := by
  refine ⟨insert last (R.image (mE sz)), (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le 1), Finset.mem_insert_self .., ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with et | hx
    · subst t
      by_cases he : last.val = 2*(h+M)
      · exact Or.inr he
      rcases main_split sz last hu (by omega) with h1 | ⟨i,hi⟩
      · exact Or.inl h1
      simp only [hi,mO] at hl; omega
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact Or.inl ⟨i,rfl⟩
  · intro x hx
    by_cases b : 2*(h+M) ≤ x.val
    · have : x = last := Fin.ext (by omega)
      exact ⟨last, Finset.mem_insert_self .., this.sameCycle _⟩
    have ex : ∃ i, (mainPerm sz p).SameCycle x (mE sz i) := by
      rcases main_split sz x hx (by omega) with ⟨i,rfl⟩ | ⟨j,rfl⟩
      · exact ⟨i,SameCycle.rfl⟩
      obtain ⟨i,rfl⟩ := p.1.surjective j
      exact ⟨i, sameCycle_apply_left.mp ((mainPerm_O sz p i).sameCycle _)⟩
    obtain ⟨i,hi⟩ := ex
    obtain ⟨j,hj,hc⟩ := hr i
    exact ⟨mE sz j,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj),
      hi.trans (mainPerm_cycle sz p hc)⟩
end Q404


