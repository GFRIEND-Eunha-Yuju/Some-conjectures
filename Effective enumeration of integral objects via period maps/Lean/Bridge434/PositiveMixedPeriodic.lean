import PositiveMixedTube
import PositiveMixedOpen

namespace Positive
set_option maxHeartbeats 1800000

theorem mixed_periodic {r : Type} [Fintype r] [DecidableEq r] {J : Set r} {E : Type}
    (f : MixedTube J → E)
    (h : ∀ i : J, ∀ z w : MixedTube J, w.val = z.val + Pi.single i.val 1 → f w = f z)
    (z w : MixedTube J) (he : mixedExp J z.val = mixedExp J w.val) : f z = f w := by
  classical
  have step (x : MixedTube J) (i : r) (k : ℕ) (hk : i ∉ J → k = 0) :
      ∃ y : MixedTube J, y.val = x.val + Pi.single i (k : ℂ) ∧ f y = f x := by
    by_cases hi : i ∈ J
    · induction k with
      | zero => exact ⟨x,by simp,rfl⟩
      | succ k ih =>
        obtain ⟨y,hy,hyf⟩ := ih (fun hn => (hn hi).elim)
        have good : ∀ j : r, (j ∈ J → 0 < ((y.val + (Pi.single i 1 : r → ℂ) : r → ℂ) j).im) ∧
            (j ∉ J → ‖(y.val + (Pi.single i 1 : r → ℂ) : r → ℂ) j‖ < 1) := by
          intro j
          by_cases hj : j = i
          · subst j
            exact ⟨fun _ => by simpa using (y.property i).1 hi,fun hn => (hn hi).elim⟩
          · simpa [hj] using y.property j
        refine ⟨⟨y.val + (Pi.single i 1 : r → ℂ),good⟩,?_,
          (h ⟨i,hi⟩ y ⟨y.val + (Pi.single i 1 : r → ℂ),good⟩ rfl).trans hyf⟩
        change y.val + (Pi.single i 1 : r → ℂ) = _
        rw [hy,Nat.cast_succ,Pi.single_add,add_assoc]
    · exact ⟨x,by simp [hk hi],rfl⟩
  have shift (x : MixedTube J) (p : r → ℕ) (hp : ∀ i, i ∉ J → p i = 0) :
      ∃ y : MixedTube J, y.val = x.val + (fun i => (p i : ℂ)) ∧ f y = f x := by
    rw [show (fun i => (p i : ℂ)) = ∑ i, Pi.single i (p i : ℂ) by ext; simp]
    induction (Finset.univ (α := r)) using Finset.induction_on generalizing x with
    | empty => exact ⟨x,by simp,rfl⟩
    | @insert i s hi ih =>
      obtain ⟨y,hy,hyf⟩ := step x i (p i) (hp i)
      obtain ⟨v,hv,hvf⟩ := ih y
      exact ⟨v,by rw [hv,hy,Finset.sum_insert hi,add_assoc],hvf.trans hyf⟩
  obtain ⟨hin,hout⟩ := mixedExp_eq_iff.mp he
  have dif (i : r) : ∃ k : ℤ, z.val i = w.val i + k ∧ (i ∉ J → k = 0) := by
    by_cases hi : i ∈ J
    · obtain ⟨k,hk⟩ := hin i hi
      exact ⟨k,hk,fun hn => (hn hi).elim⟩
    · exact ⟨0,by simp [hout i hi],fun _ => rfl⟩
  choose k hk hk0 using dif
  obtain ⟨a,ha,haf⟩ := shift z (fun i => (-k i).toNat) (fun i hi => by simp [hk0 i hi])
  obtain ⟨b,hb,hbf⟩ := shift w (fun i => (k i).toNat) (fun i hi => by simp [hk0 i hi])
  have hab : a = b := by
    apply Subtype.ext
    rw [ha,hb]
    funext i
    rw [Pi.add_apply,Pi.add_apply,hk,add_assoc]
    congr 1
    exact_mod_cast (sub_eq_iff_eq_add.mp (Int.toNat_sub_toNat_neg _)).symm
  exact haf.symm.trans ((congrArg f hab).trans hbf)

#print axioms mixed_periodic
end Positive
