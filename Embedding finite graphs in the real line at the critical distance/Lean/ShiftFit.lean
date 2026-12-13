import Base
namespace EES
open Classical Finset
variable {V : Type} [Fintype V]

private theorem shiftAux {d s t : ℝ} (hs : - (d+1) < s ∧ s < d+1)
    (ht : -(d+1) ≤ t ∧ t ≤ d+1)
    (h : t = s ∨ t = s + (d+1) ∨ t = s - (d+1)) :
    (t = 0 → s = 0) ∧ (1 ≤ |s| ∧ |s| ≤ d → 1 ≤ |t| ∧ |t| ≤ d) := by
  constructor
  · intro e
    rcases h with h|h|h <;> linarith
  · simp only [abs_le, le_abs]
    rintro ⟨hs'|hs',hl,hr⟩ <;> rcases h with h|h|h <;> constructor
    all_goals first | (left; linarith) | (right; linarith) | (constructor <;> linarith)

theorem shiftFit (G : SimpleGraph V) (d : ℝ) (hd : 1 < d) (hf : Fails G d)
    (x : V → ℝ) (hx : ∀ u, 0 ≤ x u ∧ x u < d+1)
    (he : ∀ u v, G.Adj u v → 1 ≤ |x u - x v| ∧ |x u - x v| ≤ d) :
    (Finset.univ.image x).card + 2 ≤ Fintype.card V := by
  by_contra h
  have hn : ¬ Function.Injective x := fun hi => hf.2 ⟨x,hi,he⟩
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,e,hab⟩ := hn
  have hi : Set.InjOn x (↑(univ.erase a) : Set V) := by
    apply card_image_iff.mp
    have hin : univ.image x ⊆ (univ.erase a).image x := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      by_cases H : i = a
      · subst i
        exact mem_image.mpr ⟨b,by simp [Ne.symm hab], e.symm⟩
      exact mem_image.mpr ⟨i,by simp [H],rfl⟩
    have hl := card_le_card hin
    have hu := card_image_le (s := univ.erase a) (f := x)
    have hc := card_erase_of_mem (mem_univ a)
    rw [card_univ] at hc
    omega
  let y := fun i => if i = a ∨ x i < x a then x i - x a + (d+1) else x i - x a
  have yr (i) : 0 ≤ y i ∧ y i ≤ d+1 ∧ (y i = d+1 → i = a) := by
    dsimp [y]
    split
    · rename_i H
      rcases H with H|H
      · subst i
        simp [show 0 ≤ d + 1 by linarith]
      constructor
      · linarith [(hx i).1,(hx a).2]
      exact ⟨by linarith, fun h' => by linarith⟩
    · rename_i H
      push Not at H
      exact ⟨by linarith [H.2], by linarith [(hx i).2,(hx a).1],
        fun h' => by linarith [(hx i).2,(hx a).1]⟩
  have yd (u v : V) : y u - y v = x u - x v ∨
      y u - y v = x u - x v + (d+1) ∨ y u - y v = x u - x v - (d+1) := by
    dsimp [y]
    split <;> split
    · left; ring
    · right; left; ring
    · right; right; ring
    · left; ring
  have aux (u v : V) := shiftAux (d := d) (s := x u - x v) (t := y u - y v)
    (by constructor <;> linarith [hx u,hx v])
    (by constructor <;> linarith [(yr u).1,(yr v).1,(yr u).2.1,(yr v).2.1]) (yd u v)
  apply hf.2
  refine ⟨y,?_,fun u v huv => (aux u v).2 (he u v huv)⟩
  intro u v huv
  have ya : y a = d+1 := by simp [y]
  by_cases hu : u = a
  · exact hu.trans ((yr v).2.2 (huv.symm.trans ((congrArg y hu).trans ya))).symm
  by_cases hv : v = a
  · exact ((yr u).2.2 (huv.trans ((congrArg y hv).trans ya))).trans hv.symm
  exact hi (by simp [hu]) (by simp [hv])
    (sub_eq_zero.mp ((aux u v).1 (sub_eq_zero.mpr huv)))
end EES
