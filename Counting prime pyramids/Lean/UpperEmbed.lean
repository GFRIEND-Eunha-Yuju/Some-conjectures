import UpperBulkBase
import DegreeBase

namespace Q404
open Finset

theorem embed (N : ℕ) (i : Fin (bulk N)) : 2*(reserve N+i.val) < N := by
  have hi := i.isLt
  unfold bulk at hi
  omega

private noncomputable def oddPart (N : ℕ) : Fin (bulk N) ↪ Fin N where
  toFun j := ⟨2*(reserve N+j.val)+1, by
    have hj := j.isLt
    unfold bulk at hj
    omega⟩
  inj' := by
    intro j k hjk
    apply Fin.ext
    have h := congrArg Fin.val hjk
    change 2*(reserve N+j.val)+1 = 2*(reserve N+k.val)+1 at h
    omega

theorem row_diff (N : ℕ) (i : Fin (bulk N)) :
    |(∑ j, (adj N i j : ℝ)) - (Guy.deg ⟨2*(reserve N+i.val),embed N i⟩ : ℝ)| ≤
      2*(reserve N:ℝ)+2 := by
  let S := univ.filter (fun j : Fin (bulk N) =>
    Nat.Prime (2*(reserve N+i.val)+2*(reserve N+j.val)+3))
  let T := univ.filter (fun k : Fin N => Nat.Prime (2*(reserve N+i.val)+k.val+2))
  let U := univ.filter (fun k : Fin N => k.val < 2*reserve N+2)
  have hS : (∑ j, (adj N i j : ℝ)) = (S.card : ℝ) := by
    simp [S, adj]
  have hsub : S.map (oddPart N) ⊆ T := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hk
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change Nat.Prime (2*(reserve N+i.val)+(2*(reserve N+j.val)+1)+2)
    rw [show 2*(reserve N+i.val)+(2*(reserve N+j.val)+1)+2 =
      2*(reserve N+i.val)+2*(reserve N+j.val)+3 by omega]
    exact (mem_filter.mp hj).2
  have hrev : T ⊆ S.map (oddPart N) ∪ U := by
    intro k hk
    rw [mem_union]
    by_cases hs : k.val < 2*reserve N+2
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,hs⟩)
    left
    have hpr := (mem_filter.mp hk).2
    have hodd : k.val % 2 = 1 := by
      by_contra he
      have hd : 2 ∣ 2*(reserve N+i.val)+k.val+2 := by omega
      rcases (Nat.dvd_prime hpr).mp hd with h|h <;> omega
    let j : Fin (bulk N) := ⟨k.val / 2 - reserve N, by unfold bulk; omega⟩
    have he : 2*(reserve N+j.val)+1 = k.val := by
      change 2*(reserve N+(k.val/2-reserve N))+1 = k.val
      omega
    refine mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _,?_⟩, Fin.ext he⟩
    rw [show 2*(reserve N+i.val)+2*(reserve N+j.val)+3 =
      2*(reserve N+i.val)+k.val+2 by omega]
    exact hpr
  have hU : U.card ≤ 2*reserve N+2 := by
    have h : U.image Fin.val ⊆ range (2*reserve N+2) := by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (mem_filter.mp hk).2
    simpa only [card_range, card_image_of_injective _ Fin.val_injective] using card_le_card h
  have hl : S.card ≤ T.card := by simpa using card_le_card hsub
  have hu := (card_le_card hrev).trans (card_union_le _ _)
  rw [card_map] at hu
  rw [hS]
  change |(S.card : ℝ) - T.card| ≤ _
  have h₁ : (S.card : ℝ) ≤ T.card := by exact_mod_cast hl
  have h₂ : (T.card : ℝ) ≤ S.card + (2*(reserve N:ℝ)+2) := by
    exact_mod_cast (show T.card ≤ S.card + (2*reserve N+2) by omega)
  exact abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α:=ℝ) (reserve N)]⟩

end Q404

