import Mathlib

open Finset

namespace Q404

theorem flowNeighborCount {h v b : ℕ} (hv : 2*h ≤ v) (hb : b < 2) (hpar : v % 2 + b = 1) :
    (Finset.univ.filter (fun i : Fin h => Nat.Prime (v+2*i.val+b+2))).card
      + Nat.primeCounting (v+1) = Nat.primeCounting (v+1+2*h) := by
  simp only [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [show v+1+2*h+1 = (v+1+1)+2*h by omega, Finset.range_add (v+1+1) (2*h),
      Finset.filter_union, Finset.card_union_of_disjoint]
  · rw [Nat.add_comm]
    congr 1
    apply Finset.card_bij (fun (i : Fin h) _ => v+1+1+(2*i.val+b))
    · intro i hi
      obtain ⟨_, hp⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr
        ⟨2*i.val+b, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
      convert hp using 1
      omega
    · intro a _ d _ had
      exact Fin.ext (by omega)
    · intro x hx
      obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
      have hj' := Finset.mem_range.mp hj
      change Nat.Prime (v+1+1+j) at hp
      have hodd := hp.eq_two_or_odd
      have heq : 2*(j/2)+b = j := by omega
      refine ⟨⟨j/2,by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · change Nat.Prime (v+2*(j/2)+b+2)
        convert hp using 1
        omega
      · change v+1+1+(2*(j/2)+b) = v+1+1+j
        rw [heq]
  · apply Finset.disjoint_left.mpr
    intro a ha hb'
    have ha' := mem_range.mp (mem_filter.mp ha).1
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp (mem_filter.mp hb').1
    change v+1+1+j < v+1+1 at ha'
    omega

end Q404
