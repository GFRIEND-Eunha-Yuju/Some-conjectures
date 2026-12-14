module

public import Q472Search.Height
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-! Compare the absolute projective height with the sum of the heights of ratios. -/

namespace Q472Search

open OAI.NumberTheory.Transcendence

private theorem sum_index_heights {ι : Type} [DecidableEq ι]
    (f : ι → ℝ) (xs : List ι) (h : xs.Nodup) :
    (xs.map f).sum = ∑ j ∈ xs.toFinset, f j := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp h
    have hmem : a ∉ xs.toFinset := by simpa only [List.mem_toFinset] using ha
    rw [List.map_cons, List.sum_cons, ih hxs, List.toFinset_cons, Finset.sum_insert hmem]

/-- The distinguished coordinate contributes zero after normalization.
Each other index contributes once, even when several values coincide. -/
public theorem projective_le {K ι : Type} [Field K] [NumberField K] [DecidableEq ι]
    (t : ι → Kˣ) (b : Finset ι) (i : ι) (hi : i ∈ b) :
    Height.logHeight (fun j : ↥b => (t j.val : K)) / (Module.finrank ℚ K : ℝ) ≤
      totalHeight (((b.erase i).toList.map fun j => (t j : K)).map fun x => x / (t i : K)) := by
  have hr := Set.finite_range (fun j : ↥b => (t j.val : K))
  rw [← Arith.projectiveHeight_eq hr,
    ← Arith.affineHeight_ratios hr (i := ⟨i, hi⟩) (t i).ne_zero]
  refine (Arith.affineHeight_le_sum _).trans_eq ?_
  change (∑ j : ↥b, Arith.height ((t j.val : K) / (t i : K))) = _
  rw [← Finset.attach_eq_univ,
    Finset.sum_attach b (fun j => Arith.height ((t j : K) / (t i : K))),
    ← Finset.add_sum_erase b _ hi, div_self (t i).ne_zero, Arith.height_one, zero_add]
  have hfull : (b.erase i).toList.toFinset = b.erase i := by ext j; simp
  simp only [totalHeight, List.map_map, Function.comp_def]
  rw [sum_index_heights _ _ (Finset.nodup_toList _), hfull]

end Q472Search
