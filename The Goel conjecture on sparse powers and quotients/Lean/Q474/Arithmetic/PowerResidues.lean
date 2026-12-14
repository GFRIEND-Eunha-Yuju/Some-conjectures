import Q474.Arithmetic.PowerRows
import Q474.Arithmetic.InfiniteHits

/-! Extract the eventual residues and the infinitude decision for powers. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
variable {input : PisotInput} {p : PowerInstance input} {l : RootRows}

def rootResidues (l : RootRows) : Residues :=
  (l.length,(List.range l.length).filter (fun j => decide (l.getD j none ≠ none)))

theorem PowerTable.length (h : PowerTable input p l) :
    autoStep input.1 input.2.1 = l.length := by
  simpa using List.Forall₂.length_eq h

theorem PowerTable.row (h : PowerTable input p l) (r : ℕ) (hr : r < l.length) :
    PowerRow p r (l.getD r none) := by
  have hu : r < (List.range (autoStep input.1 input.2.1)).length := by
    simpa [h.length] using hr
  simpa [List.getD_eq_getElem?_getD,hr] using (List.forall₂_iff_get.mp h).2 r hu hr

theorem PowerTable.spec (h : PowerTable input p l) :
    ResidueSpec (fun n => ∃ y : p.K, y ^ input.2.1 = seriesValue p.F n) (rootResidues l) := by
  have hw := (autoStep_spec p.hgen p.hr p.hd).1.trans_eq h.length
  have hc (r : Fin l.length) : ∃ N, ∀ m ≥ N,
      (∃ y : p.K, y ^ input.2.1 = seriesValue p.F (l.length * m + r.val)) ↔
      l.getD r.val none ≠ none := by
    rcases h.row r.val r.isLt with ⟨hv,M,hM⟩ | ⟨cs,s,hv,_,hs⟩
    · rw [h.length] at hM
      exact ⟨M,fun m hm => ⟨fun hy => ((hM m hy).not_ge hm).elim,fun he => (he hv).elim⟩⟩
    · obtain ⟨_,hs⟩ := hs
      rw [h.length] at hs
      exact ⟨0,fun m _ => ⟨fun _ => by rw [hv]; simp,fun _ => ⟨_,hs m⟩⟩⟩
  choose b hb using hc
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨hw,fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1,
    B * l.length,fun n hn => ?_⟩
  have hr := Nat.mod_lt n hw
  have hm : B ≤ n / l.length := (Nat.le_div_iff_mul_le hw).mpr hn
  have hs := hb ⟨n % l.length,hr⟩ (n / l.length)
    ((hB (Set.mem_range_self (f := b) ⟨n % l.length,hr⟩)).trans hm)
  rw [Nat.add_comm (l.length * (n / l.length)),Nat.mod_add_div] at hs
  simp only [rootResidues,List.mem_filter,List.mem_range,and_iff_right hr,decide_eq_true_eq]
  exact hs

theorem effective_power_infinite :
    Can (INPUT input : PisotInput, ALL p : PowerInstance input,
      FIND b : Bool, b = true ↔
        Set.Infinite {n | ∃ y : p.K, y ^ input.2.1 = seriesValue p.F n}) := by
  eff_intro input p
  eff_obtain l hl := effective_power_table input p
  · eff
  eff_use decide ((rootResidues l).2 ≠ [])
  · unfold rootResidues
    eff
  · rw [decide_eq_true_eq, residue_infinite_iff hl.spec]

theorem coded_power_infinite :
    ∃ f : PisotInput → Part Bool, Partrec f ∧
      ∀ input (p : PowerInstance input), ∃ b ∈ f input, b = true ↔
        Set.Infinite {n | ∃ y : p.K, y ^ input.2.1 = seriesValue p.F n} :=
  (can_param_iff_partrec PowerInstance (fun input p b => b = true ↔
    Set.Infinite {n | ∃ y : p.K, y ^ input.2.1 = seriesValue p.F n})).mp effective_power_infinite

end Q474.Arithmetic.StackField
