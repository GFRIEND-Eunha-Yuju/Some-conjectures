import Q474.Arithmetic.CodedResidue

/-! A single eventual period in the original index, and the full list
of its active residues. Both are computed from the original input. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective

def residuePeriod : List Residues → ℕ
  | [] => 1
  | x :: xs => x.1 * residuePeriod xs

theorem residuePeriod_pos (l : List Residues) (h : ∀ v ∈ l, 0 < v.1) :
    0 < residuePeriod l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons v l ih =>
    rw [List.forall_mem_cons] at h
    exact Nat.mul_pos h.1 (ih h.2)

theorem residuePeriod_dvd (l : List Residues) (v : Residues) (h : v ∈ l) :
    v.1 ∣ residuePeriod l := by
  induction l with
  | nil => exact (List.not_mem_nil h).elim
  | cons x l ih =>
    rw [residuePeriod]
    rcases List.mem_cons.mp h with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

def readResidue (w : ℕ) (l : List Residues) (n : ℕ) : Bool :=
  let v := l.getD (n % w) (1,[])
  decide (n / w % v.1 ∈ v.2)

def mergeResidues (w : ℕ) (l : List Residues) : Residues :=
  (w * residuePeriod l, (List.range (w * residuePeriod l)).filter (readResidue w l))

theorem readResidue_step {w : ℕ} (hw : 0 < w) (l : List Residues) (he : w = l.length) (n : ℕ) :
    readResidue w l (n + w * residuePeriod l) = readResidue w l n := by
  have hr := Nat.mod_lt n hw
  have hl : n % w < l.length := hr.trans_eq he
  have hm : l.getD (n % w) (1,[]) ∈ l := by
    simp [List.getD_eq_getElem?_getD,hl]
  obtain ⟨k,hk⟩ := residuePeriod_dvd l _ hm
  unfold readResidue
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hw, hk]
  simp only [Nat.add_mul_mod_self_left]

theorem mergeResidues_correct {w : ℕ} (hw : 0 < w) {l : List Residues} (P : ℕ → Prop)
    (h : List.Forall₂ (fun r v => ResidueSpec (fun m => P (w * m + r)) v) (List.range w) l) :
    ResidueSpec P (mergeResidues w l) := by
  have hpos : 0 < residuePeriod l := by
    apply residuePeriod_pos
    intro v hv
    obtain ⟨_,_,hp⟩ := (match_of_forall₂ h).2 v hv
    exact hp.1
  have he : w = l.length := by simpa using List.Forall₂.length_eq h
  have hc (r : Fin w) : ∃ N, ∀ m ≥ N,
      P (w * m + r.val) ↔ m % (l.getD r.val (1,[])).1 ∈ (l.getD r.val (1,[])).2 := by
    have hr : r.val < (List.range w).length := by simpa using r.isLt
    have hl : r.val < l.length := r.isLt.trans_eq he
    simpa [List.getD_eq_getElem?_getD,hl] using (List.forall₂_iff_get.mp h).2 r.val hr hl |>.2.2
  choose b hb using hc
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨Nat.mul_pos hw hpos,fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1,
    B * w,fun n hn => ?_⟩
  have hr := Nat.mod_lt n hw
  have hm : B ≤ n / w := (Nat.le_div_iff_mul_le hw).mpr hn
  have hs := hb ⟨n % w,hr⟩ (n / w)
    ((hB (Set.mem_range_self (f := b) ⟨n % w,hr⟩)).trans hm)
  rw [Nat.add_comm (w * (n / w)),Nat.mod_add_div] at hs
  have ht := sample_period (f := readResidue w l) (c := 0) (Nat.mul_pos hw hpos)
    (fun m _ => readResidue_step hw l he m) (Nat.zero_le n)
  rw [Nat.mul_zero,Nat.add_zero] at ht
  simp only [mergeResidues,List.mem_filter,List.mem_range,
    and_iff_right (Nat.mod_lt n (Nat.mul_pos hw hpos))]
  rw [ht]
  simp only [readResidue,decide_eq_true_eq]
  exact hs

theorem effective_residuePeriod : Eff residuePeriod := by
  eff_list_induction v l ih <;> rw [residuePeriod] <;> eff

theorem effective_global_residue :
    Can (INPUT input : QuotientInput, ALL q : SimpleInput input,
      FIND v : Residues, ResidueSpec (quotientTruth (placeSupport q.z) q.p.F q.p.G) v) := by
  eff_intro input q
  eff_obtain l hl := effective_tail_table input q
  · eff
  eff_have : getE (autoStep input.1 1)
  · unfold autoStep
    eff_apply effective_torsionStep _ _ <;> eff
  eff_have : getE (residuePeriod l)
  · eff_apply effective_residuePeriod l
    eff
  eff_use mergeResidues (autoStep input.1 1) l
  · unfold mergeResidues readResidue
    eff
  · exact mergeResidues_correct (autoStep_spec q.p.hgen q.p.hr Nat.zero_lt_one).1 _ hl

theorem coded_global_residue :
    ∃ f : QuotientInput → Part Residues, Partrec f ∧
      ∀ input (q : SimpleInput input), ∃ v ∈ f input,
        ResidueSpec (quotientTruth (placeSupport q.z) q.p.F q.p.G) v :=
  (can_param_iff_partrec SimpleInput (fun _ q v =>
    ResidueSpec (quotientTruth (placeSupport q.z) q.p.F q.p.G) v)).mp effective_global_residue

end Q474.Arithmetic.StackField
