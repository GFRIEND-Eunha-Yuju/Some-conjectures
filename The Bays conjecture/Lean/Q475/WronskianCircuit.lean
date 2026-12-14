import Mathlib

/-! Connecting a minimal vanishing subsum by circuits over the constant field. -/

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {ι : Type*} [Fintype ι]

/-- If a relation on the first family fails on the second, some circuit
already detects the failure. Only the initial relation needs coefficients one. -/
private theorem detected_circuit (K : Type*) [Field K] [Algebra K F] (x y : ι → F)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i ≠ 0) :
    ∃ (n : ℕ) (e : Fin (n+1) → ι) (c : Fin (n+1) → K),
      Function.Injective e ∧ (∀ i, c i ≠ 0) ∧
      (∑ i, c i • x (e i)) = 0 ∧ (∑ i, c i • y (e i)) ≠ 0 ∧
      LinearIndependent K (fun i : Fin n => x (e i.succ)) := by
  classical
  let P : ℕ → Prop := fun m => ∃ (e : Fin m → ι) (c : Fin m → K),
    Function.Injective e ∧ (∑ i, c i • x (e i)) = 0 ∧ (∑ i, c i • y (e i)) ≠ 0
  have hex : ∃ m, P m := by
    let e := (Fintype.equivFin ι).symm
    refine ⟨Fintype.card ι, e, fun _ => 1, e.injective, ?_, ?_⟩
    · simpa only [one_smul] using (e.sum_comp x).trans hx
    · simpa only [one_smul] using (show ∑ i, y (e i) ≠ 0 from (e.sum_comp y).trans_ne hy)
  obtain ⟨m, hm, hmin⟩ : ∃ m, P m ∧ ∀ k, k < m → ¬ P k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  obtain ⟨e, c, he, hcx, hcy⟩ := hm
  cases m with
  | zero => simp at hcy
  | succ n =>
    -- A relation with a zero coefficient can be shortened by deleting that index.
    have cut (d : Fin (n+1) → K) (k : Fin (n+1)) (hk : d k = 0)
        (hd : (∑ i, d i • x (e i)) = 0) : (∑ i, d i • y (e i)) = 0 := by
      by_contra hy'
      rw [Fin.sum_univ_succAbove _ k, hk, zero_smul, zero_add] at hd hy'
      exact hmin n (Nat.lt_succ_self n) ⟨e ∘ k.succAbove, d ∘ k.succAbove,
        he.comp Fin.succAbove_right_injective, hd, hy'⟩
    refine ⟨n, e, c, he, fun i hi => hcy (cut c i hi hcx), hcx, hcy, ?_⟩
    by_contra hdep
    obtain ⟨a, ha, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
    let d : Fin (n+1) → K := Fin.cons 0 a
    have hdx : (∑ i, d i • x (e i)) = 0 := by
      simpa only [Fin.sum_univ_succ, d, Fin.cons_zero, Fin.cons_succ, zero_smul,
        zero_add] using ha
    have hdy := cut d 0 (by simp [d]) hdx
    have hdj : d j.succ ≠ 0 := by simpa [d] using hj
    let r := c j.succ / d j.succ
    have hz : c j.succ - r * d j.succ = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hdj).symm
    have hr : (∑ i, (c i - r * d i) • x (e i)) = 0 := by
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hcx,
        hdx, smul_zero, sub_zero]
    have hs := cut (fun i => c i - r * d i) j.succ hz hr
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hdy,
      smul_zero, sub_zero] at hs
    exact hcy hs

/-- A block with no proper vanishing subsum is connected by its constant-field
circuits. The tail of each circuit is independent and the indices are distinct. -/
theorem circuit_connected (x : ι → F) (_hx : ∀ i, x i ≠ 0)
    (hzero : ∑ i, x i = 0)
    (hmin : ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, x i ≠ 0)
    (R : ι → ι → Prop) (hR : Equivalence R)
    (hc : ∀ (n : ℕ) (e : Fin (n+1) → ι) (c : Fin (n+1) → K),
      Function.Injective e → (∀ i, c i ≠ 0) → (∑ i, c i • x (e i)) = 0 →
      LinearIndependent K (fun i : Fin n => x (e i.succ)) → ∀ i j, R (e i) (e j)) :
    ∀ i j, R i j := by
  classical
  intro i j
  by_contra h
  let y : ι → F := fun k => if R i k then x k else 0
  have hy : ∑ k, y k ≠ 0 := by
    change (∑ k, if R i k then x k else 0) ≠ 0
    rw [← Finset.sum_filter]
    refine hmin _ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR.refl i⟩⟩ ?_
    intro he
    exact h (Finset.mem_filter.mp (he.symm ▸ Finset.mem_univ j)).2
  obtain ⟨n, e, c, he, hne, hcx, hcy, hli⟩ := detected_circuit K x y hzero hy
  have hconn := hc n e c he hne hcx hli
  apply hcy
  by_cases hi : R i (e 0)
  · have hall (k) : R i (e k) := hR.trans hi (hconn 0 k)
    simpa only [y, ite_eq_left, hall] using hcx
  · have hnone (k) : ¬R i (e k) := fun hk => hi (hR.trans hk (hconn k 0))
    simp [y, hnone]

end Q475
