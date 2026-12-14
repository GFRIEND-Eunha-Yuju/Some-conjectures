import Q474.Arithmetic.FromCounts

/-! Removing places where polynomial prefactors vanish modulo the prime.
Only the truncated weight of the deleted places is charged to the gap. -/
namespace Q474.Arithmetic
open IsDedekindDomain Finset
variable {K A : Type*} [Field K] [CommRing A] [IsDedekindDomain A]
  [Algebra A K] [IsFractionRing A K] {n : ℕ}

theorem BranchCounts.discard (B : BranchCounts A K n)
    (good : HeightOneSpectrum A → Bool) (allowance : ℝ)
    (hbad : (∑ v ∈ B.V.filter (fun v => ¬ good v = true), B.weight v) ≤ allowance)
    (hgap : ∀ i, 2 * (B.loss + allowance + B.cost) < B.height i) :
    ∃ D : BranchCounts A K n, D.z = B.z ∧ D.V = B.V.filter (fun v => good v = true) := by
  let ord := fun (v : HeightOneSpectrum A) (i : Fin n) =>
    ((Counter.placeOrder v K).ord (B.z i)).toNat
  let mass := fun v => ((∑ j, ord v j : ℕ) : ℝ) * B.weight v
  let hit := fun v => if 0 < ∑ j, ord v j then B.weight v else 0
  let U := B.V.filter (fun v => good v = true)
  let W := B.V.filter (fun v => ¬ good v = true)
  have split_mass (f : HeightOneSpectrum A → ℝ) :
      (∑ v ∈ U, f v) + (∑ v ∈ W, f v) = ∑ v ∈ B.V, f v :=
    sum_filter_add_sum_filter_not B.V (fun v => good v = true) f
  have hw (v : HeightOneSpectrum A) (hv : v ∈ W) : 0 ≤ B.weight v :=
    B.hw v (mem_filter.mp hv).1
  have hrem : 0 ≤ (∑ v ∈ W, mass v) + B.remainder :=
    add_nonneg (sum_nonneg fun v hv => mul_nonneg (Nat.cast_nonneg _) (hw v hv)) B.hr
  refine ⟨⟨U, B.z, B.weight, B.height, (∑ v ∈ W, mass v) + B.remainder,
    B.total, B.cost, B.loss + allowance, fun v hv => B.hw v (mem_filter.mp hv).1,
    fun v hv => B.hint v (mem_filter.mp hv).1, hrem, ?_, ?_, ?_, hgap⟩, rfl, rfl⟩
  · intro i
    let term := fun v => (ord v i : ℝ) * B.weight v
    have hle : (∑ v ∈ W, term v) ≤ ∑ v ∈ W, mass v := by
      refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_right ?_ (hw v hv)
      have hs : ord v i ≤ ∑ j, ord v j :=
        single_le_sum (f := ord v) (fun _ _ => Nat.zero_le _) (mem_univ _)
      exact_mod_cast hs
    change B.height i ≤ (∑ v ∈ U, term v) + ((∑ v ∈ W, mass v) + B.remainder)
    apply (B.hpart i).trans
    change (∑ v ∈ B.V, term v) + B.remainder ≤ _
    rw [← split_mass term, ← add_assoc]
    exact add_le_add (add_le_add le_rfl hle) le_rfl
  · change (∑ v ∈ U, mass v) + ((∑ v ∈ W, mass v) + B.remainder) ≤ _
    rw [← add_assoc, split_mass]
    exact B.hfull
  · have hle : (∑ v ∈ W, hit v) ≤ allowance := by
      refine le_trans (sum_le_sum ?_) hbad
      intro v hv
      unfold hit
      split
      · exact le_rfl
      · exact hw v hv
    change B.total ≤ (∑ v ∈ U, hit v) + (B.loss + allowance)
    apply B.hglobal.trans
    change (∑ v ∈ B.V, hit v) + B.loss ≤ _
    rw [← split_mass hit]
    linarith only [hle]

end Q474.Arithmetic
