import Q475.DenominatorBase

namespace Q475

/-- Group a vanishing sum of eigenfunctions by eigenvalue. Subtracting
one scalar multiple from the translated sum removes an unwanted term. -/
private theorem eigenvalue_subsum {A X : Type} (T : X → X) (c : A → ℂ)
    (a : ℂ) (S : Finset A) (f : A → X → ℂ)
    (heigen : ∀ i x, f i (T x) = c i * f i x)
    (hsum : ∀ x, (∑ i ∈ S, f i x) = 0) :
    ∀ x, (∑ i ∈ S with c i = a, f i x) = 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases h : ∀ i ∈ S, c i = a
    · rw [Finset.filter_true_of_mem h]
      exact hsum
    push Not at h
    obtain ⟨j, hj, hja⟩ := h
    let g := fun (i : A) (x : X) => (c i - c j) * f i x
    have hg (i : A) (x : X) : g i (T x) = c i * g i x := by
      unfold g
      rw [heigen, mul_left_comm]
    have hzero (x : X) : (∑ i ∈ S.erase j, g i x) = 0 := by
      have hall : (∑ i ∈ S, g i x) = 0 := by
        calc
          _ = ∑ i ∈ S, (f i (T x) - c j * f i x) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            unfold g
            rw [heigen, sub_mul]
          _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
            hsum (T x), hsum x, mul_zero, sub_zero]
      rw [← Finset.add_sum_erase _ _ hj] at hall
      have hj0 : g j x = 0 := by simp [g]
      rwa [hj0, zero_add] at hall
    have hfilter : (S.erase j).filter (fun i => c i = a) =
        S.filter (fun i => c i = a) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun hi => ⟨hi.1.2, hi.2⟩, fun hi =>
        ⟨⟨fun e => hja (e ▸ hi.2), hi.1⟩, hi.2⟩⟩
    intro x
    have hsmall := ih (S.erase j) (Finset.erase_ssubset hj) g hg hzero x
    rw [hfilter] at hsmall
    apply (mul_eq_zero.mp (show (a - c j) * (∑ i ∈ S with c i = a, f i x) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr hja.symm)
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) hsmall
    intro i hi
    unfold g
    rw [(Finset.mem_filter.mp hi).2]

/-- A pure stabilizing translation has equal character values throughout
every minimal relation on V. -/
theorem stabilizer_blocks {n : ℕ} (V : Set (Point n)) (b : ExpBlock n)
    (hb : b.MinimalOn V) (z : Fin n → ℂ) (hz : z ∈ pureStabilizer V) :
    ∀ u ∈ b.support, ∀ w ∈ b.support, character u z = character w z := by
  classical
  let T : V → V := fun p => ⟨(p.val.1, z * p.val.2), (hz.2 p.val).mp p.property⟩
  let f := fun (u : Fin n → ℤ) (p : V) => b.term p.val u
  have heigen (u : Fin n → ℤ) (p : V) : f u (T p) = character u z * f u p := by
    simp only [f, T, ExpBlock.term, character, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
    ring
  intro u hu w hw
  by_contra h
  let R := b.support.filter fun v => character v z = character u z
  have hR : R ⊂ b.support := by
    refine ⟨Finset.filter_subset _ _, fun hsub => h ?_⟩
    exact (Finset.mem_filter.mp (hsub hw)).2.symm
  apply hb.2.2.2 R hR ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  funext p
  exact eigenvalue_subsum T (fun v => character v z) (character u z)
    b.support f heigen hb.2.2.1 p

end Q475
