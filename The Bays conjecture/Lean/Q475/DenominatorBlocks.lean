import Q475.DenominatorBase

namespace Q475

variable {n : ℕ}

private theorem translated_term (b : ExpBlock n) (z : Fin n → ℂ) (p : Point n)
    (u : Fin n → ℤ) :
    b.term (p.1, z * p.2) u = b.term p u * character u z := by
  simp only [ExpBlock.term, character, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
  ring

/-- Split a vanishing sum whenever a proper nonempty subsum vanishes on V.
On each remaining support the translation acts by one scalar. -/
private theorem translated_subsum (V : Set (Point n)) (b : ExpBlock n) (z : Fin n → ℂ)
    (heq : ∀ T ⊆ b.support, (ExpBlock.mk T b.coeff).MinimalOn V →
      ∀ u ∈ T, ∀ w ∈ T, character u z = character w z)
    (p : V) (R : Finset (Fin n → ℤ)) (hR : R ⊆ b.support)
    (hz : ∀ q : V, (∑ u ∈ R, b.term q.val u) = 0) :
    (∑ u ∈ R, b.term (p.val.1, z * p.val.2) u) = 0 := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hsplit : ∃ T : Finset (Fin n → ℤ), T ⊂ R ∧ T.Nonempty ∧
        (fun q : V => ∑ u ∈ T, b.term q.val u) = 0
    · obtain ⟨T, hT, ht, he⟩ := hsplit
      have heT (q : V) : (∑ u ∈ T, b.term q.val u) = 0 := congrFun he q
      have hd (q : V) : (∑ u ∈ R \ T, b.term q.val u) = 0 := by
        rw [Finset.sum_sdiff_eq_sub hT.1, hz q, heT q, sub_zero]
      rw [← Finset.sum_sdiff hT.1,
        ih (R \ T) (Finset.sdiff_ssubset hT.1 ht)
          (fun _ hu => hR (Finset.mem_sdiff.mp hu).1) hd,
        ih T hT (fun _ hu => hR (hT.1 hu)) heT, add_zero]
    rcases R.eq_empty_or_nonempty with hr | hr
    · simp [hr]
    obtain ⟨w, hw⟩ := hr
    have hconstant : ∀ u ∈ R, character u z = character w z := by
      by_cases hs : ∃ v, R = {v}
      · obtain ⟨v, rfl⟩ := hs
        intro u hu
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
      have hm : (ExpBlock.mk R b.coeff).MinimalOn V := by
        refine ⟨⟨w, hw⟩, ?_, hz, fun T hT ht he => hsplit ⟨T, hT, ht, he⟩⟩
        intro u hu he
        have huR : ({u} : Finset (Fin n → ℤ)) ⊂ R :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.singleton_subset_iff.mpr hu, fun e => hs ⟨u, e.symm⟩⟩
        refine hsplit ⟨{u}, huR, Finset.singleton_nonempty u, ?_⟩
        funext q
        rw [Finset.sum_singleton]
        exact congrFun he q
      exact fun u hu => heq R hR hm u hu w hw
    calc
      _ = ∑ u ∈ R, b.term p.val u * character w z := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [translated_term, hconstant u hu]
      _ = 0 := by rw [← Finset.sum_mul, hz p, zero_mul]

/-- The minimal subblocks of a defining family detect every pure translation
that acts by a scalar on each such subblock. -/
theorem denominator_blocks (V : Set (Point n)) (ht : Toric V) (hc : ExpClosed V) :
    ∃ B : Finset (ExpBlock n), (∀ b ∈ B, b.MinimalOn V) ∧
      (∀ z : Fin n → ℂ, (∀ i, z i ≠ 0) →
        (∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support, character u z = character w z) →
        z ∈ pureStabilizer V) := by
  classical
  obtain ⟨E, hE⟩ := hc
  let B := (E.biUnion fun b => b.support.powerset.image
    (fun T => ExpBlock.mk T b.coeff)).filter fun c => c.MinimalOn V
  refine ⟨B, fun b hb => (Finset.mem_filter.mp hb).2, ?_⟩
  have hforward (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0)
      (heq : ∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support, character u z = character w z)
      (p : V) : (p.val.1, z * p.val.2) ∈ V := by
    apply (hE _ (fun i => mul_ne_zero (hz i) (ht p i))).mpr
    intro b hb
    refine translated_subsum V b z ?_ p b.support (Finset.Subset.refl _)
      (fun q => (hE q.val (ht q)).mp q.property b hb)
    intro T hT hm
    apply heq (ExpBlock.mk T b.coeff)
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨b, hb,
      Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr hT, rfl⟩⟩, hm⟩
  intro z hz heq
  refine ⟨hz, fun p => ⟨fun hp => hforward z hz heq ⟨p, hp⟩, ?_⟩⟩
  intro hp
  have hinv (u : Fin n → ℤ) : character u z⁻¹ = (character u z)⁻¹ := by
    simp only [character, Pi.inv_apply, inv_zpow, Finset.prod_inv_distrib]
  have hi : ∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support,
      character u z⁻¹ = character w z⁻¹ := by
    intro b hb u hu w hw
    rw [hinv, hinv, heq b hb u hu w hw]
  have hback : (p.1, z⁻¹ * (z * p.2)) ∈ V :=
    hforward z⁻¹ (fun i => inv_ne_zero (hz i)) hi ⟨_, hp⟩
  have hcancel : z⁻¹ * (z * p.2) = p.2 := by
    funext i
    simp only [Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_left₀ (hz i)]
  rw [hcancel] at hback
  exact hback

end Q475
