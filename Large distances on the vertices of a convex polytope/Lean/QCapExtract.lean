import Mathlib

namespace ELV

/-- A spanning infinite subset contains a spanning configuration of every
cardinality at least the dimension plus one. -/
theorem capExtract (d n : ℕ) (hn : d < n) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hi : S.Infinite) (hs : affineSpan ℝ S = ⊤) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective p ∧
      (∀ i, p i ∈ S) ∧ affineSpan ℝ (Set.range p) = ⊤ := by
  classical
  obtain ⟨s, hsub, b, hb⟩ := AffineBasis.exists_affine_subbasis hs
  letI := b.setFinite.fintype
  have hc : s.encard ≤ (n : ℕ∞) := by
    rw [← Set.coe_fintypeCard s, b.card_eq_finrank_add_one, finrank_euclideanSpace, Fintype.card_fin]
    exact Nat.cast_le.mpr hn
  obtain ⟨t, hst, ht, htn⟩ := Set.exists_superset_subset_encard_eq hsub hc
    (by rw [hi.encard_eq]; exact le_top)
  letI := (Set.finite_of_encard_eq_coe htn).fintype
  let e := (Fintype.equivFinOfCardEq (ENat.natCast_inj.mp ((Set.coe_fintypeCard t).trans htn))).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => ht (e i).property, ?_⟩
  apply top_unique
  rw [← b.tot]
  apply affineSpan_mono
  rw [hb, Subtype.range_coe]
  intro x hx
  exact ⟨e.symm ⟨x, hst hx⟩, by simp⟩

end ELV
