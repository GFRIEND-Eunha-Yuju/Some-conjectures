import CechCover

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech
universe u v
set_option synthInstance.maxSize 1000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} {X : ι → Scheme.{u}} {S U : Scheme.{u}} [CompactSpace S]
    (p : ∀ i, X i ⟶ S)

theorem finite_etale_subcover (he : ∀ i, Etale (p i))
    (hs : ∀ s : S, ∃ i, ∃ x : X i, p i x = s) :
    ∃ I : Finset ι, ∀ s : S, ∃ i ∈ I, ∃ x : X i, p i x = s := by
  have ho (i : ι) : IsOpen (Set.range (p i)) := by
    have : Etale (p i) := he i
    exact (p i).isOpenMap.isOpen_range
  have hc : Set.univ ⊆ ⋃ i, Set.range (p i) := by
    intro s _
    exact Set.mem_iUnion.mpr (hs s)
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover (fun i => Set.range (p i)) ho hc
  refine ⟨I, fun s => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI (Set.mem_univ s))
  obtain ⟨hi, hx⟩ := Set.mem_iUnion.mp hi
  exact ⟨i, hi, hx⟩

theorem finite_coproduct_cover (he : ∀ i, Etale (p i))
    (hs : ∀ s : S, ∃ i, ∃ x : X i, p i x = s)
    (q : U ⟶ S) (f : ∀ i, X i ⟶ U) (hf : ∀ i, f i ≫ q = p i) :
    ∃ I : Finset ι, (∀ s : S, ∃ i ∈ I, ∃ x : X i, p i x = s) ∧
      Etale (Sigma.desc (fun i : I => p i.val)) ∧
      Surjective (Sigma.desc (fun i : I => p i.val)) ∧
      ∃! g : (∐ fun i : I => X i.val) ⟶ U,
        g ≫ q = Sigma.desc (fun i : I => p i.val) ∧
        ∀ i : I, Sigma.ι (fun j : I => X j.val) i ≫ g = f i.val := by
  obtain ⟨I, hI⟩ := finite_etale_subcover p he hs
  have h : ∀ s : S, ∃ i : I, ∃ x : X i.val, p i.val x = s := by
    intro s
    obtain ⟨i, hi, hx⟩ := hI s
    exact ⟨⟨i, hi⟩, hx⟩
  obtain ⟨ha, hb⟩ := coproduct_cover (X := fun i : I => X i.val)
    (fun i : I => p i.val) (fun i => he i.val) h
  exact ⟨I, hI, ha, hb, coproduct_lift (X := fun i : I => X i.val)
    (fun i : I => p i.val) q (fun i => f i.val) (fun i => hf i.val)⟩

#print axioms finite_coproduct_cover
end Bridge434.Cech
