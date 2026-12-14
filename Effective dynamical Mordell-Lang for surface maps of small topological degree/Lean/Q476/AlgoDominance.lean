import Mathlib

/-! Reduction of the periodic-curve test to inclusion and two distinct images. -/

namespace Q476.Algo

variable {Y : Type*} [TopologicalSpace Y]

/-- A closed target missed at one legal point has only finitely many legal
preimages on the curve. Continuity is needed only on the legal domain. -/
private theorem finite_missed_preimage {C U : Set Y} {f : Y → Y}
    (closed : IsClosed C)
    (proper : ∀ S : Set Y, S ⊆ C → IsClosed S → S ≠ C → S.Finite)
    (cont : ContinuousOn f U) (S : Set Y) (hS : IsClosed S)
    (p : Y) (hp : p ∈ C ∩ U) (missed : f p ∉ S) :
    ((C ∩ U) ∩ f ⁻¹' S).Finite := by
  have hsub : (C ∩ U) ∩ f ⁻¹' S ⊆ C := fun _ h => h.1.1
  have hdom : (C ∩ U) ∩ f ⁻¹' S ⊆ U := fun _ h => h.1.2
  have hne : closure ((C ∩ U) ∩ f ⁻¹' S) ≠ C := by
    intro he
    have hmem : p ∈ closure ((C ∩ U) ∩ f ⁻¹' S) := by
      rw [he]
      exact hp.1
    have hcl : f p ∈ closure S :=
      ((cont p hp.2).mono hdom).mem_closure hmem (fun _ h => h.2)
    rw [hS.closure_eq] at hcl
    exact missed hcl
  exact (proper _ (closure_minimal hsub closed) isClosed_closure hne).subset subset_closure

variable [T1Space Y] {C U : Set Y} {f : Y → Y}

/-- Only the trace of the legal domain on the component needs to be open there.
Continuity is tested on the original domain, including when the ambient space
is larger than the surface. A singleton component fails both tests. -/
theorem periodic_iff_two_images_relative
    (closed : IsClosed C)
    (proper : ∀ S : Set Y, S ⊆ C → IsClosed S → S ≠ C → S.Finite)
    (size : C.Subsingleton ∨ C.Infinite)
    (openRelative : ∃ V : Set Y, IsOpen V ∧ C ∩ V = C ∩ U) (cont : ContinuousOn f U) :
    (C.Infinite ∧ (C ∩ U).Nonempty ∧ Set.MapsTo f (C ∩ U) C ∧
      C ⊆ closure (f '' (C ∩ U))) ↔
    (Set.MapsTo f (C ∩ U) C ∧ ∃ p ∈ C ∩ U, ∃ q ∈ C ∩ U, f p ≠ f q) := by
  classical
  constructor
  · rintro ⟨inf, ⟨p, hp⟩, maps, dense⟩
    refine ⟨maps, p, hp, ?_⟩
    by_contra none
    have image : f '' (C ∩ U) ⊆ {f p} := by
      rintro _ ⟨q, hq, rfl⟩
      apply Set.mem_singleton_iff.mpr
      by_contra h
      exact none ⟨q, hq, Ne.symm h⟩
    exact inf ((Set.finite_singleton (f p)).subset
      (dense.trans (closure_minimal image isClosed_singleton)))
  · rintro ⟨maps, p, hp, q, hq, different⟩
    have inf : C.Infinite :=
      size.resolve_left (fun hs => different (congrArg f (hs hp.1 hq.1)))
    refine ⟨inf, ⟨p, hp⟩, maps, ?_⟩
    obtain ⟨V, openV, agree⟩ := openRelative
    have hpV : p ∈ C ∩ V := by rw [agree]; exact hp
    have outside : (C ∩ Vᶜ).Finite := by
      apply proper (C ∩ Vᶜ) (fun _ h => h.1) (closed.inter openV.isClosed_compl)
      intro he
      have hm : p ∈ C ∩ Vᶜ := by rw [he]; exact hp.1
      exact hm.2 hpV.2
    have legal : (C ∩ U).Infinite := by
      rw [← agree]
      intro fin
      apply inf
      apply (fin.union outside).subset
      intro y hy
      by_cases hu : y ∈ V
      · exact Or.inl ⟨hy, hu⟩
      · exact Or.inr ⟨hy, hu⟩
    have image : (f '' (C ∩ U)).Infinite := by
      intro fin
      have left := finite_missed_preimage closed proper cont {f p} isClosed_singleton q hq
        (fun h => different (Set.mem_singleton_iff.mp h).symm)
      have right := finite_missed_preimage closed proper cont (f '' (C ∩ U) \ {f p})
        (fin.subset Set.sdiff_subset).isClosed p hp (fun h => h.2 rfl)
      apply legal
      apply (left.union right).subset
      intro y hy
      by_cases he : f y = f p
      · exact Or.inl ⟨hy, Set.mem_singleton_iff.mpr he⟩
      · exact Or.inr ⟨hy, ⟨y, hy, rfl⟩, fun h => he (Set.mem_singleton_iff.mp h)⟩
    by_contra notDense
    have hne : closure (f '' (C ∩ U)) ≠ C := by
      intro he
      apply notDense
      rw [he]
    exact image ((proper _ (closure_minimal maps.image_subset closed)
      isClosed_closure hne).subset subset_closure)

/-- The original version for a legal domain open in the entire ambient space. -/
theorem periodic_iff_two_images
    (closed : IsClosed C)
    (proper : ∀ S : Set Y, S ⊆ C → IsClosed S → S ≠ C → S.Finite)
    (size : C.Subsingleton ∨ C.Infinite) (openU : IsOpen U) (cont : ContinuousOn f U) :
    (C.Infinite ∧ (C ∩ U).Nonempty ∧ Set.MapsTo f (C ∩ U) C ∧
      C ⊆ closure (f '' (C ∩ U))) ↔
    (Set.MapsTo f (C ∩ U) C ∧ ∃ p ∈ C ∩ U, ∃ q ∈ C ∩ U, f p ≠ f q) :=
  periodic_iff_two_images_relative closed proper size ⟨U, openU, rfl⟩ cont

end Q476.Algo
