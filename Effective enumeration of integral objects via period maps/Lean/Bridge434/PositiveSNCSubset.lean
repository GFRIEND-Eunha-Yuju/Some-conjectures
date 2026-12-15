import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

open AlgebraicGeometry CategoryTheory

namespace Positive
universe u
variable {X S : Scheme.{u}} {f : X ⟶ S} {ι : Type*} {D : ι → X.IdealSheafData}

theorem snc_subset (h : f.SNC D) (A : Set ι) :
    f.SNC (fun i : A => D i.val) :=
  h.restrict (e := fun i : A => i.val) Subtype.val_injective

theorem sncAt_subset {x : X} (h : f.SNCAt x D) (A : Set ι) :
    f.SNCAt x (fun i : A => D i.val) :=
  h.restrict (e := fun i : A => i.val) Subtype.val_injective

theorem snc_subset_fin (h : f.SNC D) (A : Set ι) :
    ∃ (n : ℕ) (e : Fin n ↪ ι), Set.range e = A ∧ f.SNC (fun i => D (e i)) ∧
      (∀ x : X, (∃ i, x ∈ (D (e i)).support) ↔ ∃ j ∈ A, x ∈ (D j).support) ∧
      (∀ x : X, (∀ i, x ∉ (D (e i)).support) ↔ ∀ j ∈ A, x ∉ (D j).support) := by
  classical
  have := h.finite
  letI := Fintype.ofFinite A
  let b := (Fintype.equivFin A).symm
  let e : Fin (Fintype.card A) ↪ ι := ⟨fun i => (b i).val,
    Subtype.val_injective.comp b.injective⟩
  have he (j : ι) (hj : j ∈ A) : e (b.symm ⟨j, hj⟩) = j :=
    congrArg Subtype.val (b.apply_symm_apply ⟨j, hj⟩)
  refine ⟨_, e, ?_, h.restrict e.injective, ?_, ?_⟩
  · exact Set.ext fun j => ⟨by rintro ⟨i, rfl⟩; exact (b i).property,
      fun hj => ⟨_, he j hj⟩⟩
  · intro x
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, (b i).property, hi⟩
    · rintro ⟨j, hj, hx⟩
      exact ⟨b.symm ⟨j, hj⟩, by rw [he]; exact hx⟩
  · intro x
    constructor
    · intro hx j hj
      simpa only [he j hj] using hx (b.symm ⟨j, hj⟩)
    · exact fun hx i => hx (e i) (b i).property

#print axioms snc_subset_fin
end Positive
