import HamiltonBase
open scoped Classical
namespace Q404
variable {α : Type} [Fintype α] {E : α → α → Prop} {ν τ γ : ℝ}

theorem count_preimage (p : Equiv.Perm α) (P : α → Prop) :
    (Finset.univ.filter (fun i => P (p i))).card = (Finset.univ.filter P).card := by
  apply Finset.card_bij (fun i _ => p i)
  · simp
  · exact fun _ _ _ _ h => p.injective h
  · intro i hi
    exact ⟨p.symm i, by simpa using hi, p.apply_symm_apply i⟩

theorem count_image (p : Equiv.Perm α) (P : α → Prop) (X : Finset α) :
    ((X.map p.toEmbedding).filter P).card = (X.filter (fun i => P (p i))).card := by
  rw [← Finset.card_map (f := p.toEmbedding) (s := X.filter _)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,hb⟩
    exact ⟨a,⟨ha,hb⟩,rfl⟩
  · rintro ⟨a,⟨ha,hb⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,hb⟩

theorem Robust.rightPerm (h : Robust E ν τ) (p : Equiv.Perm α) :
    Robust (fun i j => E i (p j)) ν τ := by
  intro X hx hy
  specialize h X hx hy
  rw [← count_preimage p] at h
  exact h

theorem Robust.leftPerm (h : Robust E ν τ) (p : Equiv.Perm α) :
    Robust (fun i j => E (p i) j) ν τ := by
  intro X hx hy
  specialize h (X.map p.toEmbedding) (by simpa) (by simpa)
  simp only [Finset.card_map, count_image] at h
  exact h

theorem MinDegree.rightPerm (h : MinDegree E γ) (p : Equiv.Perm α) :
    MinDegree (fun i j => E i (p j)) γ := by
  intro i
  specialize h i
  rw [← count_preimage p] at h
  exact h
end Q404
