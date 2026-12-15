import PositiveProjected

namespace Positive.Projected
open MvPolynomial
noncomputable section

set_option maxHeartbeats 2500000
variable {R I F : Type} [CommRing R] [Field F]

def union (P Q : Projected R I) : Projected R I where
  count := P.count + Q.count
  equations := P.equations.flatMap fun p => Q.equations.map fun q =>
    rename (Sum.map id (Fin.castAdd Q.count)) p *
    rename (Sum.map id (Fin.natAdd P.count)) q

private theorem eval_shift {m n : ℕ} (f : R →+* F) (x : I → F)
    (z : Fin n → F) (s : Fin m → Fin n) (p : MvPolynomial (I ⊕ Fin m) R) :
    (rename (Sum.map id s) p).eval₂ f (Sum.elim x z) =
      p.eval₂ f (Sum.elim x (z ∘ s)) := by
  letI := f.toAlgebra
  change aeval (Sum.elim x z) (rename (Sum.map id s) p) =
    aeval (Sum.elim x (z ∘ s)) p
  rw [aeval_rename]
  have h : Sum.elim x z ∘ Sum.map (id : I → I) s = Sum.elim x (z ∘ s) := by
    funext i
    cases i <;> rfl
  rw [h]

@[simp] theorem holds_union (P Q : Projected R I) (f : R →+* F) (x : I → F) :
    (P.union Q).Holds f x ↔ P.Holds f x ∨ Q.Holds f x := by
  classical
  unfold Holds union
  dsimp only
  constructor
  · rintro ⟨z, hz⟩
    by_cases h : ∀ p ∈ P.equations,
        p.eval₂ f (Sum.elim x (z ∘ Fin.castAdd Q.count)) = 0
    · exact Or.inl ⟨_, h⟩
    push Not at h
    obtain ⟨p, hp, hne⟩ := h
    refine Or.inr ⟨z ∘ Fin.natAdd P.count, ?_⟩
    intro q hq
    have he := hz _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩)
    rw [eval₂_mul, eval_shift, eval_shift] at he
    exact (mul_eq_zero.mp he).resolve_left hne
  · rintro (⟨z, hz⟩ | ⟨z, hz⟩)
    · refine ⟨Fin.append z (fun _ : Fin Q.count => 0), ?_⟩
      intro r hr
      obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      rw [eval₂_mul, eval_shift, eval_shift]
      simp [Function.comp_def, hz p hp]
    · refine ⟨Fin.append (fun _ : Fin P.count => 0) z, ?_⟩
      intro r hr
      obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      rw [eval₂_mul, eval_shift, eval_shift]
      simp [Function.comp_def, hz q hq]

def unions : List (Projected R I) → Projected R I
  | [] => ⟨0, [1]⟩
  | P :: L => P.union (unions L)

@[simp] theorem holds_unions (L : List (Projected R I)) (f : R →+* F) (x : I → F) :
    (unions L).Holds f x ↔ ∃ P ∈ L, P.Holds f x := by
  induction L with
  | nil =>
    simp [unions, Holds]
    exact ⟨1,List.mem_cons_self,by simp⟩
  | cons P L ih => simp [unions, ih]

def finiteUnion {ι : Type} [Fintype ι] (P : ι → Projected R I) : Projected R I :=
  unions (Finset.univ.toList.map P)

@[simp] theorem holds_finiteUnion {ι : Type} [Fintype ι] (P : ι → Projected R I)
    (f : R →+* F) (x : I → F) :
    (finiteUnion P).Holds f x ↔ ∃ i, (P i).Holds f x := by
  simp [finiteUnion]

#print axioms holds_union
#print axioms holds_finiteUnion

end
end Positive.Projected


