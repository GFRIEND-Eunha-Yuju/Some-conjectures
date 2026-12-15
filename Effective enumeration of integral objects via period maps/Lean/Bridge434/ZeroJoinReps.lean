import Mathlib.RingTheory.Extension.Presentation.Basic

namespace ZeroJoin
open MvPolynomial

variable {U A B : Type*} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
    {n m : ℕ} (P : Algebra.Presentation U A (Fin n) (Fin m))

theorem source_rep (a : A) :
    ∃ p : MvPolynomial (Fin n) U, aeval P.val p = a :=
  P.aeval_val_surjective a

private theorem image_mem (R : Subring B) (f : A →+* B)
    (hc : ∀ u : U, f (algebraMap U A u) ∈ R)
    (hv : ∀ i, f (P.val i) ∈ R) (a : A) : f a ∈ R := by
  obtain ⟨p, rfl⟩ := source_rep P a
  induction p using MvPolynomial.induction_on with
  | C u =>
    rw [aeval_C]
    exact hc u
  | add p q hp hq =>
    rw [map_add, map_add]
    exact R.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X, map_mul]
    exact R.mul_mem hp (hv i)

theorem join_rep (s : U →+* A) (f g : A →+* B)
    (h : f.comp (algebraMap U A) = g.comp s)
    (hgen : ∀ x : B, x ∈ Subring.closure (Set.range f ∪ Set.range g)) (x : B) :
    ∃ p : MvPolynomial (Fin n ⊕ Fin n) U,
      eval₂ (g.comp (algebraMap U A)) (Sum.elim (f ∘ P.val) (g ∘ P.val)) p = x := by
  let e : MvPolynomial (Fin n ⊕ Fin n) U →+* B :=
    eval₂Hom (g.comp (algebraMap U A)) (Sum.elim (f ∘ P.val) (g ∘ P.val))
  have hg : ∀ a, g a ∈ e.range := by
    apply image_mem P e.range g
    · intro u
      refine ⟨C u, ?_⟩
      simp [e]
    · intro i
      refine ⟨X (Sum.inr i), ?_⟩
      simp [e]
  have hf : ∀ a, f a ∈ e.range := by
    apply image_mem P e.range f
    · intro u
      change (f.comp (algebraMap U A)) u ∈ e.range
      rw [h]
      exact hg (s u)
    · intro i
      refine ⟨X (Sum.inl i), ?_⟩
      simp [e]
  have hr : Subring.closure (Set.range f ∪ Set.range g) ≤ e.range := by
    apply Subring.closure_le.mpr
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact hf a
    · exact hg a
  exact hr (hgen x)

end ZeroJoin
