import Q475.DenominatorBase

open Filter
namespace Q475

variable {n : ℕ}

theorem denominator_eval_mem (V : Set (Point n)) (P : MvPolynomial (Fin n) ℂ) :
    (fun p : V => MvPolynomial.eval p.val.1 P) ∈ coord V := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact (coord V).algebraMap_mem a
  | add P Q hP hQ =>
    simp only [MvPolynomial.eval_add]
    exact add_mem hP hQ
  | mul_X P i hP =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    have hi : (fun p : V => p.val.1 i) ∈ coord V :=
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
    exact mul_mem hP hi

theorem denominator_term_mem (V : Set (Point n)) (b : ExpBlock n) (u : Fin n → ℤ) :
    (fun p : V => b.term p.val u) ∈ coord V := by
  have hu : (fun p : V => character u p.val.2) ∈ coord V :=
    Algebra.subset_adjoin (Or.inr ⟨u, rfl⟩)
  exact mul_mem (denominator_eval_mem V (b.coeff u)) hu

theorem denominator_subsum_mem (V : Set (Point n)) (b : ExpBlock n)
    (R : Finset (Fin n → ℤ)) :
    (fun p : V => ∑ u ∈ R, b.term p.val u) ∈ coord V := by
  have he : (fun p : V => ∑ u ∈ R, b.term p.val u) =
      ∑ u ∈ R, (fun p : V => b.term p.val u) := by
    funext p
    rw [Finset.sum_apply]
  rw [he]
  exact (coord V).sum_mem (fun u _ => denominator_term_mem V b u)

/-- Genericity simultaneously preserves each term and all proper nonempty subsums. -/
theorem denominator_generic (V : Set (Point n)) (Λ : AddSubgroup (Fin n → ℂ))
    (U : Ultrafilter (Hits V Λ))
    (hU : ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
      ∀ᶠ a in (U : Filter (Hits V Λ)), f (hit V Λ a) ≠ 0)
    (b : ExpBlock n) (hb : b.MinimalOn V) :
    ∀ᶠ a in (U : Filter (Hits V Λ)), b.Minimal (hit V Λ a).val := by
  classical
  have hterm : ∀ᶠ a in (U : Filter (Hits V Λ)), ∀ u ∈ b.support,
      b.term (hit V Λ a).val u ≠ 0 := by
    rw [eventually_all_finset]
    exact fun u hu => hU _ (denominator_term_mem V b u) (hb.2.1 u hu)
  have hsub : ∀ᶠ a in (U : Filter (Hits V Λ)), ∀ R ∈ b.support.powerset,
      R ⊂ b.support → R.Nonempty → (∑ u ∈ R, b.term (hit V Λ a).val u) ≠ 0 := by
    rw [eventually_all_finset]
    intro R _
    by_cases hR : R ⊂ b.support ∧ R.Nonempty
    · exact (hU _ (denominator_subsum_mem V b R) (hb.2.2.2 R hR.1 hR.2)).mono
        fun _ ha _ _ => ha
    · exact Eventually.of_forall fun _ hs hn => (hR ⟨hs, hn⟩).elim
  filter_upwards [hterm, hsub] with a ha hs
  exact ⟨hb.1, ha, hb.2.2.1 (hit V Λ a),
    fun R hR => hs R (Finset.mem_powerset.mpr hR.1) hR⟩

end Q475
