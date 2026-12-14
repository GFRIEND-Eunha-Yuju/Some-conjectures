import Mathlib

/-! Descent of complex coordinates with finite orbit. -/

noncomputable section

namespace Q473.Variety

open MvPolynomial

private def translateVariables (k I : Type) [Field k] (n : ℕ) :
    MvPolynomial I k ≃ₐ[k] MvPolynomial I k :=
  AlgEquiv.ofAlgHom
    (aeval fun i : I => (X i : MvPolynomial I k) + n)
    (aeval fun i : I => (X i : MvPolynomial I k) - n)
    (by ext i; simp) (by ext i; simp)

private theorem translateVariables_X (k I : Type) [Field k] (n : ℕ) (i : I) :
    translateVariables k I n (X i) = (X i : MvPolynomial I k) + (n : MvPolynomial I k) := by
  change aeval (fun j : I => (X j : MvPolynomial I k) + n) (X i : MvPolynomial I k) = _
  rw [aeval_X]

/-- Translate a transcendence basis and extend the resulting automorphism of
the polynomial algebra to its algebraic closure. -/
private theorem translateBasis {k I : Type} [Field k] [Algebra k ℂ]
    (b : I → ℂ) (hb : IsTranscendenceBasis k b) (n : ℕ) :
    ∃ σ : ℂ ≃+* ℂ, (∀ a : k, σ (algebraMap k ℂ a) = algebraMap k ℂ a) ∧
      ∀ i, σ (b i) = b i + n := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis b hb
  let e := hb.1.aevalEquiv
  let t := e.symm.trans ((translateVariables k I n).trans e)
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ t.toRingEquiv
  have hs (z : Algebra.adjoin k (Set.range b)) : σ z.val = (t z).val :=
    IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ t.toRingEquiv z
  refine ⟨σ, ?_, ?_⟩
  · intro a
    have h := hs (algebraMap k (Algebra.adjoin k (Set.range b)) a)
    rw [t.commutes] at h
    exact h
  · intro i
    have h : (e (X i)).val = b i := by
      change aeval b (X i : MvPolynomial I k) = b i
      rw [aeval_X]
    have ht : t (e (X i)) = e (X i) + n := by
      change e (translateVariables k I n (e.symm (e (X i)))) = _
      rw [e.symm_apply_apply, translateVariables_X, map_add, map_natCast]
    rw [← h, hs, ht]
    rfl

/-- A complex number with finite orbit under the automorphisms fixing
the image of an algebraically closed field belongs to that image. -/
theorem mem_range_of_finite_orbit {k : Type} [Field k] [IsAlgClosed k]
    (ι : k →+* ℂ) (x : ℂ)
    (h : (Set.range (fun σ : {σ : ℂ ≃+* ℂ // ∀ a : k, σ (ι a) = ι a} =>
      σ.val x)).Finite) : x ∈ Set.range ι := by
  let := ι.toAlgebra
  by_cases hx : IsAlgebraic k x
  · have hm : x ∈ algebraicClosure k ℂ := mem_algebraicClosure_iff.mpr hx
    have heq : algebraicClosure k ℂ = ⊥ :=
      IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k ℂ)
    rw [heq] at hm
    exact hm
  have hi : AlgebraicIndepOn k id ({x} : Set ℂ) := by
    change AlgebraicIndependent k (fun y : ({x} : Set ℂ) => y.val)
    exact (algebraicIndependent_singleton_iff (R := k)
      (x := fun y : ({x} : Set ℂ) => y.val) ⟨x, rfl⟩).mpr hx
  obtain ⟨s, hxs, hb⟩ := exists_isTranscendenceBasis_superset hi
  have hfin : (Set.range (fun n : ℕ => x + (n : ℂ))).Finite := by
    apply h.subset
    rintro _ ⟨n, rfl⟩
    obtain ⟨σ, hσ, ht⟩ := translateBasis _ hb n
    exact ⟨⟨σ, hσ⟩, ht ⟨x, hxs rfl⟩⟩
  have hinj : Function.Injective (fun n : ℕ => x + (n : ℂ)) :=
    fun _ _ he => Nat.cast_injective (add_left_cancel he)
  exact False.elim ((Set.infinite_range_of_injective hinj) hfin)

end Q473.Variety
