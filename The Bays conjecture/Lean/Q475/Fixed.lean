import Mathlib

namespace Q475

open MvPolynomial

private noncomputable def translateVariables (K ι : Type*) [Field K] :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + 1) (aeval fun i => X i - 1)
    (by ext i; simp) (by ext i; simp)

private theorem translateVariables_X (K ι : Type*) [Field K] (i : ι) :
    translateVariables K ι (X i) = X i + 1 := by
  simp [translateVariables]

/-- A translation of the polynomial ring on a transcendence basis extends
to the algebraically closed ambient field and fixes the base pointwise. -/
private theorem translateBasis {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] {v : ι → L} (hv : IsTranscendenceBasis K v) (i : ι) :
    ∃ σ : L ≃ₐ[K] L, σ (v i) = v i + 1 := by
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let e := (hv.1.aevalEquiv.symm.trans (translateVariables K ι)).trans hv.1.aevalEquiv
  let σ := IsAlgClosure.equivOfEquiv L L e.toRingEquiv
  have hσ (a : Algebra.adjoin K (Set.range v)) :
      σ (algebraMap (Algebra.adjoin K (Set.range v)) L a) =
        algebraMap (Algebra.adjoin K (Set.range v)) L (e a) :=
    IsAlgClosure.equivOfEquiv_algebraMap L L e.toRingEquiv a
  have hK (x : K) : σ (algebraMap K L x) = algebraMap K L x := by
    have h := hσ (algebraMap K (Algebra.adjoin K (Set.range v)) x)
    rw [e.commutes] at h
    exact h
  refine ⟨AlgEquiv.ofRingEquiv (f := σ) hK, ?_⟩
  have h := hσ (hv.1.aevalEquiv (X i))
  have he : e (hv.1.aevalEquiv (X i)) = hv.1.aevalEquiv (X i + 1) := by
    simp only [e, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, translateVariables_X]
  rw [he, hv.1.algebraMap_aevalEquiv, hv.1.algebraMap_aevalEquiv,
    map_add, map_one, aeval_X] at h
  exact h

theorem fixed_mem_algClosure (z : ℂ)
    (hz : ∀ σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ, σ z = z) :
    z ∈ algebraicClosure ℚ ℂ := by
  rw [mem_algebraicClosure_iff]
  by_contra h
  have ht : Transcendental ℚ z := h
  have hi : AlgebraicIndepOn (algebraicClosure ℚ ℂ) id ({z} : Set ℂ) :=
    algebraicIndependent_unique_type_iff.mpr ht.algebraicClosure
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset hi
  obtain ⟨σ, hσ⟩ := translateBasis hb ⟨z, hs (Set.mem_singleton z)⟩
  change σ z = z + 1 at hσ
  rw [hz σ] at hσ
  exact one_ne_zero (add_left_cancel (hσ.symm.trans (add_zero z).symm))

end Q475
