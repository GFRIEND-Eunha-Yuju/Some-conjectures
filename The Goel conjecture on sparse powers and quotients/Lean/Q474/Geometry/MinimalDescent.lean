import Q474.Geometry.NormalizedLattice
import Q474.Geometry.MinimalSupport

/-! Descent of minimal supports by an affine embedding on character lattices. -/

namespace Q474.Geometry

variable {K M N ι : Type*} [Field K]

/-- Minimality descends as soon as vanishing can be checked after
pulling back the exponents by an embedding. -/
theorem minimalSupport_of_embDomain {V : Submodule K (M →₀ K)} {W : Submodule K (N →₀ K)}
    (f : N ↪ M) (h : ∀ q, Finsupp.embDomain f q ∈ V ↔ q ∈ W)
    (q : N →₀ K) (hp : MinimalSupport V (Finsupp.embDomain f q)) :
    MinimalSupport W q := by
  refine ⟨(h q).mp hp.1, ?_, ?_⟩
  · intro hq
    exact hp.2.1 (by rw [hq, Finsupp.embDomain_zero])
  · intro r hr hsub
    have hs : (Finsupp.embDomain f r).support ⊂ (Finsupp.embDomain f q).support := by
      rw [Finsupp.support_embDomain, Finsupp.support_embDomain, Finset.map_ssubset_map]
      exact hsub
    apply Finsupp.embDomain_injective f
    rw [hp.2.2 _ ((h r).mpr hr) hs, Finsupp.embDomain_zero]

variable [AddCommGroup M] [AddCommGroup N]

/-- Restore the common monomial after returning from the quotient lattice. -/
def restoreWeight (L : Submodule ℤ M) (e : L ≃ₗ[ℤ] N) (a : M) : N ↪ M where
  toFun := fun u => (e.symm u).val + a
  inj' := fun _ _ h => e.symm.injective (Subtype.ext (add_right_cancel h))

theorem restoreWeight_normalized (S : ι → Finset M)
    (e : characterSaturation (supportDifferenceLattice S) ≃ₗ[ℤ] N)
    {i : ι} (a x : ↥(S i)) :
    restoreWeight _ e a.val (e (normalizedWeight S a x)) = x.val := by
  change (e.symm (e (normalizedWeight S a x))).val + a.val = x.val
  rw [e.symm_apply_apply]
  exact sub_add_cancel _ _

/-- The descended equations are minimal and have full-rank support differences.
Only the vanishing equivalence for the chosen translates is needed. -/
theorem descend_minimal_family
    (V : Submodule K (M →₀ K)) (W : Submodule K (N →₀ K)) (P : ι → M →₀ K)
    (hP : ∀ i, MinimalSupport V (P i))
    (a : ∀ i, ↥(P i).support)
    (e : characterSaturation (supportDifferenceLattice (fun i => (P i).support)) ≃ₗ[ℤ] N)
    (h : ∀ i, ∀ q, Finsupp.embDomain (restoreWeight _ e (a i).val) q ∈ V ↔ q ∈ W) :
    ∃ Q : ι → N →₀ K, (∀ i, MinimalSupport W (Q i)) ∧
      (∀ i, Finsupp.embDomain (restoreWeight _ e (a i).val) (Q i) = P i) ∧
      characterSaturation (supportDifferenceLattice (fun i => (Q i).support)) = ⊤ := by
  let S := fun i => (P i).support
  have hex (i : ι) : ∃ q : N →₀ K, Finsupp.embDomain (restoreWeight _ e (a i).val) q = P i := by
    apply (Finsupp.mem_range_embDomain_iff _ _).2
    intro u hu
    exact ⟨e (normalizedWeight S (a i) ⟨u, hu⟩),
      restoreWeight_normalized S e (a i) ⟨u, hu⟩⟩
  choose Q hQ using hex
  refine ⟨Q, ?_, hQ, ?_⟩
  · intro i
    apply minimalSupport_of_embDomain _ (h i)
    rw [hQ i]
    exact hP i
  · apply normalized_supports_full S a e
    intro i u
    have hu : (restoreWeight _ e (a i).val) (e (normalizedWeight S (a i) u)) ∈
        (Finsupp.embDomain (restoreWeight _ e (a i).val) (Q i)).support := by
      rw [hQ i, restoreWeight_normalized]
      exact u.property
    rw [Finsupp.support_embDomain, Finset.mem_map'] at hu
    exact hu

end Q474.Geometry
