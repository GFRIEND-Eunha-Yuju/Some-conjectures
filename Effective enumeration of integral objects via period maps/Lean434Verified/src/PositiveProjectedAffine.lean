import PositiveProjected


open MvPolynomial
namespace Positive
set_option maxHeartbeats 500000



theorem projected_affine {F I A : Type} [Field F] [Finite I] [CommRing A] [Algebra F A]
    [Algebra.FiniteType F A] (c : I → A) :
    ∃ P : Projected F I, ∀ x, P.Holds (RingHom.id _) x ↔
      ∃ φ : A →ₐ[F] F, ∀ i, φ (c i) = x i := by
  classical
  obtain ⟨⟨s, hs⟩⟩ := (inferInstance : Algebra.FiniteType F A)
  let e := Fintype.equivFin ↥s
  let v : I ⊕ Fin (Fintype.card ↥s) → A :=
    Sum.elim c (fun j => (e.symm j).val)
  have surj : Function.Surjective (aeval (R := F) v) := by
    have h : Algebra.adjoin F (s : Set A) ≤ (aeval (R := F) v).range := by
      apply Algebra.adjoin_le
      intro a ha
      refine ⟨X (Sum.inr (e ⟨a, ha⟩)), ?_⟩
      simp [v]
    rw [hs] at h
    intro a
    exact h (show a ∈ (⊤ : Subalgebra F A) from trivial)
  obtain ⟨r, hr⟩ := (RingHom.ker (aeval (R := F) v)).fg_of_isNoetherianRing
  change Ideal.span (r : Set (MvPolynomial _ F)) = RingHom.ker (aeval (R := F) v) at hr
  refine ⟨⟨Fintype.card ↥s, r.toList⟩, ?_⟩
  intro x
  change (∃ z : Fin (Fintype.card ↥s) → F, ∀ p ∈ r.toList,
      aeval (Sum.elim x z) p = 0) ↔ _
  constructor
  · rintro ⟨z,hz⟩
    have hk : RingHom.ker (aeval (R := F) v).toRingHom ≤
        RingHom.ker (aeval (R := F) (Sum.elim x z)).toRingHom := by
      change RingHom.ker (aeval (R := F) v) ≤
        RingHom.ker (aeval (R := F) (Sum.elim x z))
      rw [← hr]
      apply Ideal.span_le.mpr
      exact fun p hp => hz p (Finset.mem_toList.mpr hp)
    refine ⟨AlgHom.liftOfSurjective _ surj (aeval (Sum.elim x z)) hk, ?_⟩
    intro i
    have hi := AlgHom.liftOfSurjective_apply _ surj (aeval (Sum.elim x z)) hk
      (X (Sum.inl i))
    simpa [v] using hi
  · rintro ⟨φ,hφ⟩
    refine ⟨fun j => φ (v (.inr j)), ?_⟩
    intro p hp
    have hv : Sum.elim x (fun j => φ (v (.inr j))) = fun i => φ (v i) := by
      funext i
      cases i with
      | inl i => exact (hφ i).symm
      | inr j => rfl
    have he : aeval v p = 0 := by
      change p ∈ RingHom.ker (aeval (R := F) v)
      rw [← hr]
      exact Ideal.subset_span (Finset.mem_toList.mp hp)
    rw [hv, ← comp_aeval_apply, he, map_zero]

#print axioms projected_affine
end Positive

