import Q478.DescSplit
import Q478.DescSplitResidue

namespace Q478.Desc

/-- The arithmetic enumeration need only give the residue fields up to
isomorphism. It does not have to recover the chosen embeddings. -/
theorem uniform_listed_residues {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω)
    [FiniteDimensional K L] {ι : Type*} [Finite ι] (E : ι → Type*)
    [∀ i, Field (E i)] [∀ i, Algebra K (E i)] [∀ i, FiniteDimensional K (E i)]
    {J : Type*} (A : J → Type*) [∀ j, CommRing (A j)] [∀ j, Algebra K (A j)]
    [∀ j, FiniteDimensional K (A j)] (x : ∀ j, A j →ₐ[K] Ω)
    (bound : ℕ) (hrank : ∀ j, Module.finrank K (A j) ≤ bound)
    (listed : ∀ j, IsField (A j ⧸ RingHom.ker (x j)) →
      Module.finrank K (A j ⧸ RingHom.ker (x j)) ≤ bound →
      ∃ i, Nonempty ((A j ⧸ RingHom.ker (x j)) ≃ₐ[K] E i)) :
    ∃ M : IntermediateField K Ω, L ≤ M ∧ FiniteDimensional K M ∧ Normal K M ∧
      ∀ j, ∃! y : A j →ₐ[K] M, M.val.comp y = x j := by
  apply uniform_isomorphism_points L E A x
  intro j
  obtain ⟨_, _, he, hf, _, hd⟩ := split_residue (x j)
  obtain ⟨i, ⟨e⟩⟩ := listed j hf (hd.trans (hrank j))
  refine ⟨i, e.toAlgHom.comp (Ideal.Quotient.mkₐ K (RingHom.ker (x j))),
    (Ideal.kerLiftAlg (x j)).comp e.symm.toAlgHom, ?_⟩
  apply AlgHom.ext
  intro a
  change Ideal.kerLiftAlg (x j) (e.symm (e (Ideal.Quotient.mkₐ K (RingHom.ker (x j)) a))) = _
  rw [e.symm_apply_apply]
  exact DFunLike.congr_fun he a

end Q478.Desc
