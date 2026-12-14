import Q473.ModelBridge.Catalog
import Q473.ModelBridge.Split

/-! A simultaneous finite list for the large-prime and fixed-prime arguments.
The geometric input is the left regular action on the split factors for
individual integral endomorphisms, prior to collecting a basis. -/

noncomputable section
namespace Q473.ModelBridge

open Q473.Rank

universe u

theorem RegularGenerators.reindex {N σ τ : Type} [Fintype N]
    {A : σ → Matrix N N ℤ} (h : RegularGenerators A) (f : τ → σ) :
    RegularGenerators (fun s => A (f s)) := by
  intro K _ _ _
  obtain ⟨B, finB, I, finI, g, d, t, s, e, D, hg, hdim, hcm, hact⟩ := h K
  exact ⟨B, finB, I, finI, g, d, t, s, e, fun u => D (f u), hg, hdim,
    hcm, fun u => hact (f u)⟩

variable {ι : Type u} {N : Type} [Fintype N] [DecidableEq N]
  {R H : ι → Type} [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
  [∀ i, Module.Free ℤ (R i)] [∀ i, Module.Finite ℤ (R i)]
  (ρ : ∀ i, R i →+* Module.End ℤ (H i))
  (h : ∀ i, H i ≃ₗ[ℤ] (N → ℤ))

/-- In each family of a given homology rank we can choose finitely many
actual members. All other actions admit integral expansions in the
corresponding basis matrices. The same matrices have the required
multiplicities over every algebraically closed field of characteristic zero. -/
theorem finite_split_models
    (s : Set ι) (hs : s.Finite)
    (rings : ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{u} (R j) N)
    (geom : ∀ i, RegularGenerators (fun r : R i => matrixAction (ρ i) (h i) r)) :
    ∃ (T : Type) (_ : Fintype T) (j : T → ι),
      (∀ i, ∃ t, Realises ρ h i (j t)) ∧
      ∀ t (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
        (x : Fin (Module.finrank ℤ (R (j t))) → K),
        HasRepeatedBlocks (linComb (basisMatrices ρ h (j t)) x) := by
  classical
  obtain ⟨u, hu, hc⟩ := finite_basis_models ρ h s hs rings jz
  have : Finite u := hu.to_subtype
  letI := Fintype.ofFinite ↥u
  let e := Fintype.equivFin ↥u
  refine ⟨Fin (Fintype.card ↥u), inferInstance, fun t => (e.symm t).val, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj, hrep⟩ := hc i
    refine ⟨e ⟨j, hj⟩, ?_⟩
    simpa only [Equiv.symm_apply_apply] using hrep
  · intro t K _ _ _ x
    exact ((geom (e.symm t).val).reindex
      (fun a => Module.finBasis ℤ (R (e.symm t).val) a)).hasRepeatedBlocks K x

end Q473.ModelBridge
