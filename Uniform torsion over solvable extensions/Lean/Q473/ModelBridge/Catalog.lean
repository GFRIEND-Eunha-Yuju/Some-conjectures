import Q473.ModelBridge.Representatives
import Q473.ModelBridge.Coordinates

/-! Integral matrix models with a basis of the actual endomorphism order.
A choice of coordinates on each representative induces coordinates on
every member of its class. The integer coefficients are chosen before
any scalar extension or reduction. -/

noncomputable section
namespace Q473.ModelBridge

open Q473.Rank

universe u

variable {ι : Type u} {N : Type} [Fintype N] [DecidableEq N]
  {R H : ι → Type} [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
  [∀ i, Module.Free ℤ (R i)] [∀ i, Module.Finite ℤ (R i)]
  (ρ : ∀ i, R i →+* Module.End ℤ (H i))
  (h : ∀ i, H i ≃ₗ[ℤ] (N → ℤ))

/-- The endomorphisms in one integral basis of the order acting on homology. -/
def basisMatrices (i : ι) : Fin (Module.finrank ℤ (R i)) → Matrix N N ℤ :=
  fun s => matrixAction (ρ i) (h i) (Module.finBasis ℤ (R i) s)

/-- One change of coordinates identifies the entire action, and therefore
works for all primes, all powers, and all blocks simultaneously. -/
theorem transport_action {i j : ι} (hij : SameAction R H ρ i j) :
    ∃ c : H i ≃ₗ[ℤ] (N → ℤ), ∃ φ : R i ≃+* R j,
      ∀ r, matrixAction (ρ i) c r = matrixAction (ρ j) (h j) (φ r) := by
  obtain ⟨φ, e, he⟩ := hij
  refine ⟨e.trans (h j), φ, fun r => ?_⟩
  have hid : e.symm.trans (e.trans (h j)) = h j := by
    ext x
    simp
  have hconj := matrixAction_conj (ρ i) (ρ j) (e.trans (h j)) φ e he r
  rw [hid] at hconj
  exact hconj.symm

/-- A model for a member of the family records its homology coordinates
and an integral expansion for every endomorphism, valid in every
coefficient ring. -/
def Realises (i j : ι) : Prop :=
  ∃ c : H i ≃ₗ[ℤ] (N → ℤ), ∃ φ : R i ≃+* R j,
    (∀ r, matrixAction (ρ i) c r = matrixAction (ρ j) (h j) (φ r)) ∧
    ∀ r : R i, ∃ z : Fin (Module.finrank ℤ (R j)) → ℤ,
      (∑ s, z s • Module.finBasis ℤ (R j) s) = φ r ∧
      ∀ (k : Type) [CommRing k] (a b : N),
        (matrixAction (ρ i) c r a b : k) =
          linComb (basisMatrices ρ h j) (fun s => (z s : k)) a b

theorem realises_of_sameAction {i j : ι} (hij : SameAction R H ρ i j) :
    Realises ρ h i j := by
  obtain ⟨c, φ, hc⟩ := transport_action ρ h hij
  refine ⟨c, φ, hc, fun r => ?_⟩
  obtain ⟨z, hz⟩ := finBasis_generates (R j) (φ r)
  refine ⟨z, hz, ?_⟩
  intro k _ a b
  rw [hc]
  exact linComb_of_integral_coefficients k (matrixAction (ρ j) (h j))
    (Module.finBasis ℤ (R j)) (φ r) z hz a b

theorem finite_basis_models (s : Set ι) (hs : s.Finite)
    (rings : ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{u} (R j) N) :
    ∃ u : Set ι, u.Finite ∧ ∀ i, ∃ j ∈ u, Realises ρ h i j := by
  obtain ⟨u, hu, hc⟩ :=
    finite_integral_representatives R H ρ (fun i => ⟨h i⟩) s hs rings jz
  refine ⟨u, hu, fun i => ?_⟩
  obtain ⟨j, hj, hij⟩ := hc i
  exact ⟨j, hj, realises_of_sameAction ρ h hij⟩

end Q473.ModelBridge
