import Q473.ModelBridge.Assembly
import Q473.PrimeBridge.Homology

/-! From the homology action and the geometric decomposition to a finite
catalogue of integral matrices. The orders inherit finite freeness from
their faithful actions. The family of varieties may be large. -/

namespace Q473.ModelBridge

open Q473.Rank Q473.PrimeBridge

universe u

theorem finite_homology_models {g : ℕ} {ι : Type u} {R H : ι → Type}
    [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
    [∀ i, Module.Free ℤ (H i)] [∀ i, Module.Finite ℤ (H i)]
    (ρ : ∀ i, R i →+* Module.End ℤ (H i))
    (faithful : ∀ i, Function.Injective (ρ i))
    (rank : ∀ i, Module.finrank ℤ (H i) = 2 * g)
    (s : Set ι) (hs : s.Finite)
    (rings : ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{u} (R j) (Fin (2 * g)))
    (geom : ∀ i, RegularGenerators
      (fun r : R i => matrixAction (ρ i) (homologyCoordinates (rank i)) r)) :
    letI : ∀ i, Module.Free ℤ (R i) :=
      fun i => (endomorphismOrder_free_finite (ρ i) (faithful i)).1
    letI : ∀ i, Module.Finite ℤ (R i) :=
      fun i => (endomorphismOrder_free_finite (ρ i) (faithful i)).2
    let h := fun i => homologyCoordinates (rank i)
    ∃ (T : Type) (_ : Fintype T) (j : T → ι),
      (∀ i, ∃ t, Realises ρ h i (j t)) ∧
      ∀ t (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
        (x : Fin (Module.finrank ℤ (R (j t))) → K),
        HasRepeatedBlocks (linComb (basisMatrices ρ h (j t)) x) := by
  letI : ∀ i, Module.Free ℤ (R i) :=
    fun i => (endomorphismOrder_free_finite (ρ i) (faithful i)).1
  letI : ∀ i, Module.Finite ℤ (R i) :=
    fun i => (endomorphismOrder_free_finite (ρ i) (faithful i)).2
  exact finite_split_models ρ (fun i => homologyCoordinates (rank i)) s hs rings jz geom

end Q473.ModelBridge
