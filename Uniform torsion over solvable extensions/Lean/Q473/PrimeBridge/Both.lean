import Q473.Main.Both
import Q473.PrimeBridge.FromLevels

/-! Both torsion bounds without a separate continuity or Galois action input. -/
noncomputable section
namespace Q473.PrimeBridge

open Q473.Main Q473.ModelBridge Q473.DepthBridge

universe v

theorem both_of_layer_coordinates
    {g d : ℕ} {R H : Member g d → Type}
    [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
    [∀ i, Module.Free ℤ (R i)] [∀ i, Module.Finite ℤ (R i)]
    (ρ : ∀ i, R i →+* Module.End ℤ (H i))
    (Γ : ∀ i : Member g d, Subgroup (Gal i.K))
    (E : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
      (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) → LayerCoordinates p (Fin (2*g)) i.variety.Points)
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (s : Set (Member g d)) (hs : s.Finite)
    (rings : ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{1} (R j) (Fin (2*g)))
    (geom : ∀ i, RegularGenerators (fun a : R i => matrixAction (ρ i) (b i) a))
    (hq : TateAllLevels.{v} ρ Γ (familyRepresentation Γ E))
    (hc : ComplexComparison g d) :
    (∃ B, Supported g d B) ∧ PrimeClaim g d ∧ ∀ h, CardinalityClaim g d h :=
  both_of_quotients ρ Γ (familyRepresentation Γ E) b s hs rings jz geom
    (familyRepresentation_continuous Γ E) hq
    (fun i p _ c n hn => ((E i p c).coord n hn).toAddMonoidHom)
    (fun i p _ c n hn => ((E i p c).coord n hn).injective)
    (familyRepresentation_apply Γ E) hc

end Q473.PrimeBridge
