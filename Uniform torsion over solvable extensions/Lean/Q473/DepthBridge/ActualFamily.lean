import Q473.DepthBridge.ProductEntry
import Q473.DepthBridge.ActualQuotient
import Q473.DepthBridge.OrderFree
import Q473.DepthBridge.Family
import Q473.ModelBridge.MemberOpen

/-! From individual quotients over their fields of definition to a single
catalogue chosen before the prime, lattice, and division level. -/

noncomputable section
namespace Q473.DepthBridge

open Q473.Main Q473.ModelBridge Q473.Rank Q473.Limit Q473.Variety

def IntegralProductActions : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
    ∃ f : ↥(geometricEndRing A) →+* Module.End ℤ (Fin (2 * A.dim) → ℤ),
      Function.Injective f

def ProductJordanZassenhaus : Prop :=
  ∀ a D : ℕ, ∀ i : ProductEntry a D,
    JordanZassenhaus.{0} ((productOrder i)ᵐᵒᵖ × (productOrder i)ᵐᵒᵖ)
      (Fin (Module.finrank ℤ (productOrder i)))

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
  [∀ i, Module.Free ℤ (H i)] [∀ i, Module.Finite ℤ (H i)]
  (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
  (τ : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
    (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) →
      memberEndGroup i →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])

/-- Only one product with the quotient over its own field occurs here.
The subgroup, power, and level carry no uniform upper bounds. -/
def IndividualQuotients : Prop :=
  ∀ (i : Member g d) (p : ℕ) [Fact p.Prime] (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)),
  ∀ V : Subgroup (memberEndGroup i), IsOpen (V : Set (memberEndGroup i)) → 0 < V.index →
  ∀ F : IntermediateField i.K (AlgebraicClosure i.K), FiniteDimensional i.K F →
    F.fixingSubgroup = V.map (memberEndGroup i).subtype →
    fixedEndRing i.variety F = geometricEndRing i.variety →
  ∀ r : ℕ, 0 < r →
  letI := padicBlockAction p (Fin (2*g))
    (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) r
  ∀ k : ℕ, 0 < k → ∀ S : Set ↥(padicLattice p (Fin r × Fin (2*g))),
    (∃ W : AddSubgroup (Fin r × Fin (2*g) → ZMod (p ^ k)),
      ∀ x, padicReduction p (Fin r × Fin (2*g)) k x ∈ W ↔ x ∈ S) →
    (∀ z ∈ V, Set.MapsTo (τ i p c z • ·) S S) →
    ∃ A : AbelianVariety ↥F, A.dim = 2 * (r*g) ∧ ActualQuotient A (ρ i) c S k (r*g)

theorem tateAllLevels_of_individual
    (faithful : ∀ i, Function.Injective (ρ i))
    (rank : ∀ i, Module.finrank ℤ (H i) = 2 * g)
    (actions : IntegralProductActions) (coleman : ProductColeman)
    (jz : ProductJordanZassenhaus) (hq : IndividualQuotients ρ τ) :
    TateAllLevels.{1} ρ (fun i => memberEndGroup i) τ := by
  intro a B _ _
  let J := ProductEntry (2 * (a*g)) (d * (3 ^ ((2*g)^4) * B))
  have hf (i : J) : Module.Free ℤ (productOrder i) ∧ Module.Finite ℤ (productOrder i) := by
    obtain ⟨f, h⟩ := actions i.variety
    exact baseOrder_free_finite i.variety f h
  obtain ⟨s, hs, cov⟩ := coleman (2 * (a*g)) (d * (3 ^ ((2*g)^4) * B))
  refine ⟨J, fun i => productOrder i, fun _ => inferInstance,
    fun i => (hf i).1, fun i => (hf i).2, s, hs, cov, fun i _ => jz _ _ i, ?_⟩
  intro i p hp c V ho hpos hindex r hr hr' k hk S hS hstable
  obtain ⟨F, hF, hdeg, hfix, hends⟩ :=
    member_relative_field i (ρ i) (faithful i) (rank i) V ho hindex
  letI : FiniteDimensional i.K F := hF
  letI : NumberField F := NumberField.of_module_finite i.K F
  obtain ⟨A, hA, hqA⟩ := hq i p c V ho hpos F hF hfix hends r hr k hk S hS hstable
  let j : J := {
    K := ↥F
    variety := A
    dimension := hA.trans_le (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right g hr'))
    degree := hdeg }
  exact ⟨j, hqA.toTateQuotient⟩

end Q473.DepthBridge
