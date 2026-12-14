import Q473.Main.Cardinality
import Q473.Variety.Open
import Q473.Variety.Comparison
noncomputable section
namespace Q473.Main
open Q473.Variety Q473.Fields
variable {g d : ℕ}

def ComplexComparison (g d : ℕ) : Prop :=
  ∀ i : Member g d, ∃ ι : AlgebraicClosure i.K →+* ℂ,
    Nonempty (i.variety.ComplexPoints ι ≃+ (Fin (2*i.variety.dim) → Additive Circle))

theorem division_card_from_complex (hc : ComplexComparison g d)
    (i : Member g d) (n : ℕ) (hn : 0 < n) :
    Finite ↥(division i.variety.Points n) ∧
      Nat.card ↥(division i.variety.Points n) ≤ n ^ (2*g) := by
  obtain ⟨ι, ⟨e⟩⟩ := hc i
  have h := i.variety.division_card_of_uniformisation ι e n hn
  rw [i.dimension] at h
  exact h

def PrimeClaim (g d : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
    ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → NoGeometricCMFactor A →
      ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : A.Points,
        x ∈ torsionOver A (solvableClosure K) → p • x = 0 → x = 0

def CardinalityClaim (g d h : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
    A.dim = g → Module.finrank ℚ K ≤ d → NoGeometricCMFactor A →
    Finite ↥(torsionOver A (solvableLayer K h)) ∧
    Nat.card ↥(torsionOver A (solvableLayer K h)) ≤ C

theorem two_claims_of_bounds (hc : ComplexComparison g d)
    (hb : ∃ B, Supported g d B)
    (depth : ∀ h p : ℕ, p.Prime → ∃ e, Primary g d p h e) :
    PrimeClaim g d ∧ ∀ h, CardinalityClaim g d h := by
  obtain ⟨B, hb⟩ := hb
  exact ⟨uniform_prime_support hb (fun i x => i.variety.point_stabilizer_isOpen x),
    fun h => uniform_torsion_card hb h (depth h) (division_card_from_complex hc)⟩

end Q473.Main
