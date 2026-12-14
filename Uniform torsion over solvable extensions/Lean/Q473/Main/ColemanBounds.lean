import Q473.Main.Coleman
import Q473.PrimeBridge.Both
import Q473.DepthBridge.Individual
import Q473.DepthBridge.QuotientDimension
import Q473.ModelBridge.Actual
import Q473.Variety.FieldStatements
import Q473.Main.GeometricInputs

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge

/-- Transfer a finite list of geometric endomorphism rings to the
subfamily without geometric CM factors. Representatives in the smaller
family are selected only for classes that actually occur. -/
theorem member_orders_of_coleman {g d : ℕ}
    (geometric : ∃ s : Set (FixedDimension g d), s.Finite ∧
      ∀ i : FixedDimension g d, ∃ j ∈ s,
        Nonempty (↥(geometricEndRing i.val.variety) ≃+* ↥(geometricEndRing j.val.variety))) :
    ∃ s : Set (Member g d), s.Finite ∧ ∀ i : Member g d, ∃ j ∈ s,
      Nonempty (MemberOrder i ≃+* MemberOrder j) := by
  obtain ⟨s, hs, cover⟩ := geometric
  let incl : Member g d → FixedDimension g d :=
    fun i => ⟨⟨i.K, i.variety, i.dimension.le, i.degree⟩, i.dimension⟩
  choose label mem iso using fun i => cover (incl i)
  have fin : (label '' Set.univ).Finite := hs.subset (by
    rintro _ ⟨i, _, rfl⟩
    exact mem i)
  obtain ⟨t, _, ht, eq⟩ := fin.exists_subset_finite_image_eq
    (f := label) (s := Set.univ) (Set.Subset.refl _)
  refine ⟨t, ht, fun i => ?_⟩
  have hi : label i ∈ label '' t := by
    rw [eq]
    exact ⟨i, Set.mem_univ i, rfl⟩
  obtain ⟨j, hj, he⟩ := hi
  have h := iso j
  rw [he] at h
  exact ⟨j, hj, ⟨(Classical.choice (iso i)).trans (Classical.choice h).symm⟩⟩

/-- The Coleman assertions suffice for both torsion bounds. The proof
does not use the relative Jacobian bound or the moduli construction. -/
theorem torsion_bounds_of_coleman {g d : ℕ}
    (catalog : ProductColeman)
    (geometric : ∃ s : Set (FixedDimension g d), s.Finite ∧
      ∀ i : FixedDimension g d, ∃ j ∈ s,
        Nonempty (↥(geometricEndRing i.val.variety) ≃+* ↥(geometricEndRing j.val.variety)))
    (analytic : UniformAnalyticInput)
    (isogenies : IsogenyDecomposition)
    (jz : ∀ j : Member g d, JordanZassenhaus.{1} (MemberOrder j) (Fin (2*g)))
    (productJZ : ProductJordanZassenhaus)
    (quotients : HasFiniteQuotients) :
    FieldPrimeClaim g d ∧ ∀ h, FieldCardinalityClaim g d h := by
  have c : IntegralComparison := analytic.1.integral
  have simple := analytic_decomposition_of_isogenies analytic.1 isogenies
    (betti_realization_of_uniform_analytic analytic) g d
  let ρ := chosenHomology analytic.1 (g := g) (d := d)
  let T := chosenTorus analytic.1 (g := g) (d := d)
  let rank := fun i => (T i).rank
  let faithful := fun i => (T i).faithful
  let E := torusFamily ρ T
  have individual := individual_of_products ρ T (products_of_comparison c)
    quotients (fun A => c.complex A)
  have allLevels := tateAllLevels_of_individual ρ
    (familyRepresentation (fun i => memberEndGroup i) E) faithful rank c.actions
    catalog productJZ individual
  let : ∀ i : Member g d, Module.Free ℤ (MemberOrder i) :=
    fun i => (endomorphismOrder_free_finite (ρ i) (faithful i)).1
  let : ∀ i : Member g d, Module.Finite ℤ (MemberOrder i) :=
    fun i => (endomorphismOrder_free_finite (ρ i) (faithful i)).2
  obtain ⟨s, hs, cover⟩ := member_orders_of_coleman geometric
  let b := fun i => homologyCoordinates (rank i)
  obtain ⟨_, hp, ht⟩ := both_of_layer_coordinates ρ
    (fun i => memberEndGroup i) E b s hs cover (fun i _ => jz i)
    (member_regular ρ b (fun i => (simple i).split)) allLevels
    (fun i => c.complex i.variety)
  exact ⟨fieldPrimeClaim_of_primeClaim hp,
    fun h => fieldCardinalityClaim_of_cardinalityClaim (ht h)⟩

end Q473.Main
