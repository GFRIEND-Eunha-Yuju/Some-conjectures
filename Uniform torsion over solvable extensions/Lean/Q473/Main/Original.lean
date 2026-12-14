import Q473.Main.ArithmeticUniformity
import Q473.DepthBridge.ZeroOrders

namespace Q473.Main
open Q473.Variety Q473.DepthBridge Q473.Division Q473.ModelBridge

/-- The fixed positive dimension and positive degree statement, using
only endomorphisms over the given field. -/
def FixedGroundColeman : Prop :=
  ∀ n d : ℕ, 0 < n → 0 < d →
    ∃ s : Set (FixedDimension n d), s.Finite ∧ ∀ i : FixedDimension n d,
      ∃ j ∈ s, Nonempty (i.val.variety.NaturalEnd ≃+* j.val.variety.NaturalEnd)

theorem naturalColeman_of_fixed (ground : FixedGroundColeman)
    (actions : IntegralProductActions) : NaturalColeman := by
  classical
  apply naturalColeman_of_product
  apply productColeman_of_dimensions
  intro a d n hn
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · apply finite_zero_orders
    intro i
    obtain ⟨f, hf⟩ := actions i.val.variety
    exact subsingleton_zero_order i.val i.property f hf
  let I := {i : ProductEntry a d // i.variety.dim = n}
  by_cases hd : 0 < d
  · obtain ⟨s, hs, cover⟩ := ground n d hp hd
    let cut : I → FixedDimension n d :=
      fun i => ⟨⟨i.val.K, i.val.variety, i.property.le, i.val.degree⟩, i.property⟩
    let incl : FixedDimension n d → I :=
      fun i => ⟨⟨i.val.K, i.val.variety, i.val.dimension.trans hn, i.val.degree⟩, i.property⟩
    refine ⟨incl '' s, hs.image incl, fun i => ?_⟩
    obtain ⟨j, hj, ⟨e⟩⟩ := cover (cut i)
    exact ⟨incl j, ⟨j, hj, rfl⟩,
      ⟨((naturalFixedRingEquiv i.val.variety).symm.trans e).trans
        (naturalFixedRingEquiv j.val.variety)⟩⟩
  · refine ⟨∅, Set.finite_empty, fun i => ?_⟩
    exact False.elim (hd ((Module.finrank_pos (R := ℚ) (M := i.val.K)).trans_le i.val.degree))

theorem solvable_torsion {g d : ℕ} (hg : 0 < g) (_hd : 0 < d)
    (ground : FixedGroundColeman) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients) :
    FieldPrimeClaim g d ∧ ∀ h, FieldCardinalityClaim g d h := by
  have c : IntegralComparison := (analytic_from_geometric_uniformisation analytic).1.integral
  exact uniform_bounds_of_ground_coleman hg (naturalColeman_of_fixed ground c.actions)
    analytic semisimple lattices poincare quotients

end Q473.Main
