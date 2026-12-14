import Q473.Main.Uniformisation
import Q473.ModelBridge.MemberField
import Q473.DepthBridge.ProductJZ
import Q473.ModelBridge.DualRepresentatives
import Q473.DepthBridge.FixedRational
import Q473.DepthBridge.NaturalChange

namespace Q473.Main
open Q473.Variety Q473.PolarBridge Q473.ModelBridge Q473.DepthBridge
open AlgebraicGeometry
open scoped TensorProduct

def GroundSemisimplicity : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (X : AbelianVariety K),
    IsSemisimpleRing (ℚ ⊗[ℤ] X.NaturalEnd)

def OrderLatticeFiniteness : Prop :=
  ∀ (R A : Type) [Ring R] [Ring A] [Algebra ℚ A] [Module.Free ℤ R] [Module.Finite ℤ R]
    [FiniteDimensional ℚ A] [IsSemisimpleRing A] (f : R →+* A), Function.Injective f →
    (∀ x : A, ∃ n : ℕ, 0 < n ∧ ∃ r : R, f r = n • x) →
    ∀ n : ℕ, JordanZassenhaus.{0} Rᵐᵒᵖ (Fin n)

theorem order_lattices (R : Type) [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R]
    [IsSemisimpleRing (ℚ ⊗[ℤ] R)] (lattices : OrderLatticeFiniteness) (n : ℕ) :
    JordanZassenhaus.{0} Rᵐᵒᵖ (Fin n) := by
  let f : R →ₐ[ℤ] ℚ ⊗[ℤ] R := Algebra.TensorProduct.includeRight
  have hinj : Function.Injective f :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective ℤ ℚ)
  have : FiniteDimensional ℚ (ℚ ⊗[ℤ] R) := Module.Finite.base_change ℤ ℚ R
  refine lattices R _ f.toRingHom hinj ?_ n
  intro x
  obtain ⟨⟨r, d⟩, hd⟩ :=
    IsLocalizedModule.surj (Submonoid.pos ℤ) (TensorProduct.mk ℤ ℚ R 1) x
  have hp : (0 : ℤ) < d.val := d.property
  refine ⟨d.val.toNat, by omega, r, ?_⟩
  rw [← natCast_zsmul, Int.toNat_of_nonneg hp.le]
  exact hd.symm

theorem fixed_order_lattices_of_comparison (actions : IntegralProductActions)
    (ss : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    {K : Type} [Field K] [NumberField K] (X : AbelianVariety K)
    (F : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K F] (n : ℕ) :
    JordanZassenhaus.{0} (↥(fixedEndRing X F))ᵐᵒᵖ (Fin n) := by
  let : NumberField F := NumberField.of_module_finite K F
  obtain ⟨B⟩ := exists_pullback_model X (baseSpecMap F)
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)
    (naturalFieldRingEquiv F B).toIntAlgEquiv
  have : IsSemisimpleRing (ℚ ⊗[ℤ] ↥(fixedEndRing X F)) :=
    e.toRingEquiv.isSemisimpleRing_iff.mp (ss B.variety)
  obtain ⟨_, _, _, _, _, _, _, free, finite⟩ := fixedRational actions X F
  exact order_lattices _ lattices n


theorem all_order_lattices_of_comparison (comparison : ComplexComparisonAll)
    (level : GroundSemisimplicity)
    (lattices : OrderLatticeFiniteness) (g d : ℕ) :
    OppositeOrderJZ ∧ ProductJordanZassenhaus ∧
    ∀ j : Member g d, JordanZassenhaus.{1} (MemberOrder j) (Fin (2*g)) := by
  have c : IntegralComparison := comparison.integral
  have opposite : OppositeOrderJZ := fun K _ _ X F hF n _ => fixed_order_lattices_of_comparison c.actions level lattices X F n
  refine ⟨opposite, productJordanZassenhaus_of_opposite opposite, fun i => ?_⟩
  obtain ⟨F, hF, _, _, _, eq, _⟩ := member_end_field_bound i (chosenHomology comparison i)
    (chosenTorus comparison i).faithful (chosenTorus comparison i).rank
  have hj := fixed_order_lattices_of_comparison c.actions level lattices i.variety F (2*g)
  rw [eq] at hj
  exact jordanZassenhaus_of_opposite hj

end Q473.Main
