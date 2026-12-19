import DengWeightRestrict
import DengWeightTensor

/-! # Restricting both neighbourhoods in the zero-weight pullback

The two routes agree on representatives. After extension of scalars the downstairs
restriction is base changed along the same map of analytic local rings. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
namespace Positive.Active.Deng

/-- A commuting square of semilinear maps gives a commuting square on the full
scalar extensions, without any finiteness or flatness assumption. -/
theorem scalarExtension_naturality {R S M M' N N' : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']
    (e : M ≃ₗ[R] M') (d : N ≃ₗ[S] N')
    (f : M →ₛₗ[algebraMap R S] N) (g : M' →ₛₗ[algebraMap R S] N')
    (h : ∀ x, d (f x) = g (e x)) :
    d.toLinearMap.comp (scalarExtension f) =
      (scalarExtension g).comp (e.baseChange R S M M').toLinearMap := by
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul,
      scalarExtension_tmul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {Y Z : SchFT ℂ} {D : Set Y.X} {U U' : Set Y.ratPt} {W W' : Set Z.ratPt}
  {μ : Z ⟶ Y} {z : Z.ratPt} {κ : Type*}
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p}
  (hD : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
  (h : Set.MapsTo μ.pt W U) (h' : Set.MapsTo μ.pt W' U')
  (hU : U' ∈ 𝓝 (μ.pt z)) (i : U' ⊆ U) (hW : W' ∈ 𝓝 z) (j : W' ⊆ W)

/-- Both composites take the same representative to the same function on `W'` off
its boundary. The restricted pullback metric agrees definitionally in both orders. -/
theorem weightRestrictEquiv_weightPull (g : weightStalk m (μ.pt z)) :
    weightRestrictEquiv (pullMetric h m) hW j (weightPull m z hD hc h g) =
      weightPull (restrictMetric i m) z hD hc h' (weightRestrictEquiv m hU i g) := by
  rcases g with ⟨_, s, _, rfl⟩
  rfl

/-- The restriction square as an equality of `localPull μ z`-semilinear maps. -/
theorem weightRestrictEquiv_comp_weightPull :
    (weightRestrictEquiv (pullMetric h m) hW j).toLinearMap.comp (weightPull m z hD hc h) =
      (weightPull (restrictMetric i m) z hD hc h').comp (weightRestrictEquiv m hU i).toLinearMap :=
  LinearMap.ext (weightRestrictEquiv_weightPull hD hc h h' hU i hW j)

/-- The linearised pullback square over `HolOs z`. The vertical maps are equivalences:
restriction upstairs, and scalar extension of restriction downstairs. -/
theorem weightRestrictEquiv_comp_scalarExtension :
    letI : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
    (weightRestrictEquiv (pullMetric h m) hW j).toLinearMap.comp
        (scalarExtension (weightPull m z hD hc h)) =
      (scalarExtension (weightPull (restrictMetric i m) z hD hc h')).comp
        ((weightRestrictEquiv m hU i).baseChange (HolOs (μ.pt z)) (HolOs z) _ _).toLinearMap := by
  let _ : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
  exact scalarExtension_naturality (weightRestrictEquiv m hU i)
    (weightRestrictEquiv (pullMetric h m) hW j)
    (weightPull m z hD hc h) (weightPull (restrictMetric i m) z hD hc h')
    (weightRestrictEquiv_weightPull hD hc h h' hU i hW j)

/-- Pointwise form for arbitrary tensors, not only pure tensors. -/
theorem weightRestrictEquiv_scalarExtension :
    letI : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
    ∀ t : HolOs z ⊗[HolOs (μ.pt z)] weightStalk m (μ.pt z),
      weightRestrictEquiv (pullMetric h m) hW j (scalarExtension (weightPull m z hD hc h) t) =
        scalarExtension (weightPull (restrictMetric i m) z hD hc h')
          ((weightRestrictEquiv m hU i).baseChange (HolOs (μ.pt z)) (HolOs z) _ _ t) := by
  let _ : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
  intro t
  exact LinearMap.congr_fun (weightRestrictEquiv_comp_scalarExtension (m := m) hD hc h h'
    hU i hW j) t

#print axioms scalarExtension_naturality
#print axioms weightRestrictEquiv_weightPull
#print axioms weightRestrictEquiv_comp_weightPull
#print axioms weightRestrictEquiv_comp_scalarExtension
#print axioms weightRestrictEquiv_scalarExtension
end Positive.Active.Deng
end
