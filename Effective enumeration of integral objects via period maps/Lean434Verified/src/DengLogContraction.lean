import DengFibrePair
import DengLogDerivative
import DengSNCAtlas

/-! # Fibre contraction in genuine logarithmic coordinates

The cotangent factor is the analytification of the divisorial log
cotangent sheaf. Its coframe comes from the algebraic chart by base
change. At an interior point every denominator is a unit, so evaluation
on `dzᵢ` recovers the ordinary tangent coordinate. There is no such
assertion for a general tangent vector at a boundary point.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 420000
namespace Positive.Active.Deng.BlockRead
open SatSingular AlgebraicBlocks HodgeAdapter
variable {Y : SchFT ℂ} {D : Set Y.X} {x : Y.ratPt} {n : ℕ}
    {z : Fin n → Y.X.Os x.val.support}
    (hD : SNC Y.π D) (c : IsLogChart Y.π D x.val.support z)

include hD c in
theorem interior_ne (hx : x.val.support ∉ D) (i : Fin n) : x.val.evalOs (z i) ≠ 0 := by
  rw [← mem_support_boundaryIdeal hD.isClosed, mem_support_iff_stalk_ne_top, c.eqn,
    not_not, Ideal.span_singleton_eq_top] at hx
  have h := (hx.map x.val.evalOs).ne_zero
  rw [map_prod] at h
  exact Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)

/-- Algebraic log coordinates and their actual holomorphic chart at the same point. -/
theorem analytic_chart (hD : SNC Y.π D) (x : Y.ratPt) :
    ∃ (n : ℕ) (z : Fin n → Y.X.Os x.val.support) (q : Y.ratPt → Cn n),
      IsLogChart Y.π D x.val.support z ∧ HolIsoAt q x ∧
      (∀ i, q x i = x.val.evalOs (z i)) ∧
      (∀ i, ∃ w, Y.X.RegAt x.val.support w ∧ w x.val.support = z i ∧
        ∀ p, q p i = p.val.eval w) := by
  obtain ⟨z,hz⟩ := hD.exists_logChart x.val.support rfl
  choose w hw he using fun i => Y.X.exists_regAt (z i)
  have hc : Y.π.Chart x.val.support (fun i => w i x.val.support) := by
    simp_rw [he]; exact hz.chart
  refine ⟨_,z,_,hz,hc.holIsoAt_an (x := x) w hw,fun i => ?_,fun i => ⟨w i,hw i,he i,fun _ => rfl⟩⟩
  exact congrArg x.val.evalOs (he i)


def logCoframe : Basis (Fin n) ((HolSheaf Y.ratPt) x) (((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π D)) x) :=
  ((Y.π.anHolMap cxPt).isBC_unitMod (logCotangent Y.π D) x).basis (logChartBasis hD.nc c)

theorem logCoframe_apply (i : Fin n) :
    logCoframe hD c i = ((Y.π.anHolMap cxPt).unitMod (logCotangent Y.π D)) x (logCotangent.dlog Y.π D x.val.support (logChartSection hD.nc c i)) := by
  rw [logCoframe, IsBC.basis_apply]
  exact congrArg (((Y.π.anHolMap cxPt).unitMod (logCotangent Y.π D)) x)
    (logChartBasis_apply hD.nc c i)

def directional (v : Cn n) : (((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π D)) x) →ₛₗ[fibreEval x] ℂ :=
  basisEval (fibreEval x) (logCoframe hD c) (fun i => v i / x.val.evalOs (z i))

@[simp] theorem directional_basis (v : Cn n) (i : Fin n) :
    directional hD c v (logCoframe hD c i) = v i / x.val.evalOs (z i) :=
  basisEval_basis _ _ _ i

theorem directional_dx (hx : x.val.support ∉ D) (v : Cn n) (i : Fin n) :
    directional hD c v (((Y.π.anHolMap cxPt).unitMod (logCotangent Y.π D)) x (logCotangent.dx Y.π D x.val.support (z i))) = v i := by
  have h := logCotangent.dx_α Y.π D (logChartSection hD.nc c i)
  rw [logChartSection_eq] at h
  rw [h, map_smulₛₗ, map_smulₛₗ, ← logCoframe_apply hD c, directional_basis, smul_eq_mul]
  change HolRing.value ((Y.π.anHolMap cxPt) x (z i)) * _ = _
  rw [Y.π.value_anHolMap, mul_div_cancel₀ _ (interior_ne hD c hx i)]

/-- In logarithmic coordinates the differential is tested on the finitely
many ordinary coordinate directions, not on arbitrary tangent vectors. -/
theorem directional_sum (v : Cn n) (w : (((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π D)) x)) :
    directional hD c v w = ∑ i, v i * directional hD c (Pi.single i 1) w := by
  rw [← (logCoframe hD c).sum_repr w]
  simp only [map_sum, map_smulₛₗ, smul_eq_mul, directional_basis, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]; ring
  · intro j _ hji
    rw [Pi.single_eq_of_ne (Ne.symm hji)]; ring
  · simp

#print axioms interior_ne
#print axioms analytic_chart
#print axioms logCoframe_apply
#print axioms directional_dx
#print axioms directional_sum
end Positive.Active.Deng.BlockRead
end
