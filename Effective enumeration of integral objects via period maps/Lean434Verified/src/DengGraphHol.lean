import DengGraphTensor

/-! # Holomorphic scalar probes of the graph tensor

Expand the actual alternating blocks into pure tensors, then use the tensor
product basis to test each pure tensor. This uses the scalar graph entries,
not a choice of a norm or holomorphic structure on the tensor power.
On a resolved chart the same probes pull back along its extended flag map.
-/
noncomputable section
open Module PiTensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active
open Deng.TensorBlocks

namespace Higgs.Plucker
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- In a fixed tensor product basis each coefficient is a product of scalar probes. -/
private theorem hol_tprod_probe {X ι : Type*} [TopologicalSpace X] [Plots X] [Fintype ι]
    {x : X} (v : X → ι → V) (hv : ∀ i (a : V →ₗ[ℂ] ℂ), HolAt (fun y ↦ a (v y i)) x)
    (l : PiTensorProduct ℂ (fun _ : ι ↦ V) →ₗ[ℂ] ℂ) :
    HolAt (fun y ↦ l (tprod ℂ (v y))) x := by
  classical
  let b := finBasis ℂ V
  let c := Basis.piTensorProduct (fun _ : ι ↦ b)
  have expand (y : X) : l (tprod ℂ (v y)) =
      ∑ k : ι → Fin (finrank ℂ V), (∏ i, b.repr (v y i) (k i)) * l (c k) := by
    conv_lhs => rw [← c.sum_repr (tprod ℂ (v y))]
    simp only [map_sum, map_smul, smul_eq_mul, c, Basis.piTensorProduct_repr_tprod_apply]
  simp only [expand]
  apply RegAt.sum
  intro k _
  apply RegAt.mul _ regAt_const
  apply RegAt.prod
  exact fun i _ ↦ hv i (b.coord (k i))

variable {M : Model V} {B Q : Flag M} (n : ℕ) {s : Finset ℤ} {r : ℤ → ℕ}

/-- Every fixed linear functional on the flattened graph tensor is holomorphic
in the graph hood, for any multiplicity and any subset of the model steps. -/
theorem hol_graphTensor (hb : ∀ j, r j = stepRank B j) (hq : Q ∈ B.hood) (hs : s ⊆ M.steps)
    (l : Flat (graphSizes n s r) V →ₗ[ℂ] ℂ) :
    HolAt (fun R ↦ l (graphTensor n s hb R)) Q := by
  classical
  simp only [graphTensor, multiAlt_eq_sum, map_sum, map_smul, smul_eq_mul]
  apply RegAt.sum
  intro σ _
  apply RegAt.mul regAt_const
  refine hol_tprod_probe _ ?_ l
  intro i a
  exact hol_graph_entry hq (hs i.1.2.property) (finCongr (hb i.1.2) (σ i.1 i.2)) a

#print axioms hol_graphTensor
end Higgs.Plucker

open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Vojta.Geometry
open PathGeneration
namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker PureFrameTate
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {r : F.Restriction} {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} {h : PureFrameGrading.Compatible b G F.A F.q}
    {Y A : SchFT ℂ} {j : P.O ⟶ Y} {π : A ⟶ P.O} {m : ℕ}
    {D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m}

namespace ResolvedPluckerChart
variable (I : r.ResolvedPluckerChart h D) (n : ℕ) {s : Finset ℤ} {d : ℤ → ℕ}
local notation "E₀" => chartSpace G b F.A F.q F.i₀

/-- Pull back the probes on the whole graph domain of the resolved marking.
The rank profile may be shared with another chart on an overlap. -/
theorem hol_graphTensor (hb : ∀ j, d j = stepRank I.baseFlag j) (hs : s ⊆ I.model.steps)
    (l : Flat (graphSizes n s d) E₀ →ₗ[ℂ] ℂ) :
    HolOn (fun z ↦ l (graphTensor n s hb (I.patch.flag z))) I.domain := by
  intro p hp
  exact (Higgs.Plucker.hol_graphTensor n hb (I.in_graph hp) hs l).comp (I.patch.hol hp.1)

/-- The full interval of steps used in the Griffiths factor, with the chart's own ranks. -/
theorem hol_graphTensor_all
    (l : Flat (graphSizes n (Finset.Icc 0 (2 * width M)) (stepRank I.baseFlag)) E₀ →ₗ[ℂ] ℂ) :
    HolOn (fun z ↦ l (graphTensor n (Finset.Icc 0 (2 * width M))
      (B := I.baseFlag) (r := stepRank I.baseFlag) (fun _ ↦ rfl) (I.patch.flag z))) I.domain :=
  I.hol_graphTensor n (fun _ ↦ rfl) I.steps_eq.ge l

/-- The strict jumps used in the Plücker factor, with the chart's own ranks. -/
theorem hol_graphTensor_jumps
    (l : Flat (graphSizes n (jumps I.baseFlag) (stepRank I.baseFlag)) E₀ →ₗ[ℂ] ℂ) :
    HolOn (fun z ↦ l (graphTensor n (jumps I.baseFlag)
      (B := I.baseFlag) (r := stepRank I.baseFlag) (fun _ ↦ rfl) (I.patch.flag z))) I.domain :=
  I.hol_graphTensor n (fun _ ↦ rfl) (Finset.filter_subset _ _) l

#print axioms hol_graphTensor
#print axioms hol_graphTensor_all
#print axioms hol_graphTensor_jumps
end ResolvedPluckerChart
end SelectedFrame.Restriction
end Positive.Active
end
