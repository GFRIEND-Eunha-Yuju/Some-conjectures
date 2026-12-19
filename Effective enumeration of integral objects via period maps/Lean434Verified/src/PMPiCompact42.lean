import GenusCartan40
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Compact restriction on finite systems of cocycles

The ambient spaces of 1-cochains can have different Banach spaces at each
index. Compactness is needed only on the individual overlaps. Closedness of
the small cocycle space lets us restrict the target; closedness on the large
side is used only for completeness in the Cartan perturbation argument.
-/

open Function Filter Set Topology
set_option autoImplicit false

namespace Positive.CartanPerturbation

/-- Take the product of compact witnesses and the finite intersection of
neighbourhoods of zero. No common bound, and no nonempty index, is needed. -/
theorem compact_of_finite_coordinates {ι : Type*} [Finite ι]
    {Z : Type*} [Zero Z] [TopologicalSpace Z]
    {F : ι → Type*} [∀ i, TopologicalSpace (F i)]
    (f : Z → ∀ i, F i) (hf : ∀ i, IsCompactOperator (fun z ↦ f z i)) :
    IsCompactOperator f := by
  choose K hK h0 using hf
  refine ⟨_, isCompact_pi_infinite hK, ?_⟩
  change ∀ᶠ z in 𝓝 (0 : Z), ∀ i, f z i ∈ K i
  exact eventually_all.mpr h0

variable {ι : Type*} [Finite ι] {G F : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]

/-- Coordinatewise restriction of cochains, before imposing cocycle relations. -/
theorem compact_piMap (r : ∀ i, G i →L[ℂ] F i) (hr : ∀ i, IsCompactOperator (r i)) :
    IsCompactOperator (ContinuousLinearMap.piMap r) := by
  apply compact_of_finite_coordinates
  intro i
  exact (hr i).comp_clm (ContinuousLinearMap.proj (R := ℂ) (φ := G) i)

/-- The source and target need not be the same space. The domain can be any
submodule, while the target is required to be closed in the small cochains. -/
theorem compact_piMap_restrict (r : ∀ i, G i →L[ℂ] F i)
    (hr : ∀ i, IsCompactOperator (r i))
    {S : Submodule ℂ (∀ i, G i)} {T : Submodule ℂ (∀ i, F i)}
    (hT : IsClosed (T : Set (∀ i, F i)))
    (h : ∀ x ∈ S, ContinuousLinearMap.piMap r x ∈ T) :
    IsCompactOperator ((ContinuousLinearMap.piMap r).restrict h) := by
  exact ((compact_piMap r hr).comp_clm S.subtypeL).codRestrict
    (V := T) (fun x ↦ h x x.property) hT

end Positive.CartanPerturbation

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive.CartanPerturbation
namespace Positive.Active.Deng.AlgebraicBlocks.CartierSlice

variable {ι : Type*} [Fintype ι] {G F : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)] [∀ i, CompleteSpace (G i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {X : Type} [TopologicalSpace X] {R : RingSh.{0} (TopSite X)}

/-- Cartan's two-cover argument with compactness of the individual restriction
operators on overlaps in place of compactness on the space of cocycles.
`S` and `T` are respectively the large- and small-cover cocycle subspaces. -/
theorem finH1_of_pi_restriction (α : ℂ →+* R.Sections) (P : ModSh.{0,0,0} R)
    (r : ∀ i, G i →L[ℂ] F i) (hr : ∀ i, IsCompactOperator (r i))
    {S : Submodule ℂ (∀ i, G i)} {T : Submodule ℂ (∀ i, F i)}
    (hS : IsClosed (S : Set (∀ i, G i))) (hT : IsClosed (T : Set (∀ i, F i)))
    (h : ∀ x ∈ S, ContinuousLinearMap.piMap r x ∈ T) (δ : E →L[ℂ] T) :
    letI := P.scalar α
    ∀ q : T →ₗ[ℂ] P.H 1, Exact δ q →
      Surjective (q ∘ (ContinuousLinearMap.piMap r).restrict h) → FinH1 α P := by
  let : CompleteSpace S := IsClosed.completeSpace_coe (hs := hS)
  let : CompleteSpace T := IsClosed.completeSpace_coe (hs := hT)
  exact finH1_of_compact_restriction α P δ _ (compact_piMap_restrict r hr hT h)

/-- For cocycles defined as kernels of the two continuous differentials,
closedness also follows automatically. The 2-cochains need not be complete. -/
theorem finH1_of_pi_kernel_restriction (α : ℂ →+* R.Sections) (P : ModSh.{0,0,0} R)
    (r : ∀ i, G i →L[ℂ] F i) (hr : ∀ i, IsCompactOperator (r i))
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (dG : (∀ i, G i) →L[ℂ] U) (dF : (∀ i, F i) →L[ℂ] V)
    (h : ∀ x ∈ dG.ker, ContinuousLinearMap.piMap r x ∈ dF.ker)
    (δ : E →L[ℂ] dF.ker) :
    letI := P.scalar α
    ∀ q : dF.ker →ₗ[ℂ] P.H 1, Exact δ q →
      Surjective (q ∘ (ContinuousLinearMap.piMap r).restrict h) → FinH1 α P :=
  finH1_of_pi_restriction α P r hr dG.isClosed_ker dF.isClosed_ker h δ

end Positive.Active.Deng.AlgebraicBlocks.CartierSlice
