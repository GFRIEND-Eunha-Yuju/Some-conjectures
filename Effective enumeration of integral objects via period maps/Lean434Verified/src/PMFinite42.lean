import PMGraph42
import PMReps42
import PMCompare42

/-!
# Finite-dimensional H¹ of a holomorphic vector bundle on a compact complex manifold

The levels, from inside to outside, have different tasks:
* 0: the regular primitives in the kernel can be represented in bounded coordinates;
* 1: the class map is defined on bounded cocycles;
* 2: restriction of cocycles to level 1 is compact by Montel;
* 3: local vanishing supplies primitives whose differences are bounded at level 2.

A closed relation, not a closed image assumption, yields a continuous linear
parametrization of the kernel of the class map. This proves finiteness for
the original sheaf cohomology without assuming any algebraic model.
-/
noncomputable section
open Function Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive.Active.Deng.AlgebraicBlocks.CartierSlice Positive.Godement42
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 250000
namespace Positive.Nested42.Atlas
variable {X : Type} [TopologicalSpace X] [Plots X] {M : ModSh.{0,0,0} (HolSheaf X)} (A : Atlas M)

lemma reps [CompactSpace X] (n : ℕ) (z : M.ab.D1) (hz : M.ab.δ1 z = 0) :
    ∃ (f : A.Z n) (t : Fin A.size → M.Raw),
      (∀ i, ∀ x ∈ A.U n i, M.ab.δ0 (t i) x = z x) ∧
      (∀ i j x, x ∈ A.U n i → x ∈ A.U n j → t i x - t j x = A.read1 n f.val i j x) := by
  obtain ⟨f,t,ht,hd⟩ := A.representatives n z hz
  have hf : f ∈ A.Z n := by
    intro i j k x hi hj hk
    rw [← hd i j x hi hj, ← hd j k x hj hk, ← hd i k x hi hk, sub_add_sub_cancel]
  exact ⟨⟨f,hf⟩,t,ht,hd⟩

theorem exact_and_onto [CompactSpace X] :
    letI := M.scalar (HolSheaf X).holScalar
    ∃ q : A.Z 1 →ₗ[ℂ] M.H 1, Function.Exact A.projection q ∧
      Surjective (q ∘ A.restrictZ (show 1 ≤ 2 by decide)) := by
  let _ := M.scalar (HolSheaf X).holScalar
  obtain ⟨q,hq,kerq,kill⟩ := exists_nested_class (M := M) (F := A.Z 1) (ι := Fin A.size) (HolSheaf X).holScalar (A.U 1)
    (A.covers 1) (fun f : A.Z 1 => A.read1 1 f.val)
    (fun f i j _ hi hj => A.reg1 f.val i j hi hj) (fun f => f.property)
    (by
      intro f g i j x hi hj
      rw [Submodule.coe_add]
      exact A.add1 f.val g.val i j x hi hj) (by
      intro a f i j x hi hj
      rw [Submodule.coe_smul_of_tower]
      exact A.smul1 a f.val i j x hi hj) (A.U 0) A.inner (A.covers 0)
  refine ⟨q,?_,?_⟩
  · intro f
    constructor
    · intro hf
      obtain ⟨s,hs,hd⟩ := (kerq f).mp hf
      exact A.in_range f s hs hd
    · exact fun hf => kill f (A.of_range f hf)
  · intro y
    obtain ⟨z,hz,hy⟩ := AbSh.clLow_surj (A := M.ab) y
    obtain ⟨f,t,ht,hd⟩ := A.reps 2 z hz
    have h : 1 ≤ 2 := by decide
    refine ⟨f,(hq (A.restrictZ h f) z hz t (fun i x hi => ht i x (A.mono h i hi)) ?_).trans hy⟩
    intro i j x hi hj
    exact (hd i j x (A.mono h i hi) (A.mono h j hj)).trans (A.read_restrict h f.val i j hi hj).symm

include A in
theorem finite [CManifold X] [CompactSpace X] (hv : M.VB) : FinH1 (HolSheaf X).holScalar M := by
  let : CompleteSpace (A.Z 1) := IsClosed.completeSpace_coe (hs := A.closed_Z hv 1)
  let : CompleteSpace (A.Z 2) := IsClosed.completeSpace_coe (hs := A.closed_Z hv 2)
  let : NormedAddCommGroup A.relations :=
    @Submodule.normedAddCommGroup ℂ (A.C0 0 × A.Z 1) _ _ _ A.relations
  let : NormedSpace ℂ A.relations :=
    @Submodule.normedSpace ℂ ℂ _ _ _ (A.C0 0 × A.Z 1) _ _ _ _ A.relations
  let : CompleteSpace A.relations := IsClosed.completeSpace_coe (hs := A.closed_relations hv)
  let _ := M.scalar (HolSheaf X).holScalar
  obtain ⟨q,hex,hs⟩ := A.exact_and_onto
  exact finH1_of_compact_restriction (E := A.relations) (F := A.Z 1) (G := A.Z 2) (HolSheaf X).holScalar M A.projection (A.restrictZ (m := 1)
    (n := 2) (by decide)) (A.compact_restrictZ hv (show 1 < 2 by decide)) q hex hs
end Positive.Nested42.Atlas

namespace Positive.Active.Deng.AlgebraicBlocks.CartierSlice
/-- The first analytic input for the Cartier induction, for arbitrary finite
locally free analytic sheaves. No projectivity, smooth algebraic presentation,
constant global rank, or algebraizability of the bundle is required. -/
theorem finH1_of_vb {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [CompactSpace X] [T2Space X] {M : ModSh.{0,0,0} (HolSheaf X)} (hv : M.VB) :
    FinH1 (HolSheaf X).holScalar M := by
  obtain ⟨A⟩ := Positive.Nested42.Atlas.ofVB hv
  exact A.finite hv

#print axioms finH1_of_vb
end Positive.Active.Deng.AlgebraicBlocks.CartierSlice
