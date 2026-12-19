import PositiveTensorAction
import TestIsolated44Iso
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Transcendence.Curves
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Hodge Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.OrderComparison Positive.Resolved
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Frame44
open NodeCharts FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
local notation "s₀" => Sp.pt (RingHom.id ℂ)

/-! Simultaneous frames for all ranks, including disconnected bases.
The ranks are bounded by the dimension of the ambient endomorphism space.
The sum is taken *after* taking the desired tensor power in each rank. -/
section Ranks
variable (W : Type) [AddCommGroup W] [Module ℝ W]

abbrev Ranks := Fin (Module.finrank ℝ (Module.End ℝ W) + 1)
abbrev Std (d : ℕ) := Fin d → ℝ
abbrev Raw := (d : Ranks W) → (Std d.val ≃ₗ[ℝ] Std d.val)
abbrev Block (n : ℕ) := (d : Ranks W) → TensorPower ℝ n (Std d.val)

def assemble (n : ℕ) : Raw W →* (Block W n ≃ₗ[ℝ] Block W n) where
  toFun a := LinearEquiv.piCongrRight (fun d : Ranks W ↦ tensorAction n (a d))
  map_one' := by
    apply LinearEquiv.ext
    intro x
    funext d
    change tensorAction n (1 : Std d.val ≃ₗ[ℝ] Std d.val) (x d) = x d
    rw [map_one]
    rfl
  map_mul' a b := by
    apply LinearEquiv.ext
    intro x
    funext d
    change tensorAction n (a d * b d) (x d) = tensorAction n (a d) (tensorAction n (b d) (x d))
    rw [map_mul,LinearEquiv.mul_apply]

variable {G D X I R : Type} [Group G] [MulAction G D] [DistribMulAction G W] [SMulCommClass G ℝ W]
    [TopologicalSpace X] [TopologicalSpace R] {U : I → Set X} {F : I → X → D} {s t : R → X}
    {i j : I} {r : R}

def rows (G : Type) [Group G] [MulAction G D] [DistribMulAction G W] [SMulCommClass G ℝ W]
    (U : I → Set X) (F : I → X → D) (s t : R → X) (i j : I) (r : R) : Raw W :=
  fun d ↦ mat W (Std d.val) G U F s t i j r

def blocks (n : ℕ) (G : Type) [Group G] [MulAction G D] [DistribMulAction G W] [SMulCommClass G ℝ W]
    (U : I → Set X) (F : I → X → D) (s t : R → X) (i j : I) (r : R) :=
  assemble W n (rows W G U F s t i j r)

omit [TopologicalSpace X] in
theorem active_rank [FiniteDimensional ℝ W] (i : I) :
    ∃ d : Ranks W, Nonempty (Std d.val ≃ₗ[ℝ] Central W G U F i) := by
  let S := fibre ℝ W G ((U i).domRestrict (F i))
  let d : Ranks W := ⟨Module.finrank ℝ S,Nat.lt_succ_of_le S.toSubmodule.finrank_le⟩
  refine ⟨d,⟨LinearEquiv.ofFinrankEq _ _ ?_⟩⟩
  rw [Module.finrank_pi,Fintype.card_fin]

/-- The actual conjugation occurs in the block of the source rank. This rules
out using only auxiliary trivial blocks, even when no global rank is constant. -/
theorem Leg.active [FiniteDimensional ℝ W] (L : Leg G U F s t) (n : ℕ)
    (hi : s r ∈ U i) (hj : t r ∈ U j) :
    ∃ (d : Ranks W) (a : Step G U F i j) (e : Std d.val ≃ₗ[ℝ] Central W G U F i)
      (f : Std d.val ≃ₗ[ℝ] Central W G U F j), a.matchesAt s t r ∧
      ∀ v : Block W n, blocks W n G U F s t i j r v d =
        tensorAction n ((e.trans (a.linear W)).trans f.symm) (v d) := by
  obtain ⟨d,hd⟩ := active_rank W (G := G) (U := U) (F := F) i
  obtain ⟨a,ha,he⟩ := L.carries W (Std d.val) hi hj
  have hk := hd.map (fun e ↦ e.trans (a.linear W))
  refine ⟨d,a,Classical.choice hd,Classical.choice hk,ha,?_⟩
  intro v
  change tensorAction n (mat W (Std d.val) G U F s t i j r) (v d) = _
  rw [he,read,dite_eq_left hd,dite_eq_left hk]

/-- A single witness works simultaneously in every rank, hence the matrices
are locally constant before quotienting. -/
theorem Leg.block_continuous (L : Leg G U F s t) (n : ℕ)
    [TopologicalSpace (Block W n ≃ₗ[ℝ] Block W n)] (i j : I) :
    ContinuousOn (blocks W n G U F s t i j) (s ⁻¹' U i ∩ t ⁻¹' U j) := by
  intro r hr
  obtain ⟨g,hg⟩ := L.change i j r hr.1 hr.2
  obtain ⟨a,_,ha⟩ := step_of_germ L.op L.cont L.cs L.ct L.hs L.ht hr.1 hr.2 hg
  let b : Raw W := fun d ↦ read (Std d.val) (a.linear W)
  apply ContinuousAt.continuousWithinAt
  apply (show ContinuousAt (fun _ : R ↦ assemble W n b) r from continuousAt_const).congr_of_eventuallyEq
  filter_upwards [((L.op i).preimage L.cs).eventually_mem hr.1,
    (show ∀ᶠ y in 𝓝 r, a.g • F i (s y) = F j (t y) from ha).eventually_nhds] with w hw he
  apply congrArg (assemble W n)
  funext d
  exact mat_eq W (Std d.val) L.op L.cont L.cs L.hs hw (a := a) he
end Ranks

open CategoryTheory.Limits
section Certificates
variable {X R : SchFT ℂ} {s t : R ⟶ X} {N : Nerve s t} {I M : Type}
    [AddCommGroup M] [Module ℝ M] [TopologicalSpace (M ≃ₗ[ℝ] M)]
    {U : I → Set X.ratPt} {tr : I → I → X.ratPt → (M ≃ₗ[ℝ] M)}
    {c : I → I → R.ratPt → (M ≃ₗ[ℝ] M)} (F : Frames N U tr c)

/-- An algebraic cover with a specified algebraic isomorphism on the two
pullbacks. Its law on arbitrary test schemes is `iso_on_tests`. -/
structure Algebraic (φ : FiniteImage F.H) [TopologicalSpace φ.carrier] extends TwoSided F φ where
  iso : pullback s q ≅ pullback t q
  fst : iso.hom ≫ pullback.fst t q = pullback.fst s q
  snd : ∀ x : (pullback s q).ratPt, (pullback.snd t q).pt (iso.hom.pt x) =
    modelArrow Z s.pt t.pt (fun i j r ↦ φ.map (F.C.ar i j r)) d
      ((pullback.fst s q).pt x) ((pullback.snd s q).pt x)

/-- There is one quotient for the entire collection of short words, on all
sheets; the tests are in the actual finitely generated frame subgroup. -/
def Reductions : Prop :=
  ∀ {K : Type} [Finite K] {k : K → ℕ} (T : (a : K) → Fin (k a) → F.H) (m : ℕ)
    (S : Set F.H), S.Finite → ∃ φ : FiniteImage F.H, BoundaryReduction T m S φ ∧
      letI : TopologicalSpace φ.carrier := ⊥
      Nonempty (Algebraic F φ)

theorem Frames.reductions [DiscreteTopology (M ≃ₗ[ℝ] M)] [FiniteDimensional ℝ M] [Smooth X.π] :
    Reductions F := by
  intro K _ k T m S hS
  obtain ⟨φ,hφ⟩ := reduce_image F.H ((Group.fg_iff_subgroup_fg F.H).mp F.fg)
    (complexMatrix M) (complexMatrix_injective M) T m S hS
  refine ⟨φ,hφ,?_⟩
  let : TopologicalSpace φ.carrier := ⊥
  have : DiscreteTopology φ.carrier := ⟨rfl⟩
  obtain ⟨B⟩ := F.realize φ
  have := B.finite
  have := B.etale
  obtain ⟨e,he,hg⟩ := algebraic_iso B.laws B.inv
  exact ⟨⟨B,e,he,hg⟩⟩
end Certificates
end Positive.TheoremSix.Isolated.Frame44
