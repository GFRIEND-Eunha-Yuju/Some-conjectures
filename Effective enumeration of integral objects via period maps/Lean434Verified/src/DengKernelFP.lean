import DengHiggsIteration
import OAI.NumberTheory.Transcendence.Geo.ModSh.IHom
import OAI.NumberTheory.Transcendence.Geo.QC.Scheme
import Mathlib.LinearAlgebra.LeftExact

/-! # Finite presentation of the individual Higgs kernels and their duals

The last target of `Grading` need not be a bundle. We only ask that it be
finitely presented: at the bottom the outgoing differential is zero. No
local freeness or constant-rank condition is imposed on any kernel.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
open Higgs
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} {E M N P : ModSh.{0,0,0} X.𝒪}

section Coherent
variable [IsLocallyNoetherian X] {x : X}

private theorem fpAt_of_right_exact {f : ∀ y, M y →ₗ[X.𝒪 y] N y}
    {g : ∀ y, N y →ₗ[X.𝒪 y] P y}
    (hf : M.HomRegAt N x f) (hg : N.HomRegAt P x g)
    (he : ∀ᶠ y in 𝓝 x, Function.Exact (f y) (g y))
    (hs : ∀ᶠ y in 𝓝 x, Function.Surjective (g y))
    (hM : M.VB) (hN : N.VB) : P.FPAt x :=
  ModSh.fpAt_iff_qc_ft.mpr
    ⟨.of_right_exact hf hg he hs (hM.qc x) (hN.qc x), (hN.ft x).of_surjective hg hs⟩

/-- Tensor a finite local presentation with a bundle, also at the bottom piece. -/
private theorem tensor_vb_fp (hE : E.FP) (hM : M.VB) : (E.tensor M).FP := by
  intro x
  obtain ⟨ι,κ,hι,hκ,h⟩ := hE x
  obtain ⟨g,f,hg,hf,hs,he⟩ := ModSh.presAt_iff.mp h
  refine fpAt_of_right_exact (hf.tensor (M.homRegAt_id x)) (hg.tensor (M.homRegAt_id x))
    ?_ ?_ ((X.𝒪.vb_free κ).tensor hM) ((X.𝒪.vb_free ι).tensor hM)
  · filter_upwards [he,hs] with y e s using rTensor_exact (M y) e s
  · filter_upwards [hs] with y s using LinearMap.rTensor_surjective (M y) s

omit [IsLocallyNoetherian X] in
private theorem pi_reg (I : Type) [Finite I] {f : ∀ y, M y →ₗ[X.𝒪 y] N y}
    (hf : M.HomRegAt N x f) :
    (ModSh.pi (fun _ : I => M)).HomRegAt (ModSh.pi (fun _ : I => N)) x
      (fun y => LinearMap.piMap (fun _ : I => f y)) := by
  filter_upwards [hf] with y h s hs
  exact ModSh.regAt_pi_iff.mpr fun i => h (ModSh.regAt_pi_iff.mp hs i)

/-- A fixed finite family uses the same local presentation in every coordinate. -/
private theorem pi_fp (hN : N.FP) (I : Type) [Finite I] :
    (ModSh.pi (fun _ : I => N)).FP := by
  intro x
  obtain ⟨ι,κ,hι,hκ,h⟩ := hN x
  obtain ⟨g,f,hg,hf,hs,he⟩ := ModSh.presAt_iff.mp h
  refine fpAt_of_right_exact (pi_reg I hf) (pi_reg I hg) ?_ ?_
    (.pi fun _ => X.𝒪.vb_free κ) (.pi fun _ => X.𝒪.vb_free ι)
  · filter_upwards [he] with y e v
    constructor
    · intro hv
      choose u hu using fun i => (e (v i)).mp (congrFun hv i)
      exact ⟨u,funext hu⟩
    · rintro ⟨u,rfl⟩
      exact funext fun i => (e _).mpr ⟨u i,rfl⟩
  · filter_upwards [hs] with y s using Function.Surjective.piMap (fun _ : I => s)

private theorem ihom_free_fp (hN : N.FP) (I : Type) [Finite I] :
    ((X.𝒪.vb_free I).fp.ihom N).FP := by
  let e (y : X) := Finsupp.llift (N y) (X.𝒪 y) (X.𝒪 y) I
  refine (pi_fp hN I).of_bijective ⟨fun y => (e y).toLinearMap, ?_⟩ (fun y => (e y).bijective)
  refine Sheets.map_of_regAt fun x s hs => (X.𝒪.vb_free I).fp.regAt_ihom.mpr ?_
  exact ModSh.homRegAt_linearCombination (s := s) (ModSh.regAt_pi_iff.mp hs)

omit [IsLocallyNoetherian X] in
/-- Precomposition by a local map, not necessarily a global morphism. -/
private theorem precomp_reg (hM : M.FP) (hN : N.FP) (P : ModSh.{0,0,0} X.𝒪)
    {f : ∀ y, M y →ₗ[X.𝒪 y] N y} (hf : M.HomRegAt N x f) :
    (hN.ihom P).HomRegAt (hM.ihom P) x (fun y => (f y).lcomp (X.𝒪 y) (P y)) := by
  filter_upwards [hf.eventually] with y h s hs
  exact hM.regAt_ihom.mpr ((hN.regAt_ihom.mp hs).comp h)

/-- Internal Hom of two finitely presented sheaves on a locally Noetherian scheme.
Precomposition with a presentation of the source gives a left exact sequence. -/
theorem ihom_fp (hM : M.FP) (hN : N.FP) : (hM.ihom N).FP := by
  intro x
  obtain ⟨ι,κ,hι,hκ,h⟩ := hM x
  obtain ⟨g,f,hg,hf,hs,he⟩ := ModSh.presAt_iff.mp h
  have a := precomp_reg (X.𝒪.vb_free ι).fp hM N hg
  have b := precomp_reg (X.𝒪.vb_free κ).fp (X.𝒪.vb_free ι).fp N hf
  have hi : ∀ᶠ y in 𝓝 x, Function.Injective ((g y).lcomp (X.𝒪 y) (N y)) := by
    filter_upwards [hs] with y s using (g y).lcomp_injective_of_surjective s
  have hιN := ihom_free_fp hN ι
  refine ModSh.FPAt.of_injective a hi
    (.of_left_exact a b hi ?_ (hιN.qc x) ((ihom_free_fp hN κ).qc x)) (hιN x)
  filter_upwards [he,hs] with y e s using LinearMap.exact_lcomp_of_exact_of_surjective (N y) e s

/-- In particular the sheaf dual is finitely presented, even for a singular sheaf. -/
theorem dual_fp (hM : M.FP) : (hM.ihom X.𝒪.self).FP :=
  ihom_fp hM X.𝒪.vb_self.fp

end Coherent

variable [IsIntegral X]

/-- The last piece is repeated by `Chain.stop` at all higher indices. -/
theorem grading_piece_fp (C : Grading M E)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).FP) (k : ℕ) :
    ((Chain.ofGrading C).piece k).FP := by
  induction C generalizing k with
  | last a =>
    cases k with
    | zero => exact a.hE.fp
    | succ k => cases k <;> exact hb
  | cons a t ih =>
    cases k with
    | zero => exact a.hE.fp
    | succ k => exact ih hb k

/-- Finite presentation of every outgoing kernel, including the zero differential. -/
theorem grading_kernel_fp [IsLocallyNoetherian X] (C : Grading M E) (hM : M.VB)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).FP) (k : ℕ) :
    ((Chain.ofGrading C).θ k).ker.mod.FP :=
  ModSh.FP.ker _ (grading_piece_fp C hb k) (tensor_vb_fp (grading_piece_fp C hb (k+1)) hM).qc

/-- Specialization to the logarithmic cotangent bundle; the SNC model supplies
both local Noetherianity and the bundle on the coefficient side. -/
theorem grading_log_kernel_fp {π : X ⟶ Sp ℂ} {D : Set X} (h : SNC π D)
    (C : Grading (logCotangent π D) E)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).FP) (k : ℕ) :
    ((Chain.ofGrading C).θ k).ker.mod.FP := by
  have hd := sncn_of_dim h
  have := hd.dim.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian π
  exact grading_kernel_fp C hd.logCot.vb hb k

end Positive.Active.Deng

namespace Positive.Active.SheetModel
open Higgs Deng OrderComparison
attribute [local instance] SheetModel.integral
variable {O Y A : SchFT ℂ} {π : A ⟶ O} {j : O ⟶ Y} {m : ℕ}
    {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop}
    (B : SheetModel π j test m) {E : ModSh.{0,0,0} B.Z.X.𝒪}
    (C : Grading (logCotangent B.Z.π B.boundary.divisor) E)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).FP) (k : ℕ)

include hb in
/-- The active boundary and the structural map of the actual projective smooth sheet. -/
theorem grading_kernel_fp : ((Chain.ofGrading C).θ k).ker.mod.FP := by
  refine grading_log_kernel_fp ?_ C hb k
  rw [← B.μ.over]
  exact B.boundary.crossings

/-- The actual internal dual of the outgoing kernel, without a bundle assumption on it. -/
theorem grading_kernel_dual_fp : ((B.grading_kernel_fp C hb k).ihom B.Z.X.𝒪.self).FP := by
  have := LocallyOfFiniteType.isLocallyNoetherian B.Z.π
  exact dual_fp (B.grading_kernel_fp C hb k)

end Positive.Active.SheetModel
end

#print axioms Positive.Active.Deng.ihom_fp
#print axioms Positive.Active.Deng.dual_fp
#print axioms Positive.Active.Deng.grading_piece_fp
#print axioms Positive.Active.Deng.grading_log_kernel_fp
#print axioms Positive.Active.SheetModel.grading_kernel_dual_fp
