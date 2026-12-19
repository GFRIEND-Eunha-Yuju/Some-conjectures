import TestTerminalData
import DengCollarBridge
import SixModificationDescent

noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open Scheme.IdealSheafData Positive.TheoremSix.FibreModification
namespace Positive.Active.Deng.SatSingular.ResolveRank44
open KernelSym TorsionDet Higgs.Plucker
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 7000
set_option synthInstance.maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {M : ModSh.{0,0,0} X.𝒪} {L : X.Line}

/-- The coefficient ideal of a map to a line, without taking the radical. -/
theorem coefficientIdeal (u : M.Hom L.toMod) (hM : M.FT) :
    ∃ I : X.IdealSheafData, ∀ x, I.stalk x = (show Ideal (X.Os x) from LinearMap.range (u x)) := by
  let J : IdealFamily X := fun x ↦ LinearMap.range (u x)
  have fg (x : X) : FGAt x J := by
    obtain ⟨ι,hi,U,hU,hg⟩ := hM x
    obtain ⟨s,hs,he⟩ := ModSh.genOn_iff_span.mp hg
    obtain ⟨a,ha⟩ := L.exists_frame' x
    let w : ι → X.Raw := fun i y ↦ u y (s i y)
    have hw (i : ι) : X.RegAt x ((a⁻¹).val * w i) :=
      ha.frame_iff'.mp (LineBundle.toMod_regAt.mp (u.regAt (hs i (mem_of_mem_nhds hU))))
    refine (fgAt_span hw).congr ?_
    filter_upwards [hU] with y hy
    have eq : Ideal.span (Set.range fun i ↦ w i y) = J y := by
      have e := congrArg (Submodule.map (u y)) (he y hy)
      rw [Submodule.map_span,← Set.range_comp,Submodule.map_top] at e
      exact e
    rw [← eq]
    refine Submodule.span_range_eq_iSup.trans (Eq.trans ?_ Submodule.span_range_eq_iSup.symm)
    exact iSup_congr fun i ↦ Ideal.span_singleton_mul_left_unit (Pi.isUnit_iff.mp (a⁻¹).isUnit y) _
  exact ⟨ofStalk J (fun x ↦ (fg x).qcAt),fun x ↦ by rw [stalk_ofStalk]⟩

variable [IsIntegral X] [CompactSpace X] (π : X ⟶ Sp ℂ) [Smooth π]

/-- A modification with the actual coefficient ideal, not just its support. -/
def ResolvedMap (u : M.Hom L.toMod) : Prop :=
    ∃ (I : X.IdealSheafData) (Z : Scheme.{0}) (t : Z ⟶ X),
      (∀ x, I.stalk x = (show Ideal (X.Os x) from LinearMap.range (u x))) ∧
      (∀ x : X, Order.coheight x ≤ 1 → I.stalk x = ⊤) ∧
      Tower t ∧ Smooth (t ≫ π) ∧ (I.comap t).IsCartier ∧ Birat t ∧
      IsIntegral Z ∧ Eff (cartierLine (I.comap t)) ∧
      (∀ x ∉ baseLocus u, x ∈ isoLocus t)

/-- Principalize all coefficients of the given line-valued map, not the
reduced bad set. The pullback coefficient ideal retains its multiplicities. -/
theorem principalizeMap (u : M.Hom L.toMod) (hM : M.FT)
    (hu : ∀ x : X, Order.coheight x ≤ 1 → x ∉ baseLocus u) :
    ResolvedMap π u := by
  obtain ⟨I,hI⟩ := coefficientIdeal u hM
  have unit (x : X) (hx : x ∉ baseLocus u) : I.stalk x = ⊤ := by
    obtain ⟨v,hv⟩ := not_forall_not.mp (show ¬∀ v : M x, ¬IsUnit (show X.𝒪 x from u x v) from hx)
    rw [hI]
    exact Ideal.eq_top_of_isUnit_mem _ (show (show X.Os x from u x v) ∈ LinearMap.range (u x) from ⟨v,rfl⟩) hv
  let V : X.Opens := ⟨(baseLocus u)ᶜ,(baseLocus_closed u).isOpen_compl⟩
  have hm : IsMax (genericPoint X) := fun y _ ↦ Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
  have hd : DenseRange V.ι := by
    rw [DenseRange,V.range_ι]
    exact V.isOpen.dense ⟨genericPoint X,hu _ (by rw [Order.coheight_eq_zero.mpr hm]; exact zero_le_one)⟩
  obtain ⟨Z,t,a,ht,hs,ha,he,hc⟩ := principalize π V.ι hd I (fun x ↦ unit _ x.property)
  have : IsDominant V.ι := ⟨hd⟩
  have : IsDominant a := ⟨ha⟩
  have : IsProper t := ht.proper
  have := Smooth.isReduced (t ≫ π)
  have : Nonempty V.toScheme := ⟨⟨genericPoint X,hu _ (by rw [Order.coheight_eq_zero.mpr hm]; exact zero_le_one)⟩⟩
  have := irreducibleSpace_of_isDominant a
  have := isIntegral_of_irreducibleSpace_of_isReduced Z
  refine ⟨I,Z,t,hI,fun x hx ↦ unit _ (hu x hx),ht,hs,hc,Birat.of_dominant_section he,
    inferInstance,SmoothMetric.eff_cartier hc,fun x hx ↦ ?_⟩
  exact range_subset_isoLocus_of_dominant_section he ⟨⟨x,hx⟩,rfl⟩

/-- A saturated range in the *ambient bundle*, even if the given domain is
presented as a subsheaf of a singular kernel. -/
theorem resolveSaturation {E N : ModSh.{0,0,0} X.𝒪} {r : ℕ}
    (j : E.Hom N) (i : M.Hom N) (hN : N.VB) (hE : E.FT) (hr : genericRank E = r)
    (hinj : ∀ x, Injective (j x)) (he : j.range = TorsionDet.saturation i) :
    ResolvedMap π (pluckerArrow π hE hr hN.fp j) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  refine principalizeMap π _ (dual_fp (wedgeKernel_fp π hN.fp r)).ft ?_
  intro x hx
  have := π.isRegularLocalRing x
  have : IsPrincipalIdealRing (X.Os x) := by
    apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain _).out 6 1).mp
    rw [Scheme.coheight_of_regular] at hx
    have h : IsLocalRing.embeddingDim (X.Os x) ≤ 1 := by exact_mod_cast hx
    exact h
  have hsplit := split_saturation_pid i x hN.ft
  rw [← he] at hsplit
  obtain ⟨p,hp⟩ := hsplit
  let e := LinearEquiv.ofInjective (j x) (hinj x)
  have hs : (e.symm.toLinearMap.comp p).comp (j x) = LinearMap.id := by
    refine LinearMap.ext fun w ↦ ?_
    change e.symm (p (j x w)) = w
    have hew : p (j x w) = e w := DFunLike.congr_fun hp (e w)
    rw [hew,e.symm_apply_apply]
  obtain ⟨v,hv⟩ := pluckerArrow_one_of_split π hE hr hN.fp j x _ hs
  exact fun h ↦ h v (by rw [hv]; exact isUnit_one)

omit [IsIntegral X] [CompactSpace X] in
/-- At every point after principalization a pulled-back *actual* coefficient
itself generates the Cartier ideal. This is the unit-coordinate criterion
after division by the common factor, before any metric comparison. -/
theorem pivot {Z : Scheme.{0}} (t : Z ⟶ X) (u : M.Hom L.toMod)
    (I : X.IdealSheafData) (hi : ∀ x, I.stalk x = (show Ideal (X.Os x) from LinearMap.range (u x)))
    (hc : (I.comap t).IsCartier) (z : Z) :
    ∃ v : M (t z), (I.comap t).stalk z = Ideal.span {t.mapOs z (u (t z) v)} := by
  let f : M (t z) → Z.Os z := fun v ↦ t.mapOs z (u (t z) v)
  have he : (I.comap t).stalk z = Ideal.span (Set.range f) := by
    rw [stalk_comap,hi,Ideal.map]
    change Ideal.span (t.mapOs z '' Set.range (u (t z))) = _
    rw [← Set.range_comp]; rfl
  have hsup : (⨆ v, Ideal.span {f v}) = (I.comap t).stalk z := by
    rw [he, Ideal.span_range_eq_iSup]
  obtain ⟨v,hv⟩ := (hc.principal z).le_of_iSup (fun v ↦ Ideal.span {f v}) hsup
  exact ⟨v,le_antisymm hv ((le_iSup (fun v ↦ Ideal.span {f v}) v).trans hsup.le)⟩

#print axioms resolveSaturation
#print axioms pivot
end Positive.Active.Deng.SatSingular.ResolveRank44
end

/-! Specialization to the very same kernel saturation, not to the kernel
itself or to the original, possibly non-saturated, last image. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
open Filter Topology Function
set_option maxRecDepth 6144
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 90000
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj IsProjective.isProper

namespace SelectedFrame.Restriction
open GriffithsPatch
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
open Deng.AlgebraicBlocks Deng.AlgebraicBlocks.FinitePresent Deng.TorsionDet Deng.BlockRead Higgs
open scoped Deng.FilteredReadings
open Deng.AlgebraicBlocks.VBAlgebraize
section Saturated
open Deng.SatSingular GramTransition GramImage OpenRank
open Deng.SatSingular.GramBound
variable {r h W} {n l m : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
section MatchedData
set_option backward.isDefEq.respectTransparency true
variable {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hl : (Chain.ofGrading C).p₀ ≤ l)
    (hv : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C) i hi
local notation "θ₁" => Chain.θ (Chain.ofGrading C) k₁
local notation "R₁" => T.lastRank C i hi hl hv
local notation "D₁" => T.lastSatDet C i hi hl hv
local notation "e₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) (T.lastInclusion C i hi hl hv)
local notation "S₁" => saturation (e₁)
local notation "j₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) (ModSh.Sub.subtype (T.lastSaturation C i hi hl hv))
local notation "hN" => SatKernel.graded_piece_vb_all C hv k₁
set_option quotPrecheck false in
local notation "hE" => (T.lastSaturation_fp C i hi hl hv).ft
local notation "hr₁" => T.lastSaturation_rank C i hi hl hv

open Deng.SatSingular.ResolveRank44

/-- The actual inverse terminal determinant is the target of the ambient
Plücker map whose full coefficient ideal is made invertible. -/
theorem graphLast_resolveRank44 :
    ResolvedMap T.B.Z.π
      (pluckerArrow T.B.Z.π (hE) (hr₁) (hN).fp (j₁)) := by
  have := QuasiCompact.compactSpace_of_compactSpace T.B.Z.π
  exact resolveSaturation (X := T.B.Z.X) T.B.Z.π (j₁) (e₁) (hN) (hE) (hr₁)
    (fun x ↦ ((θ₁).ker.subtype_injective x).comp
      ((T.lastSaturation C i hi hl hv).subtype_injective x))
    (T.lastSaturation_ambient C i hi hl hv)
#print axioms graphLast_resolveRank44
end MatchedData
end Saturated
end SelectedFrame.Restriction
end Positive.Active
end
