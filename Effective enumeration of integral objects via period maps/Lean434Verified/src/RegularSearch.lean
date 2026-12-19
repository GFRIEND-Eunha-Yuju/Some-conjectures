import RegularCover
import PlaceDecodeSearch

/-! # From a general-type sheet to the search over integral presentations

A regular quotient may have several components on the window. Only one
needs a general-type model. On a different patch one can instead use the
rank estimate, without ever exposing either choice to the search program.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v i
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec
variable {S S' S₀ : Scheme.{0}} {D : Atlas S} {R : Atlas S'} {R₀ : Atlas S₀}
    {N W O Z : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H]
variable {T : SchFT ℂ} {J₀ : ComplexAtlas R₀} {σ : Sp ℂ ⟶ S}

attribute [local instance] ImmersedPatch.laws ImmersedPatch.affine ImmersedPatch.finite
  ImmersedPatch.arr ImmersedPatch.immersed FinitePatch.ne FinitePatch.inc FinitePatch.onto
  FinitePatch.et FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT

variable {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}

/-- Either argument is permitted on each individual window. -/
def SheetFibreEstimates (G H : Type) [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] (J₀ : ComplexAtlas R₀)
    (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x) : Prop :=
  ∀ I : ImmersedPatch J₀, ∃ F : SelectedFrame G H L I.f I.patch,
    (∃ r : F.Restriction, r.HasSheet) ∨ RankSections F.B F.C.covering F.C.laws

/-- Select the actual normalized component first, then restrict the closed
node to the smooth open. The comparison at this point is an immersion. -/
theorem cover_of_sheet_part [IsAffine D.U] {R : Atlas (Sp ℂ)} [GroupoidLaws R]
    (J : ComplexAtlas R) (hp : J.base = R.p) (hconn : SaturatedConnected J)
    (hc : IsClosedImmersion (prod.lift W.π a)) (hσ : W.π ≫ σ = a ≫ D.p)
    (U : W.X.Opens) [QuasiCompact U.ι] [IsFinite U.ι.fromNormalization]
    (hn : nnNormal U.ι.normalization)
    (e : J.obj ⟶ normScheme W U) [IsOpenImmersion e.hom] [IsClosedImmersion e.hom]
    (hd : 0 < topologicalKrullDim R.U) (hdense : Dense ((e ≫ normMap W U).hom ⁻¹' (U : Set W.X)))
    (l : R.R ⟶ D.R) (tgt : IsPullback l R.t D.t ((e ≫ normMap W U).hom ≫ a))
    (src : R.s ≫ (e ≫ normMap W U).hom ≫ a = l ≫ D.s)
    (P : RelativeScalarAtlas D σ J₀) (est : SheetFibreEstimates G H J₀ L) :
    CoverOnNormal (D := D) W (normScheme W U) (normMap W U) a U := by
  have : IsFinite (normMap W U).hom := inferInstanceAs (IsFinite U.ι.fromNormalization)
  have : IsAffine (normScheme W U).X := node_affine hc (normMap W U)
  have hf : IsAffine R.U := isAffine_of_isAffineHom e.hom
  have hn' := nnNormal_of_open e.hom hn
  have : IsFinite (e ≫ normMap W U).hom :=
    inferInstanceAs (IsFinite (e.hom ≫ (normMap W U).hom))
  obtain ⟨f,hfin,hu,b,hb,_,hs,pb⟩ := P.finite_comparison J hσ.symm hc (e ≫ normMap W U) l tgt src
  obtain ⟨Q,hsub⟩ := FinitePatch.exists_in J hp hn' hconn hd ((e ≫ normMap W U).hom ⁻¹ᵁ U) hdense
  have good : range ((Q.v ≫ e) ≫ normMap W U).hom ⊆ range U.ι := by
    rw [Category.assoc,U.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hsub (mem_range_self x)
  have imm := P.window_immersion hσ hc U e Q.v f hu good
  let I : ImmersedPatch J₀ := ⟨R,J,hp,hn',hconn,hd,f,b,hs,pb,Q⟩
  obtain ⟨F,h⟩ := est I
  rcases h with ⟨r,hsheet⟩ | sec
  · exact r.cover hn' e l tgt src good hsheet
  · exact (F.atlas hn' e l tgt src good sec).interior.pair.cover

/-- The theorem demands no quotient, immersion or frame data from the input. -/
theorem normalStep_of_sheet_relative [S.IsSeparated] [GroupoidLaws D] [IsAffine D.U]
    (P : RelativeScalarAtlas D σ J₀) (est : SheetFibreEstimates G H J₀ L) :
    PlaceFiber.NormalStepAt D σ := by
  intro W a hσ _ hd _ hc U hq hf _ hi _ ha hn he
  obtain ⟨h,_,hb,hs⟩ := he
  have : AlgebraicGeometry.IsReduced U.ι.normalization := by
    refine @isReduced_of_isReduced_stalk _ fun x => ?_
    have : IsDomain (U.ι.normalization.presheaf.stalk x) := (hn x).1
    infer_instance
  have laws := NormAction.laws D U a h hb hs
  obtain ⟨C⟩ := exists_part (NormAction.complex D U a h hb hs) (positive_normalization U hd)
  have laws' := C.laws
  have ht := C.target (NormAction.target D U a h hb hs)
  have hs' := C.source (NormAction.source D U a h hb hs)
  rw [← Category.assoc] at ht hs'
  have hp : C.complex.base = C.atlas.p := C.e.over.symm
  have hnorm : IsFinite (normMap W U).hom := hf
  have hop : IsOpenImmersion C.inc.hom := C.op
  have hcl : IsClosedImmersion C.inc.hom := C.cl
  exact cover_of_sheet_part C.complex hp C.saturatedConnected hc hσ U hn C.inc C.pos
    (part_dense U C.inc) _ ht hs'.w.symm P est

namespace PolarizedCover
open FlagIsometry
attribute [local instance] addW modW normV modV finV count flagAction
variable {J : ComplexAtlas D} (P : PolarizedCover J)

def SheetEstimate : Prop :=
  letI := finiteDimensional_real P.b
  SheetFibreEstimates P.Γ P.W J (J.liftReduced P.selected)

theorem sheetEstimate_of_finite (h : P.FiniteEstimate) : P.SheetEstimate := by
  let := finiteDimensional_real P.b
  intro I
  obtain ⟨F,hF⟩ := h I
  exact ⟨F,.inr hF⟩
end PolarizedCover

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
  {d w k : ℕ} (T : ZeroJoin.Chart D A B C d w k) (σ : Sp ℂ ⟶ S)

theorem normalStep_of_sheet_estimate [S.IsSeparated] [GroupoidLaws D]
    (lifts : letI := ChartFiniteType.pullback_sft T σ
             ∃ P : PolarizedCover (RelativeDiagonal.J₀ D σ), P.SheetEstimate) :
    PlaceFiber.NormalStepAt D σ := by
  have := ChartFiniteType.obj_affine T
  let := ChartFiniteType.pullback_sft T σ
  obtain ⟨P,est⟩ := lifts
  let := P.addW
  let := P.modW
  let := P.normV
  let := P.modV
  let := P.finV
  let := P.count
  let := P.flagAction
  let := FlagIsometry.finiteDimensional_real P.b
  exact normalStep_of_sheet_relative (RelativeDiagonal.scalarAtlas D σ) est

#print axioms cover_of_sheet_part
#print axioms normalStep_of_sheet_relative
#print axioms PolarizedCover.sheetEstimate_of_finite
#print axioms normalStep_of_sheet_estimate
end Positive.Active

open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output.PlaceRaw
open Descent AtlasComparison AtlasYoneda StackTransport PlaceInput PlacePresentation PlaceCodes Active

theorem partrec_sheet :
    ∃ f : Input →. List Word, Partrec f ∧ Covers.{u,v} f (fun J =>
      (∃ L : RealLocalLift.{i} J, L.cover.SheetEstimate) ∨ TheoremSix.Input J) := by
  obtain ⟨f,hf,ok⟩ := partrec_enumerate.{u,v}
  refine ⟨f,hf,?_⟩
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  let := ChartFiniteType.pullback_sft T (affineMap K ℂ ≫ h.generic)
  intro route
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have progress : PlaceFiber.NormalStepAt D (affineMap K ℂ ≫ h.generic) := by
    rcases route with ⟨L,est⟩ | resolved
    · exact normalStep_of_sheet_estimate T _ ⟨L.cover,est⟩
    · exact TheoremSix.normal_step T _ openQuotients resolved
  exact ok c _ (.chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
    hv H hq hE progress)

open PlaceDecode PlaceDecodeSearch

/-- Arithmetic rejection and successful enumeration are distinct outputs. -/
theorem partrec_sheet_checked :
    ∃ g : Input →. Reply, Partrec g ∧ (∀ c, g c = Part.some none ↔ ¬ Readable c) ∧
      Covers.{u,v} (answers g) (fun J =>
        (∃ L : RealLocalLift.{i} J, L.cover.SheetEstimate) ∨ TheoremSix.Input J) := by
  obtain ⟨f,hf,ok⟩ := partrec_sheet.{u,v,i}
  exact ⟨checked f,partrec_checked hf,reject_iff f,covers_checked ok⟩

#print axioms partrec_sheet
#print axioms partrec_sheet_checked
end Positive.Output.PlaceRaw
end
