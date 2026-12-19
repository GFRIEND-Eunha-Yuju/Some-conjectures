import WholePartComparison
import RegularSearch
import DengTwist

/-! # From the immersed quotient on a normalized part to a complex window

For the rank alternative, use the section estimate on the very sheet of the
restricted frame representation produced by deep reduction. This retains
its RET action, which would be lost by passing to `CoverOnNormal`.
The comparison uses only the closed immersion into the relative fibre.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe i

variable {S S₀ : Scheme.{0}} {D : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}

namespace Positive.Active
open PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.sm
  WindowCompletion.integral WindowCompletion.proj WindowCompletion.inc FinitePatch.irr

/-- The exponent and the big line are fixed before the finite quotient is
chosen. Apply the uniform comparison to its selected irreducible sheet,
not to the possibly disconnected finite cover. -/
theorem SelectedFrame.Restriction.hasSheet_of_atlasBound {J : ComplexAtlas D}
    {f : J.obj ⟶ J₀.obj} {Q : FinitePatch J} {F : SelectedFrame G H L f Q}
    (r : F.Restriction) (bound : AtlasBound F.B F.C.covering F.C.laws) : r.HasSheet := by
  obtain ⟨W⟩ := Q.exists_windowCompletion
  obtain ⟨B,sec,l,hl,cmp⟩ := bound W.T W.j W.dense _ W.tori.I W.tori.hs W.tori.support
  have := IsProjective.isProper W.T.π
  obtain ⟨T⟩ := r.exists_twisted W sec.big l
  have := T.B.irr
  have := T.B.fin
  have := T.B.et
  have := T.B.integral
  have := T.B.smooth
  have := T.B.proj
  have := T.B.inc
  have := T.B.rel
  apply T.sheet hl (Nat.le_succ l)
  exact cmp T.B.C (T.B.v ≫ T.π) T.B.Z T.B.w T.B.μ T.B.dense
    (SFT.Hom.ext T.B.square.w.symm) T.B.square T.B.boundary

/-- Both alternatives of the existing estimate give an actual restriction
and a general-type sheet for the same frame on the specified patch. -/
theorem SheetFibreEstimates.hasSheet (est : SheetFibreEstimates G H J₀ L)
    (K : ImmersedPatch J₀) :
    ∃ (F : SelectedFrame G H L K.f K.patch) (r : F.Restriction), r.HasSheet := by
  obtain ⟨F,h⟩ := est K
  refine ⟨F,?_⟩
  rcases h with good | rank
  · exact good
  · obtain ⟨r⟩ := F.has_restriction
    exact ⟨r,r.hasSheet_of_atlasBound (rank.atlasBound K.patch.pos)⟩

end Positive.Active

namespace Positive.Whole.NormalModification
attribute [local instance] NormalModification.qc FinitePatch.inc
variable {Z : Scheme.{0}} {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ} {b : Sp ℂ ⟶ S}
  {A : AtlasAction D a π} (M : NormalModification A) [IsAffine Z] [GroupoidLaws D]
  (e : π ≫ b = a ≫ D.p) [LocallyOfFiniteType π] [IsClosedImmersion (pullback.lift π a e)]
  (C : Positive.Active.Part (M.complex e))
local notation "p" => M.O.ι.fromNormalization

/-- Choose the finite quotient inside the original smooth locus. The maps
on objects and arrows lie over the given projections to `D`; in particular
the comparison keeps the entire target pullback, including inertia. -/
theorem immersed_part_data (P : RelativeScalarAtlas D b J₀) :
    ∃ (Q : FinitePatch C.complex) (f : C.complex.obj ⟶ J₀.obj) (k : C.atlas.R ⟶ R₀.R),
      Set.range Q.v.hom ⊆ C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z)) ∧
      f.hom ≫ P.u = C.e.hom ≫ p ≫ a ∧ k ≫ P.r = C.map ≫ pullback.fst D.t (p ≫ a) ∧
      IsFinite f.hom ∧ IsFinite k ∧ k ≫ R₀.s = C.atlas.s ≫ f.hom ∧
      IsPullback k C.atlas.t R₀.t f.hom ∧ IsImmersion (Q.v ≫ f).hom := by
  obtain ⟨hl,ha,hn,hd,_⟩ := M.part_geometry e C
  obtain ⟨Q,hQ⟩ := FinitePatch.exists_in C.complex (M.part_base e C) hn C.saturatedConnected
    hd (C.e.hom ⁻¹ᵁ (p ⁻¹ᵁ M.O)) (M.part_smooth_window e C).2.1
  let j := pullback.lift π a e ≫ P.base.isoPullback.inv
  have hj : IsClosedImmersion j := by unfold j; infer_instance
  have hjπ : j ≫ J₀.base = π := by
    unfold j
    rw [Category.assoc, P.base.isoPullback_inv_fst, pullback.lift_fst]
  have hju : j ≫ P.u = a := by
    unfold j
    rw [Category.assoc, P.base.isoPullback_inv_snd, pullback.lift_snd]
  let i : C.atlas.U ⟶ M.O.ι.normalization := C.e.hom
  have hi : IsClosedImmersion i := C.cl
  have ho : IsOpenImmersion i := C.op
  have := M.finite
  let f : C.complex.obj ⟶ J₀.obj := ⟨i ≫ p ≫ j, by
    change (i ≫ p ≫ j) ≫ J₀.base = C.complex.base
    rw [Category.assoc, Category.assoc, hjπ]
    exact C.e.over⟩
  have hf : IsFinite f.hom := inferInstanceAs (IsFinite (i ≫ p ≫ j))
  have hu : f.hom ≫ P.u = C.e.hom ≫ p ≫ a := by
    change (i ≫ p ≫ j) ≫ P.u = i ≫ p ≫ a
    rw [Category.assoc, Category.assoc, hju]
  obtain ⟨hs,ht⟩ := M.part_cartesian e C
  obtain ⟨k,ks,kt,kr⟩ := P.arrow_map C.complex f (C.map ≫ pullback.fst D.t (p ≫ a))
    (by rw [hu]; exact ht.w) (by rw [hu]; exact hs.w.symm)
  have sq : IsPullback k C.atlas.t R₀.t f.hom := by
    refine IsPullback.of_right ?_ kt P.target
    rw [kr,hu]
    exact ht
  refine ⟨Q,f,k,hQ,hu,kr,hf,MorphismProperty.of_isPullback (P := @IsFinite) sq.flip hf,ks,sq,?_⟩
  have hw : IsOpenImmersion ((Q.v.hom ≫ i) ≫ p) := by
    apply window_open_of_normalization
    rw [M.O.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hQ (Set.mem_range_self x)
  change IsImmersion (Q.v.hom ≫ i ≫ p ≫ j)
  rw [← Category.assoc Q.v.hom i, ← Category.assoc _ p j]
  infer_instance

include C

/-- No input window, representation, or choice of finite quotient. -/
theorem window_of_sheet_estimates (P : RelativeScalarAtlas D b J₀)
    (est : SheetFibreEstimates G H J₀ L) :
    ComplexWindow M.action (p ⁻¹ᵁ M.O) := by
  obtain ⟨hl,ha,hn,hd,_⟩ := M.part_geometry e C
  obtain ⟨Q,f,k,_,_,_,hf,hk,ks,kt,imm⟩ := M.immersed_part_data e C P
  let K : ImmersedPatch J₀ := ⟨C.atlas,C.complex,M.part_base e C,hn,C.saturatedConnected,
    hd,f,k,ks,kt,Q⟩
  obtain ⟨F,r,good⟩ := est.hasSheet K
  exact M.window_of_hasSheet e C Q r good

/-- Specialize to the genuine period-domain lifts on the original fibre. -/
theorem window_of_real_local_lift [IsSFT (pullback.fst b D.p)]
    (lifts : RealLocalLift.{i} (RelativeDiagonal.J₀ D b)) (est : lifts.cover.SheetEstimate) :
    ComplexWindow M.action (p ⁻¹ᵁ M.O) := by
  let P := lifts.cover
  let := P.addW
  let := P.modW
  let := P.normV
  let := P.modV
  let := P.finV
  let := P.count
  let := P.flagAction
  let := FlagIsometry.finiteDimensional_real P.b
  exact M.window_of_sheet_estimates e C (RelativeDiagonal.scalarAtlas D b) est

end Positive.Whole.NormalModification

#print axioms SelectedFrame.Restriction.hasSheet_of_atlasBound
#print axioms SheetFibreEstimates.hasSheet
#print axioms Whole.NormalModification.immersed_part_data
#print axioms Whole.NormalModification.window_of_sheet_estimates
#print axioms Whole.NormalModification.window_of_real_local_lift
end
