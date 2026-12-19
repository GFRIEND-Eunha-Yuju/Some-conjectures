import WholeImmersedWindow

/-! # One canonical section on one sheet of the actual normalized node

The choices before the section test are available at any prescribed depth.
They do not require positivity of the canonical line. The test is on the
compactification of one sheet, but the finite image and its realization
are retained for RET on the entire part.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe i

namespace Positive.Active

/-- A global pluricanonical section after subtracting the specified line.
In particular a nonzero section of an untwisted power is not the test. -/
def CanonicalCut (Y : SchFT ℂ) (H : Y.X.Line) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (σ : Γ(Bridge.sheaf (canonical Y.π ^ m / H), ⊤)), σ ≠ 0

private theorem cut_iff {Y : SchFT ℂ} [IsIntegral Y.X] [IsProjective Y.π]
    {H : Y.X.Line} (hH : Big H) : CanonicalCut Y H ↔ Big (canonical Y.π) := by
  have := IsProjective.isProper Y.π
  constructor
  · rintro ⟨m,hm,σ,hσ⟩
    have he := Q478.External.eff_of_nonzero_section Y.π _ σ hσ
    have hb := hH.mul_eff he
    rw [mul_div_cancel] at hb
    exact hb.of_pow hm
  · intro hb
    have := QuasiCompact.compactSpace_of_compactSpace Y.π
    have := quasiSeparatedSpace_of_quasiSeparated Y.π
    obtain ⟨m,hm,he⟩ := hb.exists_eff_div H
    exact ⟨m,hm,nonzero_section_of_eff Y.π _ he⟩

namespace SelectedFrame
open PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.sm
  WindowCompletion.integral WindowCompletion.proj WindowCompletion.inc FinitePatch.irr
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {Q : FinitePatch J}
  {F : SelectedFrame G H L f Q}

namespace Restriction.Twisted
variable {r : F.Restriction} {W : WindowCompletion Q.O} {D : W.T.X.Line} {l : ℕ}
  (T : r.Twisted W D l) (j : ProjectiveEmbedding T.B.Z.π)

/-- Exact test for this model, not a claim about all sheets of the cover. -/
theorem hyperplane_iff : CanonicalCut T.B.Z (pullLine j) ↔ Big (canonical T.B.Z.π) := by
  have := T.B.integral
  have := T.B.proj
  exact cut_iff (pullLine_ample j).big

/-- The deep model's boundary-corrected line can replace the hyperplane.
No independent positivity or comparison hypothesis is needed for it. -/
theorem twist_iff (k : ℕ) (hk : k ≤ l + 1) :
    CanonicalCut T.B.Z (T.B.twist D k) ↔ CanonicalCut T.B.Z (pullLine j) := by
  have := T.B.integral
  have := T.B.proj
  exact (cut_iff (T.big k hk)).trans (T.hyperplane_iff j).symm

/-- Preserve the very same finite image and RET realization; the open in
its cover need only meet the chosen irreducible sheet. -/
theorem hasSheet_of_section (h : CanonicalCut T.B.Z (pullLine j)) : r.HasSheet :=
  ⟨T.q,T.A,T.π,T.real,T.B.C,T.B.Z,T.B.irr,T.B.smooth,T.B.integral,T.B.proj,
    T.B.v,T.B.w,T.B.op,T.B.inc,T.B.dense,(T.hyperplane_iff j).mp h⟩

end Restriction.Twisted

/-- Choices preceding the test, including the hyperplane of a genuine
projective embedding of the selected sheet's compactification. -/
structure SectionModel (F : SelectedFrame G H L f Q) (l : ℕ) where
  r : F.Restriction
  W : WindowCompletion Q.O
  D : W.T.X.Line
  T : r.Twisted W D l
  j : ProjectiveEmbedding T.B.Z.π

/-- The ample line used for deep reduction is on the base, not a
hypothesis on the canonical bundle of the sheet. -/
theorem exists_sectionModel (F : SelectedFrame G H L f Q) (l : ℕ) :
    Nonempty (F.SectionModel l) := by
  obtain ⟨r⟩ := F.has_restriction
  obtain ⟨W⟩ := Q.exists_windowCompletion
  obtain ⟨D,hD⟩ := IsProjective.exists_isAmple W.T.π
  obtain ⟨T⟩ := r.exists_twisted W hD.big l
  obtain ⟨ι,hι,g,hg⟩ := T.B.proj.embedding
  let _ := Fintype.ofFinite ι
  exact ⟨⟨r,W,D,T,⟨ι,_,(Fintype.equivFin ι).symm,g,hg⟩⟩⟩

end SelectedFrame
end Positive.Active

namespace Positive.Whole.NormalModification
attribute [local instance] NormalModification.qc FinitePatch.inc PolarizedCover.addW
  PolarizedCover.modW PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
  PolarizedCover.count PolarizedCover.flagAction
variable {S Z : Scheme.{0}} {D : Atlas S} {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ} {b : Sp ℂ ⟶ S}
  {A : AtlasAction D a π} (M : NormalModification A) [IsAffine Z] [GroupoidLaws D]
  (e : π ≫ b = a ≫ D.p) [LocallyOfFiniteType π] [IsSFT (pullback.fst b D.p)]
local notation "p" => M.O.ι.fromNormalization

/-- The comparison on objects is fixed by the original node, independently
of the chosen dense patch or the frame system. -/
def partFibre (C : Positive.Active.Part (M.complex e)) : C.complex.obj ⟶ (RelativeDiagonal.J₀ D b).obj :=
  ⟨C.e.hom ≫ p ≫ pullback.lift π a e, by
    change (C.e.hom ≫ p ≫ pullback.lift π a e) ≫ pullback.fst b D.p = C.complex.base
    rw [Category.assoc,Category.assoc,pullback.lift_fst]
    exact C.e.over⟩

variable [IsClosedImmersion (pullback.lift π a e)]

/-- Build frames on the *specified* patch, rather than asking for estimates
on every immersed patch. The arrow map is Cartesian over the target, and
the inclusion in the smooth locus is used to prove the immersion. -/
def frameOn (C : Positive.Active.Part (M.complex e)) (Q : FinitePatch C.complex)
    (hQ : Set.range Q.v.hom ⊆ C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z)))
    (P : PolarizedCover (RelativeDiagonal.J₀ D b)) :
    letI := FlagIsometry.finiteDimensional_real P.b
    SelectedFrame P.Γ P.W ((RelativeDiagonal.J₀ D b).liftReduced P.selected) (M.partFibre e C) Q := by
  letI := FlagIsometry.finiteDimensional_real P.b
  apply Classical.choice
  obtain ⟨hl,ha,hn,hd,_⟩ := M.part_geometry e C
  let B := RelativeDiagonal.scalarAtlas D b
  let f := M.partFibre e C
  have hf : IsFinite f.hom := by
    have := M.finite
    change IsFinite (C.e.hom ≫ p ≫ pullback.lift π a e)
    infer_instance
  have hu : f.hom ≫ B.u = C.e.hom ≫ p ≫ a := by
    change (C.e.hom ≫ p ≫ pullback.lift π a e) ≫ pullback.snd b D.p = _
    rw [Category.assoc,Category.assoc,pullback.lift_snd]
  obtain ⟨hs,ht⟩ := M.part_cartesian e C
  obtain ⟨k,ks,kt,kr⟩ := B.arrow_map C.complex f (C.map ≫ pullback.fst D.t (p ≫ a))
    (by rw [hu]; exact ht.w) (by rw [hu]; exact hs.w.symm)
  have sq : IsPullback k C.atlas.t (RelativeDiagonal.R₀ D b).t f.hom := by
    refine IsPullback.of_right ?_ kt B.target
    rw [kr,hu]
    exact ht
  have hk := MorphismProperty.of_isPullback (P := @IsFinite) sq.flip hf
  have hw : IsOpenImmersion ((Q.v.hom ≫ C.e.hom) ≫ p) := by
    apply window_open_of_normalization
    rw [M.O.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hQ (Set.mem_range_self x)
  have imm : IsImmersion (Q.v ≫ f).hom := by
    change IsImmersion (Q.v.hom ≫ C.e.hom ≫ p ≫ pullback.lift π a e)
    rw [← Category.assoc Q.v.hom C.e.hom, ← Category.assoc _ p]
    infer_instance
  let K : ImmersedPatch (RelativeDiagonal.J₀ D b) :=
    ⟨C.atlas,C.complex,M.part_base e C,hn,C.saturatedConnected,hd,f,k,ks,sq,Q⟩
  exact ⟨P.boundaryFrame K⟩

local instance coverFinite {S₀ : Scheme.{0}} {R₀ : Atlas S₀} {J : ComplexAtlas R₀}
    (P : PolarizedCover J) : FiniteDimensional ℝ P.W := FlagIsometry.finiteDimensional_real P.b

variable (lifts : RealLocalLift.{i} (RelativeDiagonal.J₀ D b))

/-- All the data *before* looking for the section exist on a positive node,
for any depth. For a prescribed part and patch use `frameOn` and
`SelectedFrame.exists_sectionModel` directly. -/
theorem exists_section_data (hd : 0 < topologicalKrullDim Z) (l : ℕ) :
    ∃ (C : Positive.Active.Part (M.complex e)) (Q : FinitePatch C.complex)
      (hQ : Set.range Q.v.hom ⊆ C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z))),
      Nonempty ((M.frameOn e C Q hQ lifts.cover).SectionModel l) := by
  obtain ⟨C⟩ := M.exists_part e hd
  obtain ⟨Q,_,_,hQ,_⟩ := M.immersed_part_data e C (RelativeDiagonal.scalarAtlas D b)
  exact ⟨C,Q,hQ,(M.frameOn e C Q hQ lifts.cover).exists_sectionModel l⟩

/-- One choice of part, smooth dense chart, depth and realized sheet on this
node. The sole estimate is nonvanishing after subtracting the hyperplane. -/
def MinimalSection : Prop :=
  ∃ (C : Positive.Active.Part (M.complex e)) (Q : FinitePatch C.complex)
    (hQ : Set.range Q.v.hom ⊆ C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z))) (l : ℕ)
    (X : (M.frameOn e C Q hQ lifts.cover).SectionModel l),
    CanonicalCut X.T.B.Z (pullLine X.j)

theorem window_of_minimal_section (h : M.MinimalSection e lifts) :
    ComplexWindow M.action (p ⁻¹ᵁ M.O) := by
  obtain ⟨C,Q,_,_,X,sec⟩ := h
  exact M.window_of_hasSheet e C Q X.r (X.T.hasSheet_of_section X.j sec)

/-- Direct entry with a single section against a twist already certified by
this finite quotient. Neither the quotient nor the model is reselected. -/
theorem window_of_twist_section (C : Positive.Active.Part (M.complex e))
    (Q : FinitePatch C.complex) (hQ : Set.range Q.v.hom ⊆ C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z)))
    {l : ℕ} (X : (M.frameOn e C Q hQ lifts.cover).SectionModel l) (k : ℕ) (hk : k ≤ l + 1)
    (sec : CanonicalCut X.T.B.Z (X.T.B.twist X.D k)) :
    ComplexWindow M.action (p ⁻¹ᵁ M.O) :=
  M.window_of_minimal_section e lifts ⟨C,Q,hQ,l,X,(X.T.twist_iff X.j k hk).mp sec⟩

end Positive.Whole.NormalModification

#print axioms SelectedFrame.Restriction.Twisted.hyperplane_iff
#print axioms SelectedFrame.Restriction.Twisted.twist_iff
#print axioms SelectedFrame.Restriction.Twisted.hasSheet_of_section
#print axioms SelectedFrame.exists_sectionModel
#print axioms Whole.NormalModification.frameOn
#print axioms Whole.NormalModification.exists_section_data
#print axioms Whole.NormalModification.window_of_minimal_section
#print axioms Whole.NormalModification.window_of_twist_section
end
