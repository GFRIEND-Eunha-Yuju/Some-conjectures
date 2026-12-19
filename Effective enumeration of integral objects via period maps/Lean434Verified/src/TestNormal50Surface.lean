import TestNormal50Prime
import TestProgram48

/-! # Arithmetic failure detects exceptional loops in finite quotients

We start before `PersistentCurve` forgets the failed flag. The centre is chosen
once, before any test resolution, quotient, or prime. Existence of a cover
étale over the entire smooth locus uses the intrinsic resolution, not the
possibly smaller open supplied by the period hypothesis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS OAI.NumberTheory.Vojta.Geometry
open Q478.External Q478.Cover Q478.Res Q478.Res.Glue Positive Positive.Active Positive.PathGeneration
open Positive.ResolutionGerms Positive.ResolutionFinite Positive.ResolutionArrows Positive.ResolutionAnalytic
open Positive.Whole Positive.Whole.ConnectedCurve Positive.Whole.Seven44 Positive.TransportAdapter
open NumberField ZeroJoin
open scoped Classical TensorProduct ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v

namespace Positive.TheoremSix.Isolated.Normal50
open Normal46 FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut
local notation "s₀" => Sp.pt (RingHom.id ℂ)

section Centre
variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries D.Q} {period : J.obj.ratPt → Set (D.Domain b)}

/-- The inclusion of the fibre is nonzero in a finite quotient of the
*ambient* resolution group, at every basepoint and for every resolution. -/
def DetectedAt (J : ComplexAtlas R) (x : J.reduced.obj.ratPt) : Prop :=
  ∀ {Y : Scheme.{0}} {j : Y ⟶ J.reduced.obj.X} [IsOpenImmersion j]
    {N : Resolution.Model (j ≫ J.reduced.obj.π)} {q : N.Y ⟶ J.reduced.obj.X}
    (hq : N.Resolves j J.reduced.obj.π q), DenseRange j →
    ∀ a : ↥(q.an hq.over ⁻¹' {x}),
      ∃ (Q : FiniteImage (FundamentalGroup (N.π.An s₀) a.val))
        (γ : FundamentalGroup ↥(q.an hq.over ⁻¹' {x}) a), restricted a Q γ ≠ 1

theorem detected_of_no_flag [IsAffine R.U] (hn : nnNormal J.reduced.obj.X)
    (hd : topologicalKrullDim R.U ≤ 2) (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    {x : J.reduced.obj.ratPt} (no : letI := D.flagAction b Γ hΓ
      ¬ AtFlag (I := J.reduced) Γ (fun y ↦ Subtype.val '' period (J.objPoints y)) x) :
    DetectedAt J x := by
  let := D.flagAction b Γ hΓ
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have dim := (Normal46.isolated J hn hd).2
  intro Y j _ N q hq hj a
  let M := asOpen N
  have hm : M.Resolves j.opensRange.ι J.reduced.obj.π q := resolves_asOpen N hq
  have dense : DenseRange j.opensRange.ι := by rw [DenseRange,j.opensRange.range_ι]; exact hj
  let H := nodeRepresentatives (I := J.reduced) dim hr hi hl J.reductionObj hm
  have fail := mt (atFlag_iff_liftsLoops (I := J.reduced) (obs := period ∘ J.objPoints)
    hn hm dense H x).mpr no
  have := IsQuasiProjective.isSeparated N.π
  have : QuasiCompact N.π := IsQuasiProjective.quasiCompact
  have : IsSFT N.π := ⟨⟩
  let Y' : SchFT ℂ := ⟨N.Y,N.π⟩
  have : Group.FG (FundamentalGroup (N.π.An s₀) a.val) :=
    Positive.Active.Deng.TensorMonodromy.smooth_pi1_fg (O := Y') a.val
  exact detected_loop H fail a

/-- A prime visible above the *full* smooth locus. The fibre is nonempty
by `CurveAt`; no assumption of a pointed intrinsic resolution is made. -/
theorem intrinsic_prime [IsAffine R.U] (hn : nnNormal J.reduced.obj.X)
    {x : J.reduced.obj.ratPt} (curve : CurveAt J x) (detect : DetectedAt J x) :
    ∃ n : ℕ, n.Prime ∧ LargePrime J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π x n := by
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : AlgebraicGeometry.IsReduced J.reduced.obj.X := by
    refine @isReduced_of_isReduced_stalk _ fun x ↦ ?_
    have : IsDomain (J.reduced.obj.X.presheaf.stalk x) := (hn x).1
    infer_instance
  obtain ⟨_,dense,N,q,hq,_⟩ := intrinsic_resolution J.reduced
  obtain ⟨y,hy⟩ := (curve hq dense).2.2.1.nonempty
  let a : ↥(q.an hq.over ⁻¹' {x}) := ⟨y,hy⟩
  obtain ⟨Q,γ,hγ⟩ := detect hq dense a
  obtain ⟨n,hp,div⟩ := prime_factor a Q γ hγ
  exact ⟨n,hp,large_of_factor hq dense x a Q n hp div⟩

/-- Stronger than the previous persistent-curve alternative: the same
singular point supports a thick branch and all the finite detections. -/
def RamifiedCurve (J : ComplexAtlas R) : Prop :=
  topologicalKrullDim R.U = 2 ∧ topologicalKrullDim J.reduced.obj.X = 2 ∧
  (J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ.Finite ∧
  ∃ x : J.reduced.obj.ratPt, x.val.support ∉ J.reduced.obj.π.smoothLocus ∧
    CurveAt J x ∧ DetectedAt J x ∧
    ∃ n : ℕ, n.Prime ∧ LargePrime J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π x n

theorem RamifiedCurve.persistent (h : RamifiedCurve J) : PersistentCurve J := by
  obtain ⟨d,e,f,x,hx,c,_⟩ := h
  exact ⟨d,e,f,x,hx,c⟩
end Centre

section Certificates
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D] [IsAffineHom D.p]
  [LocallyOfFiniteType D.p] [QuasiCompact D.t] [QuasiSeparated D.t]
  {K : IntermediateField ℚ ℂ} [NumberField K] {b : Sp K ⟶ S}
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} [IsAffine R.U]

theorem certificates_or_ramified (ρ : K →+* ℂ) (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (hn : nnNormal J.reduced.obj.X) (hd : topologicalKrullDim R.U ≤ 2) (hp : SevenPeriod J) :
    CertificateCondition D b ∨ RamifiedCurve J := by
  cases hp with
  | resolved hr hi hf ha hl =>
    rcases certificates_or_exceptional ρ hn hd P hr hi hf ha hl with ok | fail
    · exact Or.inl ok
    obtain ⟨_,_,_,_,_,_,_,_,_,Q,bad⟩ := fail
    obtain ⟨x,hx,no⟩ := bad.centre
    have h := (AtlasReduction.ι R.U).dim_le_of_locallyQuasiFinite
    have eq := dim_of_singular (I := J.reduced) hn (h.trans hd) hx
    have c : CurveAt J x := curve_of_no_flag hn hd hr hi hl no
    have det : DetectedAt J x := detected_of_no_flag hn hd hr hi hl no
    exact Or.inr ⟨le_antisymm hd (eq.ge.trans h),eq,(Normal46.isolated J hn hd).1,x,hx,c,det,
      intrinsic_prime hn c det⟩
end Certificates

section Seven
variable {K : IntermediateField ℚ ℂ} [NumberField K] {rows : List (List (𝓞 K))}
    {S : Finset (FinPlace K)} (h : Presents S rows)
    (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
    [IsAffine D.U] [LocallyOfFiniteType D.p]
    (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
    [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
    [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
    (t : Tests F D)
include t

/-- §7 on the original stack. Nothing about the residual finiteness of π₁,
monodromy size, projective nodes, or the shape of the branches is assumed. -/
theorem infinite_forces_ramified (ρ : K →+* ℂ)
    (hn : nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U)
    (hd : topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U ≤ 2) :
    letI := affine_sft D (Sp.map ρ ≫ h.generic)
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
    Infinite (Skeleton (restrictStack F h.generic).EssImageSubcategory) →
    RamifiedCurve (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) := by
  obtain ⟨U,A,B,_,_,_,_,d,w,k,⟨T⟩⟩ := PlaceCount.affine_chart D
  let := coefficients T
  obtain ⟨r,v,p,q,E,unitCode,invCode,hv,H,hq,hE⟩ := exists_original_codes T
  obtain ⟨c,rep⟩ := exists_input K rows v p q E unitCode invCode
  let := affine_sft D (Sp.map ρ ≫ h.generic)
  intro hp inf
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U := ChartFiniteType.fiber_affine T _
  rcases certificates_or_ramified ρ (RelativeDiagonal.scalarAtlas D _) (normal_reduction hn) hd hp
    with hc | bad
  · obtain ⟨_,a,_⟩ := program_of_condition.{u,v} c K rows d w k r v p q E unitCode invCode rep S h
      D F t U A B T hv H hq hE hc
    exact (not_finite_iff_infinite.mpr inf a.finite).elim
  · exact bad
end Seven
end Positive.TheoremSix.Isolated.Normal50
end
