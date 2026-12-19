import TestNormal46

/-! # The low-dimensional quotient on the given saturated open

We work on the actual finite patch of a normalized node, not an unrelated
smooth surface. No continuation is imposed on an exceptional fibre. The
result here is a cover of the quotient open, not an extension over the
modification. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS OAI.NumberTheory.Vojta.Geometry
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Cover.BoundaryInertia Positive Positive.PathGeneration Positive.Active
open Positive.Whole Positive.Whole.ConnectedCurve Positive.TransportAdapter
open Positive.OrderComparison Positive.Resolved PathGeneration.LocalSystem Q478.Twelve.PeriodFrames HypothesisCut
open scoped TensorProduct ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

namespace Positive.TheoremSix.Isolated.Normal46
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
attribute [local instance] discreteGL discreteGL_spec ImmersedPatch.laws ImmersedPatch.affine
  ImmersedPatch.finite FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT SelectedFrame.Restriction.top

section Open
variable {B : Atlas (Sp ℂ)} {I : ComplexAtlas B} (Q : FinitePatch I)

theorem saturated : B.s ⁻¹' range Q.v.hom = B.t ⁻¹' range Q.v.hom :=
  Set.ext Q.orbit.sat

abbrev openAtlas := RestrictedAtlas.atlas I Q.v (saturated Q)
abbrev openComplex := RestrictedAtlas.complex I Q.v (saturated Q)

/-- Keep the same finite étale quotient, now with the source as object atlas. -/
def onOpen : FinitePatch (openComplex Q) := by
  have : IsOpenImmersion (𝟙 Q.T : Q.T ⟶ Q.T).hom := inferInstanceAs (IsOpenImmersion (𝟙 Q.T.X))
  refine ⟨Q.O,Q.T,𝟙 Q.T,Q.g,⟨?_,?_,?_⟩,?_,Q.pos⟩
  · exact fun r ↦ iff_of_true ⟨_,rfl⟩ ⟨_,rfl⟩
  · intro Y r x y hx hy
    change r ≫ (openAtlas Q).s = x ≫ 𝟙 Q.T.X at hx
    change r ≫ (openAtlas Q).t = y ≫ 𝟙 Q.T.X at hy
    rw [Category.comp_id] at hx hy
    rw [← hx,← hy,Category.assoc,Category.assoc,
      (FiniteModelWindow.restricted_orbits Q.orbit (saturated Q)).1]
  · intro x y he
    simpa only [SFT.pt_id] using (FiniteModelWindow.restricted_orbits Q.orbit (saturated Q)).2 x y he
  · exact denseRange_id
end Open

variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries D.Q} {period : J.obj.ratPt → Set (D.Domain b)}

/-- A frame over the original quotient open, with all observed orbits prescribed. -/
theorem window_frame [IsAffine R.U]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (P : ImmersedPatch J) :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    ∃ (K : ∀ x : P.patch.T.ratPt, LiftGerm (Flag (D.model b)) x)
      (F : SelectedFrame (J₀ := openComplex P.patch) Γ W K (𝟙 (openComplex P.patch).obj) (onOpen P.patch)),
      ∀ x y, y ∈ F.A x → MulAction.orbit Γ (F.q x y) =
        Subtype.val '' period (P.f.pt (P.patch.v.pt y)) := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  let Q := P.patch
  let I := openComplex Q
  let obs := fun y : Q.T.ratPt ↦ Subtype.val '' period (P.f.pt (Q.v.pt y))
  have fin (d) : (obs ⁻¹' {d}).Finite := by
    have f1 := (hf (Subtype.val ⁻¹' d)).preimage' (f := P.f.pt)
      (fun y _ ↦ Set.finite_coe_iff.mp (P.f.finite_pointsFiber y))
    refine (f1.preimage (f := Q.v.pt) (Q.v.isOpenEmbedding_pt _).injective.injOn).subset ?_
    intro y hy
    change period (P.f.pt (Q.v.pt y)) = Subtype.val ⁻¹' d
    change Subtype.val '' period (P.f.pt (Q.v.pt y)) = d at hy
    rw [← hy,Set.preimage_image_eq _ Subtype.val_injective]
  have inv (z) : obs (I.source z) = obs (I.target z) := by
    obtain ⟨u,us,ut⟩ := arrows_of_squares I P.J Q.v (RestrictedAtlas.map P.J Q.v (saturated Q))
      (RestrictedAtlas.source P.J Q.v (saturated Q)).symm (RestrictedAtlas.target P.J Q.v (saturated Q)).w z
    obtain ⟨v,vs,vt⟩ := arrows_of_squares P.J J P.f P.b P.source P.target.w u
    unfold obs
    rw [← us,← ut,← vs,← vt,ha v]
  have up := pure_on_node_test (I := P.J) dim hr hi hl P.f Q.v.hom Q.v.over
  have hat (x) : AtFlag (I := I) Γ obs x :=
    AtFlag.of_factor (I := I) up.flags x id regAt_id (Filter.EventuallyEq.rfl)
  obtain ⟨K,eq,orb,hor⟩ := germs_of_flags (I := I) fin inv hat
  have : IsFinite (𝟙 I.obj : I.obj ⟶ I.obj).hom := inferInstanceAs (IsFinite (𝟙 Q.T.X))
  have : IsAffine (openAtlas Q).U := Q.affT
  have hpos := Q.pos.trans_le (dim_le_of_flat_surjective Q.g.hom)
  obtain ⟨F⟩ := SelectedFrame.exists_of_comparison (G := Γ) (H := W)
    (nnNormal_of_open Q.v.hom P.normal) hpos (onOpen Q) (𝟙 I.obj) (𝟙 (openAtlas Q).R)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) orb
    (holAt_subgroupAction b D.Q (Complex.I ^ D.weight) (D.form b) Γ hΓ) hor
  refine ⟨K,F,fun x y hy ↦ ?_⟩
  rw [F.eq,Function.comp_apply,LiftGerm.extend_eq _
    (y := (𝟙 I.obj : I.obj ⟶ I.obj).pt y) (F.sub x hy),eq]
  simp only [SFT.pt_id]
  rfl

/-- The target belongs to a refinement of any specified initial quotient of
this frame, and is obtained from the same compactified sheet. -/
theorem refinement {B : Atlas (Sp ℂ)} {I : ComplexAtlas B} {Q : FinitePatch I}
    {K : ∀ x : I.obj.ratPt, LiftGerm (Flag (D.model b)) x}
    (hΓ : Γ ≤ realIsometries D.Q) :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    ∀ (F : SelectedFrame Γ W K (𝟙 I.obj) Q), PureFrameGrading.Compatible b Γ F.A F.q →
      topologicalKrullDim Q.O.X ≤ 2 → ∀ (u : F.Restriction) (_Y : WindowCompletion Q.O)
        (start : FiniteImage (F.C.loopGroup u.b)),
      ∃ (q : FiniteImage (F.C.loopGroup u.b)) (A : SchFT ℂ) (π : A ⟶ Q.O),
        q.map.ker ≤ start.map.ker ∧ Realizes u.monodromy q π ∧ OpenTarget A := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  intro F hc hd u Y start
  obtain ⟨_,_,_,_,_,_,_,T,_,hk,_,_,_,_,_,hb⟩ := u.positive_at_length_low hc Y start 0 hd
  have := T.B.smooth
  have := T.B.proj
  have := T.B.integral
  have := T.B.op
  have : IsDominant T.B.w.hom := ⟨T.B.dense⟩
  exact ⟨T.q,T.A,T.π,hk,T.real,OpenTarget.of_pair (X := T.A) (Y := T.B.Z)
    (Q.pos.trans_eq T.sheet_dim.symm) hb T.B.v.hom T.B.w.hom (T.B.w.over.trans T.B.v.over.symm)⟩

/-- No loop test, no preselected lift on the original chart, and no positivity
hypothesis. The bound can be on this quotient alone. -/
theorem window_quotient [IsAffine R.U]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (P : ImmersedPatch J) (hd : topologicalKrullDim P.patch.O.X ≤ 2) :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    ∃ (K : ∀ x : P.patch.T.ratPt, LiftGerm (Flag (D.model b)) x)
      (F : SelectedFrame (J₀ := openComplex P.patch) Γ W K (𝟙 (openComplex P.patch).obj) (onOpen P.patch)),
      (∀ x y, y ∈ F.A x → MulAction.orbit Γ (F.q x y) =
        Subtype.val '' period (P.f.pt (P.patch.v.pt y))) ∧
      PureFrameGrading.Compatible b Γ F.A F.q ∧ ∀ u : F.Restriction, QuotientTarget u := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  obtain ⟨K,F,eq⟩ := window_frame dim hr hi hf ha hl P
  have hc : PureFrameGrading.Compatible b Γ F.A F.q := by
    apply PureFrameTate.of_pure (hΓ := hΓ)
    intro x y hy
    have h : F.q x y ∈ Subtype.val '' period (P.f.pt (P.patch.v.pt y)) := by
      rw [← eq x y hy]
      exact MulAction.mem_orbit_self _
    obtain ⟨v,_,e⟩ := h
    rw [← e]
    exact v.property
  refine ⟨K,F,eq,hc,fun u ↦ ?_⟩
  obtain ⟨Y⟩ := P.patch.exists_windowCompletion
  obtain ⟨q,A,π,_,real,target⟩ := refinement hΓ F hc hd u Y
    (ofHom (1 : F.C.loopGroup u.b →* Multiplicative (ZMod 1)))
  exact ⟨q,A,π,real,target⟩

/-- The cover is on the actual quotient `P.patch.O` of each immersed patch. -/
theorem open_target_of_normal [IsAffine R.U]
    (hn : nnNormal J.reduced.obj.X) (hd : topologicalKrullDim R.U ≤ 2)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (P : ImmersedPatch J) :
    ∃ (A : SchFT ℂ) (π : A ⟶ P.patch.O), IsFinite π.hom ∧ Etale π.hom ∧
      Surjective π.hom ∧ topologicalKrullDim A.X ≤ 2 ∧ OpenTarget A := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  have bound := (patch_dim P.patch).trans (P.f.hom.dim_le_of_locallyQuasiFinite.trans hd)
  obtain ⟨K,F,_,_,ok⟩ := window_quotient (isolated J hn hd).2 hr hi hf ha hl P bound
  obtain ⟨u⟩ := F.has_restriction
  obtain ⟨q,A,π,⟨hfin,het,hs,_⟩,target⟩ := ok u
  exact ⟨A,π,hfin,het,hs,π.hom.dim_le_of_locallyQuasiFinite.trans bound,target⟩

#print axioms window_frame
#print axioms refinement
#print axioms window_quotient
#print axioms open_target_of_normal
end Positive.TheoremSix.Isolated.Normal46
end
