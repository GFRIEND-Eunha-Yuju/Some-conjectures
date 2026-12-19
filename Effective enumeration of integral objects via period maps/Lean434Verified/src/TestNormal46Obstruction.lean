import TestNormal46Window

/-! # The normalized-node alternative in dimension at most two

Only failure of the *whole* construction is tested. The lifting test is a
consequence in the negative branch, not a hypothesis on the input period.
The dimension of the exceptional fibre is its scheme dimension. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS OAI.NumberTheory.Vojta.Geometry
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Cover.BoundaryInertia Positive Positive.PathGeneration Positive.Active
open Positive.Whole Positive.Whole.ConnectedCurve Positive.TransportAdapter
open Positive.OrderComparison Positive.Resolved PathGeneration.LocalSystem Q478.Twelve.PeriodFrames HypothesisCut
open scoped Classical TensorProduct ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

namespace Positive.TheoremSix.Isolated.Normal46
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
attribute [local instance] discreteGL discreteGL_spec ImmersedPatch.laws ImmersedPatch.affine
  ImmersedPatch.finite FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT SelectedFrame.Restriction.top NormalModification.qc

section Geometry
variable {B : Atlas (Sp ℂ)} {I : ComplexAtlas B}

theorem dim_of_singular (hn : nnNormal I.obj.X) (hd : topologicalKrullDim I.obj.X ≤ 2)
    {x : I.obj.X} (hx : x ∉ I.obj.π.smoothLocus) : topologicalKrullDim I.obj.X = 2 := by
  have : IsSFT I.obj.π := I.objFT
  have h : 1 < Order.coheight x := lt_of_not_ge fun le ↦ hx (Scheme.Hom.mem_smoothLocus.mpr
    (Q478.TheoremSeven.smooth_normal_codim_one I.obj.π hn x le).formal)
  have h' : 2 ≤ Order.coheight x := by
    simpa only [one_add_one_eq_two] using (ENat.add_one_le_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mpr h
  apply le_antisymm hd
  simpa using (WithBot.coe_le_coe.mpr h').trans (Scheme.coheight_le_dim x)

/-- The infinite analytic fibre cannot be absorbed into a zero-dimensional
closed subscheme. Conversely it is contained in the exceptional boundary. -/
theorem fibre_dim {U : I.obj.X.Opens} {N : Resolution.Model (U.ι ≫ I.obj.π)}
    {q : N.Y ⟶ I.obj.X} (hq : N.Resolves U.ι I.obj.π q) (hd : topologicalKrullDim I.obj.X ≤ 2)
    {x : I.obj.ratPt} (hx : x.val.support ∉ U) (inf : (q.an hq.over ⁻¹' {x}).Infinite) :
    topologicalKrullDim (q.fiber x.val.support) = 1 := by
  have := hq.projective
  have := IsProjective.isProper q
  have sub : q ⁻¹' {x.val.support} ⊆ (range N.j)ᶜ := by
    rintro _ he ⟨z,rfl⟩
    change q (N.j z) = x.val.support at he
    rw [← Scheme.Hom.comp_apply,hq.comm] at he
    exact hx (he ▸ z.property)
  have bd := (model_bounds N (U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hd)).2
  apply le_antisymm
  · rw [IsHomeomorph.topologicalKrullDim_eq _ (q.fiberHomeo x.val.support).isHomeomorph]
    exact (Topology.IsEmbedding.inclusion sub).isInducing.topologicalKrullDim_le.trans bd
  apply (WithBot.one_le_iff_pos _).mpr
  by_contra! h
  have : IsLocallyNoetherian (q.fiber x.val.support) := by unfold Scheme.Hom.fiber; infer_instance
  have := IsLocallyArtinian.of_topologicalKrullDim_le_zero h
  have : Finite (q.fiber x.val.support) := finite_of_compact_of_discrete
  have fin := Set.finite_coe_iff.mp ((q.fiberHomeo x.val.support).finite_iff.mp inferInstance)
  apply inf
  refine Set.Finite.of_injOn (f := fun y ↦ y.val.support) ?_ ?_ fin
  · intro y hy
    change q.an hq.over y = x at hy
    exact (Scheme.pt.support_pt q y.val).symm.trans (congrArg (fun z ↦ z.val.support) hy)
  · exact fun y _ z _ he ↦ Subtype.ext (Scheme.pt.rational_ext N.π y.property z.property he)
end Geometry

variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries D.Q} {period : J.obj.ratPt → Set (D.Domain b)}

/-- The failure has an intrinsic germ downstairs. In particular it cannot
be removed by changing representatives upstairs. -/
def Exceptional (hΓ : Γ ≤ realIsometries D.Q) (period : J.obj.ratPt → Set (D.Domain b))
    (P : ImmersedPatch J) : Prop :=
  letI := D.flagAction b Γ hΓ
  topologicalKrullDim P.R.U = 2 ∧ (bad (I := P.J) J P.f).Finite ∧
  ∃ x ∈ bad (I := P.J) J P.f, x.val.support ∉ P.J.obj.π.smoothLocus ∧
    ¬ AtFlag (I := P.J) Γ (fun y ↦ Subtype.val '' period (P.f.pt y)) x ∧
    ∃ (N : Resolution.Model (P.J.obj.π.smoothLocus.ι ≫ P.J.obj.π))
      (q : N.Y ⟶ P.J.obj.X) (hq : N.Resolves P.J.obj.π.smoothLocus.ι P.J.obj.π q),
      DenseRange P.J.obj.π.smoothLocus.ι ∧ Surjective q ∧ topologicalKrullDim N.Y ≤ 2 ∧
      topologicalKrullDim ↥(range N.j)ᶜ ≤ 1 ∧ topologicalKrullDim (q.fiber x.val.support) = 1 ∧
      (q.an hq.over ⁻¹' {x}).Infinite ∧
      ∃ H : ∀ z, Representative D b Γ hΓ ((period ∘ P.f.pt) ∘ q.an hq.over) z,
        ¬ NodeCharts.LiftsLoops H (q.an hq.over ⁻¹' {x})

/-- In the successful branch the restriction belongs to a frame over the
entire normal part. A frame over just `P.patch.T` would not suffice. -/
theorem quotient_or_exceptional [IsAffine R.U]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (P : ImmersedPatch J) (hd : topologicalKrullDim P.R.U ≤ 2) :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    (∃ (K : ∀ x : P.J.obj.ratPt, LiftGerm (Flag (D.model b)) x)
      (F : SelectedFrame Γ W K (𝟙 P.J.obj) P.patch) (u : F.Restriction), QuotientTarget u) ∨
      Exceptional hΓ period P := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  have : AlgebraicGeometry.IsReduced P.J.obj.X := by
    refine @isReduced_of_isReduced_stalk _ fun x ↦ ?_
    have : IsDomain (P.J.obj.X.presheaf.stalk x) := (P.normal x).1
    infer_instance
  obtain ⟨_,dense,N,q,hq,sur⟩ := intrinsic_resolution P.J
  let H := nodeRepresentatives dim hr hi hl P.f hq
  by_cases test : ∀ x ∈ bad (I := P.J) J P.f, x.val.support ∉ P.J.obj.π.smoothLocus →
      (q.an hq.over ⁻¹' {x}).Infinite → NodeCharts.LiftsLoops H (q.an hq.over ⁻¹' {x})
  · obtain ⟨K,F,eq⟩ := frame_of_exceptional_loops dim hr hi hf ha hl P hq dense test
    have hc := compatible_of_orbits (hΓ := hΓ) P F eq
    obtain ⟨u⟩ := F.has_restriction
    obtain ⟨Y⟩ := P.patch.exists_windowCompletion
    obtain ⟨m,A,π,_,real,target⟩ := refinement hΓ F hc ((patch_dim P.patch).trans hd) u Y
      (ofHom (1 : F.C.loopGroup u.b →* Multiplicative (ZMod 1)))
    exact Or.inl ⟨K,F,u,m,A,π,real,target⟩
  · push Not at test
    obtain ⟨x,hx,ns,inf,no⟩ := test
    have ne := mt (atFlag_iff_liftsLoops (I := P.J) (obs := period ∘ P.f.pt)
      P.normal hq dense H x).mp no
    obtain ⟨dN,bd⟩ := model_bounds N
      (P.J.obj.π.smoothLocus.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hd)
    exact Or.inr ⟨dim_of_singular (I := P.J) P.normal hd ns,bad_finite (I := P.J) P.f dim,
      x,hx,ns,ne,N,q,hq,dense,sur,dN,bd,fibre_dim (I := P.J) hq hd ns inf,inf,H,no⟩

#print axioms dim_of_singular
#print axioms fibre_dim
#print axioms quotient_or_exceptional
end Positive.TheoremSix.Isolated.Normal46
end
