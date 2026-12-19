import GenusIsolatedProgram40

/-!
# §6.1: transfer to independently chosen smooth tests

A smooth test need not be a scheme over the chosen resolution, or have
finite fibres, or meet the regular locus on every component. Work locally
on irreducible smooth opens. Where the regular inverse image is nonempty,
resolve the induced rational section by smooth-centre blowups. Where it is
empty the image is a single singular point and a constant test suffices.
The lifts obtained this way keep the prescribed real group and the original
period. No assertion of discreteness on an exceptional fibre is made.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.Active Positive.PathGeneration
open Positive.ResolutionFinite Positive.ResolutionArrows Positive.ResolutionAnalytic
open Positive.TheoremSix FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

namespace Positive.TheoremSix.Isolated
local notation "s₀" => Sp.pt (RingHom.id ℂ)
open private test_neighbourhood from ResolutionTest
open private lifts_of_open_cover from SixModificationDescent

variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {period : J.obj.ratPt → Set (D.Domain b)}

private theorem discrete_singular
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0) :
    DiscreteTopology ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have := LocallyOfFiniteType.jacobsonSpace J.reduced.obj.π
  have := LocallyOfFiniteType.isLocallyNoetherian J.reduced.obj.π
  have := QuasiCompact.compactSpace_of_compactSpace J.reduced.obj.π
  have : AlgebraicGeometry.IsNoetherian J.reduced.obj.X := {}
  have e := J.reduced.obj.π.smoothLocus.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal
  have := JacobsonSpace.of_isClosedEmbedding e
  apply JacobsonSpace.discreteTopology
  rw [← e.preimage_closedPoints]
  refine Set.Finite.of_injOn ?_ e.injective.injOn
    (finite_singular_of_dim_le_zero J.reduced.obj.π dim)
  exact fun x hx ↦ ⟨hx,x.property⟩

section Test
variable {X Y : Scheme.{0}} {π : X ⟶ Sp ℂ} {ρ : Y ⟶ Sp ℂ}
    {M : Model V} {G : Type} [Group G] [Countable G] [MulAction G (Flag M)]

omit [Countable G] [FiniteDimensional ℂ V] in
private theorem lifts_of_constant_image [Smooth π]
    (p : Y ⟶ J.reduced.obj.X) (wp : p ≫ J.reduced.obj.π = ρ)
    (onto : Function.Surjective (p.an (s := s₀) wp))
    {obs : J.reduced.obj.ratPt → Set (Flag M)} (hl : Prescribed.Lifts G (obs ∘ p.an wp))
    (f : X ⟶ J.reduced.obj.X) (wf : f ≫ J.reduced.obj.π = π) (same : (range f).Subsingleton) :
    Prescribed.Lifts G (obs ∘ f.an wf) := by
  intro x
  obtain ⟨z,hz⟩ := onto (f.an wf x)
  have wz : z.val.hom ≫ ρ = 𝟙 _ := (congrArg Scheme.pt.hom z.property).trans Sp.map_id
  let k := π ≫ z.val.hom
  have wk : k ≫ ρ = π := by rw [Category.assoc,wz,Category.comp_id]
  have eq : p.an wp ∘ k.an (s := s₀) wk = f.an wf := by
    funext y
    have ky : k.an wk y = z := by
      apply Subtype.ext
      apply Scheme.pt.ext
      change y.val.hom ≫ π ≫ z.val.hom = z.val.hom
      have wy : y.val.hom ≫ π = 𝟙 _ := (congrArg Scheme.pt.hom y.property).trans Sp.map_id
      rw [← Category.assoc,wy,Category.id_comp]
    rw [Function.comp_apply,ky,hz]
    apply J.reduced.obj.support_injective
    change (f.pt x.val).support = (f.pt y.val).support
    rw [Scheme.pt.support_pt,Scheme.pt.support_pt]
    exact same (mem_range_self _) (mem_range_self _)
  rw [← eq,← Function.comp_assoc]
  exact Prescribed.Lifts.pull k wk hl x

/-- Descent along a smooth-locus resolution onto an arbitrary smooth test,
including components supported entirely on the singular locus. -/
theorem lifts_on_isolated_test [Smooth π]
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X}
    (hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    {obs : J.reduced.obj.ratPt → Set (Flag M)} (hm : Prescribed.Translates G M)
    (hl : Prescribed.Lifts G (obs ∘ p.an hp.over))
    (f : X ⟶ J.reduced.obj.X) (wf : f ≫ J.reduced.obj.π = π) :
    Prescribed.Lifts G (obs ∘ f.an wf) := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have := J.reduced_obj_isReduced
  have := hp.projective
  have hd : DenseRange J.reduced.obj.π.smoothLocus.ι := by
    rw [DenseRange,J.reduced.obj.π.smoothLocus.range_ι]
    exact J.reduced.obj.π.dense_smoothLocus_of_perfectField
  apply lifts_of_open_cover
  intro x
  obtain ⟨A,hx,_,af,irr⟩ := test_neighbourhood π x.val.support
    (show x.val.support ∈ (⊤ : X.Opens) from trivial)
  refine ⟨A,hx,?_⟩
  let a := A.ι ≫ f
  have wa : a ≫ J.reduced.obj.π = A.ι ≫ π := by rw [Category.assoc,wf]
  have e : f.an wf ∘ A.ι.an (s := s₀) (π' := π) rfl = a.an wa := by
    funext z
    exact Subtype.ext (Scheme.pt.pt_comp _ _ _).symm
  rw [Function.comp_assoc,e]
  let U := a ⁻¹ᵁ J.reduced.obj.π.smoothLocus
  by_cases ne : Nonempty U.toScheme
  · have sub : range (U.ι ≫ a) ⊆ range J.reduced.obj.π.smoothLocus.ι := by
      rw [J.reduced.obj.π.smoothLocus.range_ι]
      rintro _ ⟨z,rfl⟩
      exact z.property
    let k := IsOpenImmersion.lift J.reduced.obj.π.smoothLocus.ι (U.ι ≫ a) sub
    have ek : (k ≫ P.j) ≫ p = U.ι ≫ a := by
      rw [Category.assoc,hp.comm]
      exact IsOpenImmersion.lift_fac ..
    obtain ⟨Z,t,d,ht,sm,sq⟩ := FibreModification.resolve_projective_section
      (A.ι ≫ π) a p U.ι (k ≫ P.j) ek
    have := ht.proper
    have : IsQuasiProjective (A.ι ≫ π) := IsQuasiProjective.of_affine _
    have := IsQuasiProjective.isSeparated (A.ι ≫ π)
    have wd : d ≫ P.π = t ≫ A.ι ≫ π := by
      rw [← hp.over,← Category.assoc,sq,Category.assoc,wa]
    have sqan : a.an (s := s₀) wa ∘ t.an rfl = p.an hp.over ∘ d.an wd := by
      funext z
      apply Subtype.ext
      change a.pt (t.pt z.val) = p.pt (d.pt z.val)
      rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,sq]
    apply ht.descend_lifts (π := A.ι ≫ π) rfl hm
    rw [Function.comp_assoc,sqan,← Function.comp_assoc]
    exact Prescribed.Lifts.pull d wd hl
  · have := discrete_singular (J := J) dim
    let u : A.toScheme → ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) :=
      fun z ↦ ⟨a z,fun h ↦ ne ⟨⟨z,h⟩⟩⟩
    have cu : Continuous u := a.continuous.subtype_mk _
    apply lifts_of_constant_image p hp.over (analytic_resolution hp s₀ hd).2.2.2.1 hl a wa
    rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩
    exact congrArg Subtype.val ((isPreconnected_range cu).subsingleton
      (mem_range_self z) (mem_range_self w))
end Test

section Transfer
variable {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    [IsAffine R.U] [Countable Γ]

/-- An arbitrary smooth test of the *original* atlas inherits local
horizontal lifts. In particular a resolution may be chosen independently
of the period data, without a comparison morphism to either ambient model. -/
theorem pure_on_smooth_test
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    {X : Scheme.{0}} {π : X ⟶ Sp ℂ} [Smooth π]
    (f : X ⟶ J.obj.X) (wf : f ≫ J.obj.π = π) :
    Pure.AfterResolution D b Γ hΓ (period ∘ f.an wf) := by
  let := D.flagAction b Γ hΓ
  have := Smooth.isReduced π
  obtain ⟨g,hg⟩ := AtlasReduction.exists_lift f
  have wg : g ≫ J.reduced.obj.π = π := by
    change g ≫ AtlasReduction.ι R.U ≫ J.obj.π = π
    rw [← Category.assoc,hg,wf]
  have eq : f.an (s := s₀) wf = J.objPoints ∘ g.an wg := by
    funext x
    apply Subtype.ext
    change f.pt x.val = (AtlasReduction.ι R.U).pt (g.pt x.val)
    rw [← Scheme.pt.pt_comp,hg]
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  obtain ⟨C⟩ := compare_exists hr hi
  rw [eq,← Function.comp_assoc]
  apply pure_of_flags
  exact lifts_on_isolated_test C.hp dim
    (obs := fun y ↦ Subtype.val '' period (J.objPoints y)) hm (C.transfer_pure hl).flags g wg

variable {B : Atlas (Sp ℂ)} {I : ComplexAtlas B}

/-- No map to a resolution of `J` occurs here. The morphism to the node
need not be finite, so it may contract positive-dimensional subvarieties. -/
theorem pure_on_node_test
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (f : I.obj ⟶ J.obj) {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ} [Smooth ρ]
    (q : Y ⟶ I.obj.X) (wq : q ≫ I.obj.π = ρ) :
    Pure.AfterResolution D b Γ hΓ ((period ∘ f.pt) ∘ q.an wq) := by
  have w : (q ≫ f.hom) ≫ J.obj.π = ρ := by rw [Category.assoc,f.over,wq]
  have eq : f.pt ∘ q.an (s := s₀) wq = (q ≫ f.hom).an w := by
    funext x
    exact Subtype.ext (Scheme.pt.pt_comp _ _ _).symm
  rw [Function.comp_assoc,eq]
  exact pure_on_smooth_test dim hr hi hl _ w

/-- Full rank on a dense open of an independently chosen resolution. Only
on the inverse image of its own isomorphism open are fibres asserted finite.
In particular that open need not avoid the ambient singular points. -/
theorem rank_on_node_resolution
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (f : I.obj ⟶ J.obj) [IsFinite f.hom] {U : I.obj.X.Opens}
    {N : Resolution.Model (U.ι ≫ I.obj.π)} {q : N.Y ⟶ I.obj.X}
    (hq : N.Resolves U.ι I.obj.π q) (hd : DenseRange U.ι) :
    let obs := (period ∘ f.pt) ∘ q.an hq.over
    let S := q.an hq.over ⁻¹' locus U.ι I.obj.π s₀
    Pure.AfterResolution D b Γ hΓ obs ∧ IsOpen S ∧ Dense S ∧
      (∀ d, (S ∩ obs ⁻¹' {d}).Finite ∧ _root_.IsDiscrete (S ∩ obs ⁻¹' {d})) ∧
      Dense (interior {y ∈ S | FullAt D b Γ hΓ obs y}) := by
  intro obs S
  have : IsSFT I.obj.π := I.objFT
  have := IsQuasiProjective.isSeparated N.π
  have := IsQuasiProjective.locallyOfFiniteType N.π
  have pure := pure_on_node_test dim hr hi hl f q hq.over
  obtain ⟨ho,_,_,_,inj,dense⟩ := analytic_resolution hq s₀ hd
  have op : IsOpen S := ho.preimage (q.continuous_an hq.over)
  have fin (d) : (S ∩ obs ⁻¹' {d}).Finite := by
    apply Set.Finite.of_finite_image (f := q.an hq.over) _ (inj.mono inter_subset_left)
    apply ((hf d).preimage' (f := f.pt) (fun y _ ↦ Set.finite_coe_iff.mp (f.finite_pointsFiber y))).subset
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2
  refine ⟨pure,op,dense,fun d ↦ ⟨fin d,(fin d).isDiscrete⟩,?_⟩
  have wi := Category.id_comp N.π
  have h := rank_on_test (o := obs) wi wi (pull_pure (𝟙 _) wi pure) op dense
    (by simpa only [Scheme.Hom.an_id,Function.comp_id] using fun d ↦ (fin d).isDiscrete)
  simpa only [Scheme.Hom.an_id,Function.comp_id] using h
end Transfer

section Intrinsic
variable {B : Atlas (Sp ℂ)} (I : ComplexAtlas B)

private theorem node_smooth : Smooth (I.obj.π.smoothLocus.ι ≫ I.obj.π) := by
  have : IsSFT I.obj.π := I.objFT
  have : LocallyOfFinitePresentation I.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique fun x _ ↦ x.property

private theorem node_dense [AlgebraicGeometry.IsReduced I.obj.X] :
    DenseRange I.obj.π.smoothLocus.ι := by
  have : IsSFT I.obj.π := I.objFT
  rw [DenseRange,I.obj.π.smoothLocus.range_ι]
  exact I.obj.π.dense_smoothLocus_of_perfectField

/-- The intrinsic isomorphism locus is saturated. This construction includes
zero-dimensional components and does not look at an ambient period map. -/
theorem intrinsic_resolution [IsAffine B.U] [AlgebraicGeometry.IsReduced I.obj.X] :
    let U := I.obj.π.smoothLocus
    B.s ⁻¹ᵁ U = B.t ⁻¹ᵁ U ∧ DenseRange U.ι ∧
      ∃ (N : Resolution.Model (U.ι ≫ I.obj.π)) (q : N.Y ⟶ I.obj.X),
        N.Resolves U.ι I.obj.π q ∧ Surjective q := by
  have : IsSFT I.obj.π := I.objFT
  have : IsQuasiProjective I.obj.π := IsQuasiProjective.of_affine _
  refine ⟨?_,node_dense I,resolve_open _ _ (node_smooth I) (node_dense I)⟩
  ext z
  exact smooth_invariant I z
end Intrinsic

section Arrows
open Q478.Res.LiftGerm
variable [Countable Γ]

/-- An equality of the observed orbits determines a single group transition
on every connected overlap, without any condition on the endpoint ranks. -/
private theorem transition_of_orbits {X Y : Scheme.{0}} {π : X ⟶ Sp ℂ} {ρ : Y ⟶ Sp ℂ}
    [Smooth ρ] {obs : π.An s₀ → Set (D.Domain b)}
    (H : ∀ x, Representative D b Γ hΓ obs x) {u v : Y ⟶ X}
    (wu : u ≫ π = ρ) (wv : v ≫ π = ρ)
    (ha : ∀ z, obs (u.an wu z) = obs (v.an wv z))
    (a c : π.An s₀) (O : Set (ρ.An s₀)) (ho : IsOpen O) (hc : _root_.IsConnected O)
    (hu : MapsTo (u.an wu) O (H a).U) (hv : MapsTo (v.an wv) O (H c).U) :
    letI := D.domainAction b Γ hΓ
    ∃ g : Γ, ∀ z ∈ O, (H a).F (u.an wu z) = g • (H c).F (v.an wv z) := by
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  have eq : ∀ z ∈ O, MulAction.orbit Γ ((H a).F (u.an wu z)).val =
      MulAction.orbit Γ ((H c).F (v.an wv z)).val := by
    intro z hz
    rw [← Pure.forget_orbit D b Γ hΓ,← Pure.forget_orbit D b Γ hΓ,
      (H a).proj _ (hu hz),(H c).proj _ (hv hz),ha z]
  obtain ⟨g,eg⟩ := Prescribed.overlap hm ho hc (horizontal_along u wu (H a).hor hu)
    (horizontal_along v wv (H c).hor hv) eq
  exact ⟨g,fun z hz ↦ Subtype.ext (eg hz)⟩

/-- Resolve the two endpoint pullbacks of the chosen node modification.
The same representatives give a covering of the *entire* modification,
connected-open transitions, and a unique identification of pulled-back
sheets over the resolved arrows. This is an analytic germ covering, not
an assertion of finiteness or of algebraic descent. -/
theorem arrows_on_node_resolution [IsAffine R.U]
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (ha : ∀ w, period (J.source w) = period (J.target w))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    {B : Atlas (Sp ℂ)} {I : ComplexAtlas B} [IsAffine B.U]
    (f : I.obj ⟶ J.obj) (l : B.R ⟶ R.R)
    (ls : l ≫ R.s = B.s ≫ f.hom) (lt : l ≫ R.t = B.t ≫ f.hom)
    {U : I.obj.X.Opens} {N : Resolution.Model (U.ι ≫ I.obj.π)} {q : N.Y ⟶ I.obj.X}
    (hq : N.Resolves U.ι I.obj.π q) (hd : DenseRange U.ι) :
    let obs := (period ∘ f.pt) ∘ q.an hq.over
    let A := (B.s ⁻¹ᵁ U) ⊓ (B.t ⁻¹ᵁ U)
    ∃ H : ∀ x, Representative D b Γ hΓ obs x,
      let base := (Point.base : Point (NodeCharts.patch H) (NodeCharts.branch H) → N.π.An s₀)
      IsCoveringMap base ∧ Function.Surjective base ∧ DenseRange A.ι ∧
      ∃ (T : Resolution.Model (A.ι ≫ B.s ≫ I.obj.π)) (d : T.Y ⟶ B.R) (u v : T.Y ⟶ N.Y),
        T.Resolves A.ι (B.s ≫ I.obj.π) d ∧ Surjective d ∧ u ≫ q = d ≫ B.s ∧ v ≫ q = d ≫ B.t ∧
        ∃ (wu : u ≫ N.π = T.π) (wv : v ≫ N.π = T.π),
          (∀ z, obs (u.an wu z) = obs (v.an wv z)) ∧
          (letI := D.domainAction b Γ hΓ
           ∀ a c (O : Set (T.π.An s₀)), IsOpen O → _root_.IsConnected O →
             MapsTo (u.an wu) O (H a).U → MapsTo (v.an wv) O (H c).U →
             ∃ g : Γ, ∀ z ∈ O, (H a).F (u.an wu z) = g • (H c).F (v.an wv z)) ∧
          ∃! e : NodeCharts.Along H (u.an wu) ≃ₜ NodeCharts.Along H (v.an wv),
            ∀ p, NodeCharts.Related H p (e p) := by
  intro obs A
  let := D.flagAction b Γ hΓ
  have up := pure_on_node_test dim hr hi hl f q hq.over
  let H := fun x ↦ Classical.choice (NodeCharts.representative (obs := obs) (hΓ := hΓ) up.flags x)
  have : IsAffineHom B.p := inferInstance
  have := isAffine_of_isAffineHom (pullback.fst B.p B.p)
  have : IsAffine B.R := isAffine_of_isAffineHom (pullback.lift B.s B.t B.over)
  have : IsSFT I.obj.π := I.objFT
  have : IsSFT (B.s ≫ I.obj.π) := I.arrFT
  have : IsQuasiProjective (B.s ≫ I.obj.π) := IsQuasiProjective.of_affine _
  obtain ⟨da,T,d,u,v,ht,sur,left,right⟩ := resolved_endpoints hq hq hd hd B.s B.t
  have wu : u ≫ N.π = T.π := by
    rw [← hq.over,← Category.assoc u q,left,Category.assoc d B.s,ht.over]
  have wv : v ≫ N.π = T.π := by
    rw [← hq.over,← Category.assoc v q,right,Category.assoc d B.t]
    change d ≫ B.t ≫ I.base = _
    rw [← I.compat]
    exact ht.over
  have su (z : T.π.An s₀) : q.an hq.over (u.an wu z) = I.source (d.an ht.over z) := by
    apply Subtype.ext
    change q.pt (u.pt z.val) = B.s.pt (d.pt z.val)
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,left]
  have tv (z : T.π.An s₀) : q.an hq.over (v.an wv z) = I.target (d.an ht.over z) := by
    apply Subtype.ext
    change q.pt (v.pt z.val) = B.t.pt (d.pt z.val)
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,right]
  have eq (z : T.π.An s₀) : obs (u.an wu z) = obs (v.an wv z) := by
    obtain ⟨w,es,et⟩ := arrows_of_squares I J f l ls lt (d.an ht.over z)
    simp only [obs,Function.comp_apply,su,tv,← es,← et,ha]
  refine ⟨H,NodeCharts.covering H,NodeCharts.onto H,da,T,d,u,v,ht,sur,left,right,wu,wv,eq,
    transition_of_orbits H wu wv eq,?_⟩
  obtain ⟨ov,dv,cq,sq,iq,_⟩ := analytic_resolution hq s₀ hd
  obtain ⟨ou,_,cd,sd,inj,du⟩ := analytic_resolution ht s₀ da
  have os : IsLocalHomeomorph I.source := HolIsoAt.isLocalHomeomorph I.src.holIsoAt_pt
  have ot : IsLocalHomeomorph I.target := HolIsoAt.isLocalHomeomorph I.tgt.holIsoAt_pt
  exact NodeCharts.pullback_iso H wu wv
    (NodeCharts.image_part_of_square cd sd ou inj du cq.continuous sq ov dv iq os.isOpenMap su)
    (NodeCharts.image_part_of_square cd sd ou inj du cq.continuous sq ov dv iq ot.isOpenMap tv) eq
end Arrows

section Descent
open Filter Q478.Res.LiftGerm
variable {B : Atlas (Sp ℂ)} {I : ComplexAtlas B} {U : I.obj.X.Opens}
    {N : Resolution.Model (U.ι ≫ I.obj.π)} {q : N.Y ⟶ I.obj.X}

/-- On a normal affine node, continuation around one *whole* fibre is
independent of the resolution and its isomorphism open. In particular the
forward implication works for the intrinsic resolution as well as for a
model constructed using an ambient comparison. -/
theorem atFlag_iff_continues_on_resolution [IsAffine B.U] (hn : nnNormal B.U)
    (hq : N.Resolves U.ι I.obj.π q) (hd : DenseRange U.ι)
    {M : Model V} {G : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    {obs : I.obj.ratPt → Set (Flag M)} (x : I.obj.ratPt) :
    AtFlag (I := I) G obs x ↔
      Prescribed.ContinuesOn G (obs ∘ q.an hq.over) (q.an hq.over ⁻¹' {x}) := by
  have : IsSFT I.obj.π := I.objFT
  constructor
  · rintro ⟨O,F,ho,hx,proj,hor⟩
    refine ⟨q.an hq.over ⁻¹' O,ho.preimage (q.continuous_an hq.over),
      preimage_mono (singleton_subset_iff.mpr hx), F ∘ q.an hq.over,?_,fun y hy ↦ (proj _ hy).2⟩
    intro y hy
    obtain ⟨c,hc⟩ := (N.π.smoothAt y.val.support).hasDim_an (x := y)
    refine ⟨_,c,hc,hor (q.an hq.over ∘ c.symm) (c y)
      ((q.regAt_an hq.over _).comp (c.symm_regAt (c.map_source hc))) ?_⟩
    rw [Function.comp_apply,c.left_inv hc]
    exact hy
  · intro hl
    have := hq.projective
    have := IsProjective.isProper q
    have := surjective_of_resolves hq hd
    have := IsQuasiProjective.isSeparated N.π
    obtain ⟨_,_,he,hrm⟩ := SliceEvaluation.removal I (by rw [← N.over]; infer_instance) hd hn
    obtain ⟨O,ho,hu,F,cont,proj,hor⟩ := Prescribed.ContinuesOn.descend_plots hq.over
      (obs := obs) (S := {x}) (resolution_connected hq hd he.embed.continuous hrm) hl
    refine ⟨O,F,ho,hu (mem_singleton x),fun z hz ↦ ⟨?_,proj z hz⟩,hor⟩
    refine flag_hol_of_removable he (analytic_resolution hq s₀ hd).2.1 hrm ho cont ?_ hz
    intro n φ a hφ ha _
    apply flag_horizontal_hol (F := F ∘ φ)
    filter_upwards [hφ.eventually,hφ.continuousAt.eventually (ho.eventually_mem ha)] with w hw hw'
    exact hor φ w hw hw'

namespace NodeCharts
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} [Smooth π] [Countable Γ]
    {obs : π.An s₀ → Set (D.Domain b)} (H : ∀ x, Representative D b Γ hΓ obs x)
    {S : Set (π.An s₀)}

/-- A loop condition for the actual covering of germs of translates, not
for the universal cover. A single sheet over a single basepoint suffices. -/
def LiftsLoops (S : Set (π.An s₀)) : Prop :=
  ∃ (a : S) (d : Point (patch H) (branch H)) (hd : d.base = a.val),
    (FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ : C(S, π.An s₀)) a).range ≤
      (FundamentalGroup.mapOfEq ⟨Point.base,(covering H).continuous⟩ hd).range

/-- The older vanishing hypothesis implies the sheet condition. -/
theorem liftsLoops_of_vanishing (h : VanishingLoops S) : LiftsLoops H S := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨d,hd⟩ := onto H a.val
  refine ⟨a,d,hd,?_⟩
  rintro _ ⟨γ,rfl⟩
  rw [show FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ : C(S, π.An s₀)) a γ = 1 from ha γ]
  exact Subgroup.one_mem _

private theorem range_of_section {A E Y : Type} [TopologicalSpace A] [TopologicalSpace E]
    [TopologicalSpace Y] {p : E → Y} (hp : IsCoveringMap p) (f : C(A,Y)) (t : C(A,E))
    (e : ∀ a, p (t a) = f a) (a : A) :
    (FundamentalGroup.map f a).range ≤ (FundamentalGroup.mapOfEq ⟨p,hp.continuous⟩ (e a)).range := by
  have eq : f = (⟨p,hp.continuous⟩ : C(E,Y)).comp t := ContinuousMap.ext fun z ↦ (e z).symm
  subst f
  rintro _ ⟨γ,rfl⟩
  refine ⟨FundamentalGroup.map t a γ,?_⟩
  rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.map_apply,FundamentalGroup.map_apply]
  rw [Path.Homotopic.Quotient.map_comp]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

/-- Detect continuation by looking only at loops of the compact set. In
particular no uniformity away from this set and no triviality of the image
of its fundamental group in the ambient space is required. -/
theorem continues_iff_liftsLoops [T2Space (π.An s₀)] [LocallyPathConnectedSpace S]
    (hk : IsCompact S) (hc : _root_.IsConnected S) :
    letI := D.flagAction b Γ hΓ
    Prescribed.ContinuesOn Γ (fun y ↦ Subtype.val '' obs y) S ↔ LiftsLoops H S := by
  let := D.flagAction b Γ hΓ
  let := smooth_lpc π s₀
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  let R := patch H
  let B := branch H
  constructor
  · rintro ⟨O,ho,hs,F,hor,proj⟩
    have loc (y : S) : ∃ g : Γ, F =ᶠ[𝓝 y.val] B y.val g := by
      obtain ⟨T,⟨ht,hy,ct⟩,sub⟩ := (LocallyConnectedSpace.open_connected_basis y.val).mem_iff.mp
        ((ho.inter (op H y.val)).mem_nhds ⟨hs y.property,mem H y.val⟩)
      obtain ⟨g,eg⟩ := Prescribed.overlap (F := F) (G := fun z ↦ ((H y.val).F z).val)
        hm ht ct (fun z hz ↦ hor z (sub hz).1)
        (fun z hz ↦ (H y.val).hor z (NodeCharts.sub H _ (sub hz).2)) (by
          intro z hz
          rw [proj z (sub hz).1,← Pure.forget_orbit D b Γ hΓ,
            (H y.val).proj z (NodeCharts.sub H _ (sub hz).2)])
      exact ⟨g,(ht.eventually_mem hy).mono fun _ hw ↦ eg hw⟩
    choose g hg using loc
    let t (y : S) := sectionAt R B y.val (g y) ⟨y.val,mem H y.val⟩
    have cont : Continuous t := by
      refine continuous_def.mpr fun O hO ↦ isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
      have openSheet := Q478.Res.LiftGerm.open_iff.mp hO y.val (g y)
      have atY : y.val ∈ Subtype.val '' (sectionAt R B y.val (g y) ⁻¹' O) :=
        ⟨⟨_,mem H y.val⟩,hy,rfl⟩
      filter_upwards [continuous_subtype_val.continuousAt.eventually
          (((op H y.val).isOpenMap_subtype_val _ openSheet).eventually_mem atY),
        continuous_subtype_val.continuousAt.eventually (eventually_eventually_nhds.mpr (hg y))]
        with z hz he
      obtain ⟨⟨w,hw⟩,hwO,ez⟩ := hz
      change w = z.val at ez
      subst w
      have eq : B z.val (g z) =ᶠ[𝓝 z.val] B y.val (g y) := (hg z).symm.trans he
      have same : t z = sectionAt R B y.val (g y) ⟨z.val,hw⟩ :=
        sheet_inj y.val (g y) ⟨hw,Germ.coe_eq.mpr eq⟩ ⟨hw,rfl⟩ rfl
      exact show t z ∈ O from same.symm ▸ (show sectionAt R B y.val (g y) ⟨z.val,hw⟩ ∈ O from hwO)
    obtain ⟨a,ha⟩ := hc.nonempty
    exact ⟨⟨a,ha⟩,t ⟨a,ha⟩,rfl,range_of_section (covering H) ⟨Subtype.val,continuous_subtype_val⟩
      ⟨t,cont⟩ (fun _ ↦ rfl) ⟨a,ha⟩⟩
  · rintro ⟨a,d,hd,loops⟩
    let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hc
    let : PathConnectedSpace S := PathConnectedSpace.of_locallyPathConnectedSpace
    let j : C(S, π.An s₀) := ⟨Subtype.val,continuous_subtype_val⟩
    obtain ⟨A,⟨_,hA⟩,_⟩ := (covering H).existsUnique_continuousMap_lifts_of_range_le
      (f := j) (a₀ := a) (e₀ := d) hd loops
    obtain ⟨O,ho,hs,t,ht,he,_⟩ := extend_section (covering H).isLocalHomeomorph hk hc.nonempty A
      (fun w ↦ congrFun hA w)
    let L (y : π.An s₀) := (t y).germ.value
    have rep (y) (hy : y ∈ O) : ∃ i g, y ∈ R i ∧ L =ᶠ[𝓝 y] B i g := by
      obtain ⟨i,g,hyi,hg⟩ := (t y).represented
      refine ⟨i,g,he y hy ▸ hyi,?_⟩
      have ht' := ht.continuousAt (ho.mem_nhds hy)
      have hy' : t y ∈ sheet R B i g := ⟨hyi,hg⟩
      filter_upwards [ho.eventually_mem hy,ht'.eventually ((sheet_open i g (op H i)).eventually_mem hy')]
        with z hz hzg
      exact (congrArg Germ.value hzg.2).trans (congrArg (B i g) (he z hz))
    refine ⟨O,ho,hs,L,?_,?_⟩
    · intro y hy
      obtain ⟨i,g,hyi,hg⟩ := rep y hy
      obtain ⟨m,c,hc',hhor⟩ := horizontal H i g y hyi
      have ht' : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
        simpa only [c.left_inv hc'] using (c.symm_regAt (c.map_source hc')).continuousAt.tendsto
      exact ⟨m,c,hc',hhor.congr ((hg.symm.comp_tendsto ht').fun_comp Flag.fil)⟩
    · intro y hy
      obtain ⟨i,g,hyi,hg⟩ := rep y hy
      rw [hg.self_of_nhds]
      exact orbit H i g y hyi
end NodeCharts

/-- An exact descent criterion. Changing the modification or the system of
local representatives does not change this condition: both sides compare
to the same germ downstairs. -/
theorem atFlag_iff_liftsLoops [IsAffine B.U] [Countable Γ] (hn : nnNormal B.U)
    (hq : N.Resolves U.ι I.obj.π q) (hd : DenseRange U.ι)
    {obs : I.obj.ratPt → Set (D.Domain b)}
    (H : ∀ z, Representative D b Γ hΓ (obs ∘ q.an hq.over) z) (x : I.obj.ratPt) :
    letI := D.flagAction b Γ hΓ
    AtFlag (I := I) Γ (fun y ↦ Subtype.val '' obs y) x ↔
      NodeCharts.LiftsLoops H (q.an hq.over ⁻¹' {x}) := by
  let := D.flagAction b Γ hΓ
  have : IsSFT I.obj.π := I.objFT
  have := hq.projective
  have := IsProjective.isProper q
  have := IsQuasiProjective.isSeparated N.π
  have := resolution_fibre_lpc q hq.over x
  obtain ⟨_,_,he,hrm⟩ := SliceEvaluation.removal I (by rw [← N.over]; infer_instance) hd hn
  have hk : IsCompact (q.an hq.over ⁻¹' {x}) :=
    (q.isProperMap_an hq.over).isCompact_preimage isCompact_singleton
  exact (atFlag_iff_continues_on_resolution (I := I) (G := Γ)
    (obs := fun y ↦ Subtype.val '' obs y) hn hq hd x).trans
    (NodeCharts.continues_iff_liftsLoops H hk (resolution_connected hq hd he.embed.continuous hrm x))
end Descent

section Nodes
open private atFlag_of_open from SixModifiedGeometry
variable [IsAffine R.U] [Countable Γ]
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {B : Atlas (Sp ℂ)} {I : ComplexAtlas B}
    {U : I.obj.X.Opens} {N : Resolution.Model (U.ι ≫ I.obj.π)} {q : N.Y ⟶ I.obj.X}

/-- Representatives on an independent modification, chosen from the original
isolated-singularity input alone, before any monodromy test. -/
def nodeRepresentatives
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (f : I.obj ⟶ J.obj) (hq : N.Resolves U.ι I.obj.π q) :
    ∀ z, Representative D b Γ hΓ ((period ∘ f.pt) ∘ q.an hq.over) z := by
  let := D.flagAction b Γ hΓ
  have up := pure_on_node_test dim hr hi hl f q hq.over
  exact fun z ↦ Classical.choice (NodeCharts.representative
    (obs := (period ∘ f.pt) ∘ q.an hq.over) (hΓ := hΓ) up.flags z)

/-- Only simultaneous singularities with infinite fibre have to be checked.
For finite comparisons these centres form a finite set by `bad_finite`.
The equivalence holds for *any* system of representatives on this model. -/
theorem atFlags_iff_exceptional_loops [IsAffine B.U] (hn : nnNormal B.U)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (f : I.obj ⟶ J.obj) (hq : N.Resolves U.ι I.obj.π q) (hd : DenseRange U.ι)
    (H : ∀ z, Representative D b Γ hΓ ((period ∘ f.pt) ∘ q.an hq.over) z) :
    letI := D.flagAction b Γ hΓ
    (∀ x, AtFlag (I := I) Γ (fun y ↦ Subtype.val '' period (f.pt y)) x) ↔
    ∀ x ∈ bad (I := I) J f, x.val.support ∉ I.obj.π.smoothLocus →
      (q.an hq.over ⁻¹' {x}).Infinite → NodeCharts.LiftsLoops H (q.an hq.over ⁻¹' {x}) := by
  let := D.flagAction b Γ hΓ
  have equiv := atFlag_iff_liftsLoops (I := I) (obs := period ∘ f.pt) hn hq hd H
  constructor
  · exact fun h x _ _ _ ↦ (equiv x).mp (h x)
  intro test x
  by_cases hx : x ∈ bad (I := I) J f
  · by_cases sm : x.val.support ∈ I.obj.π.smoothLocus
    · have := node_smooth I
      exact atFlag_of_open (I := I) I.obj.π.smoothLocus
        (pure_on_node_test dim hr hi hl f I.obj.π.smoothLocus.ι rfl).flags x sm
    by_cases fin : (q.an hq.over ⁻¹' {x}).Finite
    · have : IsSFT I.obj.π := I.objFT
      have := IsQuasiProjective.isSeparated N.π
      obtain ⟨_,_,he,hrm⟩ := SliceEvaluation.removal I (by rw [← N.over]; infer_instance) hd hn
      have hc := resolution_connected hq hd he.embed.continuous hrm x
      obtain ⟨y,hy⟩ := hc.nonempty
      obtain ⟨O,ho,hyo,F,hor,proj⟩ := (pure_on_node_test dim hr hi hl f q hq.over).flags y
      apply (atFlag_iff_continues_on_resolution (I := I) (G := Γ)
        (obs := fun y ↦ Subtype.val '' period (f.pt y)) hn hq hd x).mpr
      refine ⟨O,ho,?_,F,hor,proj⟩
      have := isDiscrete_iff_discreteTopology.mp fin.isDiscrete
      have sub := hc.isPreconnected.subset_connectedComponentIn hy (Subset.refl (q.an hq.over ⁻¹' {x}))
      rw [connectedComponentIn_eq_image hy,connectedComponent_eq_singleton,image_singleton] at sub
      exact sub.trans (singleton_subset_iff.mpr hyo)
    exact (equiv x).mpr (test x hx sm fin)
  · obtain ⟨C⟩ := compare_exists hr hi
    have hx' : J.objPoints.symm (f.pt x) ∈ locus J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π s₀ :=
      not_not.mp hx
    obtain ⟨d,hd',he⟩ := inverse_on_open C.hp s₀ _ hx'
    have hφ := (J.hol_objPoints_symm (f.pt x)).comp (f.regAt_pt x)
    apply AtFlag.of_factor (C.transfer_pure hl).flags x _
      (hd'.comp (f := J.objPoints.symm ∘ f.pt) hφ)
    filter_upwards [hφ.continuousAt.eventually he] with y hy
    change C.p.an C.hp.over (d (J.objPoints.symm (f.pt y))) = J.objPoints.symm (f.pt y) at hy
    simp only [Function.comp_apply,hy,Homeomorph.apply_symm_apply]

/-- Same downstairs conclusion as `Comparison.germs_on_node`, with neither
`Part` nor a vanishing-loops assumption. The test uses the original group
and the actual germs on the chosen modification, even on contracted fibres. -/
theorem germs_of_exceptional_loops [IsAffine B.U] (hn : nnNormal B.U)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (f : I.obj ⟶ J.obj) [IsFinite f.hom] (l : B.R ⟶ R.R)
    (ls : l ≫ R.s = B.s ≫ f.hom) (lt : l ≫ R.t = B.t ≫ f.hom)
    (hq : N.Resolves U.ι I.obj.π q) (hd : DenseRange U.ι)
    (test : ∀ x ∈ bad (I := I) J f, x.val.support ∉ I.obj.π.smoothLocus →
      (q.an hq.over ⁻¹' {x}).Infinite → NodeCharts.LiftsLoops
        (nodeRepresentatives dim hr hi hl f hq) (q.an hq.over ⁻¹' {x})) :
    letI := D.flagAction b Γ hΓ
    ∃ K : ∀ x : I.obj.ratPt, PathGeneration.LiftGerm (Flag (D.model b)) x,
      (∀ i z, MulAction.orbit Γ ((K i).val z) = Subtype.val '' period (f.pt z.val)) ∧
      I.GermOrbits Γ K ∧ ∀ x, (K x).BranchHorizontal := by
  let := D.flagAction b Γ hΓ
  have hat := (atFlags_iff_exceptional_loops hn dim hr hi hl f hq hd
    (nodeRepresentatives dim hr hi hl f hq)).mpr test
  refine germs_of_flags (I := I) (G := Γ) ?_ ?_ hat
  · intro d
    refine ((hf (Subtype.val ⁻¹' d)).preimage' (f := f.pt)
      (fun y _ ↦ Set.finite_coe_iff.mp (f.finite_pointsFiber y))).subset ?_
    intro x hx
    change period (f.pt x) = Subtype.val ⁻¹' d
    change Subtype.val '' period (f.pt x) = d at hx
    rw [← hx,Set.preimage_image_eq _ Subtype.val_injective]
  · intro z
    obtain ⟨u,hu,hv⟩ := arrows_of_squares I J f l ls lt z
    rw [← hu,← hv,ha u]
open Positive.TransportAdapter PathGeneration.LocalSystem Q478.Twelve.PeriodFrames
attribute [local instance] discreteGL discreteGL_spec ImmersedPatch.laws ImmersedPatch.affine
  ImmersedPatch.finite ImmersedPatch.arr ImmersedPatch.immersed

/-- A full selected frame on the normalized patch, not just on the rank open
of a resolution. The modification can be chosen independently in any dimension.
No positivity estimate is asserted here. -/
theorem frame_of_exceptional_loops
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (P : ImmersedPatch J) {O : P.J.obj.X.Opens}
    {T : Resolution.Model (O.ι ≫ P.J.obj.π)} {t : T.Y ⟶ P.J.obj.X}
    (ht : T.Resolves O.ι P.J.obj.π t) (hd : DenseRange O.ι)
    (test : ∀ x ∈ bad (I := P.J) J P.f, x.val.support ∉ P.J.obj.π.smoothLocus →
      (t.an ht.over ⁻¹' {x}).Infinite → NodeCharts.LiftsLoops
        (nodeRepresentatives dim hr hi hl P.f ht) (t.an ht.over ⁻¹' {x})) :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    ∃ (K : ∀ x : P.J.obj.ratPt, PathGeneration.LiftGerm (Flag (D.model b)) x)
      (F : SelectedFrame Γ W K (𝟙 P.J.obj) P.patch),
      ∀ x y, y ∈ F.A x → MulAction.orbit Γ (F.q x y) = Subtype.val '' period (P.f.pt y) := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  obtain ⟨K,eq,orb,hor⟩ := germs_of_exceptional_loops P.normal dim hr hi hf ha hl
    P.f P.b P.source P.target.w ht hd test
  have : IsFinite (𝟙 P.J.obj : P.J.obj ⟶ P.J.obj).hom :=
    inferInstanceAs (IsFinite (𝟙 P.J.obj.X))
  obtain ⟨F⟩ := SelectedFrame.exists_of_comparison (G := Γ) (H := W)
    P.normal P.pos P.patch (𝟙 P.J.obj) (𝟙 P.R.R)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) orb
    (holAt_subgroupAction b D.Q (Complex.I ^ D.weight) (D.form b) Γ hΓ) hor
  refine ⟨K,F,fun x y hy ↦ ?_⟩
  rw [F.eq,Function.comp_apply,PathGeneration.LiftGerm.extend_eq _
    (y := (𝟙 P.J.obj : P.J.obj ⟶ P.J.obj).pt y) (F.sub x hy),eq]
  simp only [SFT.pt_id]
end Nodes
end Positive.TheoremSix.Isolated

namespace Positive.TheoremSix
open Isolated
variable {R B : Atlas (Sp ℂ)} {J : ComplexAtlas R} {I : ComplexAtlas B}

/-- The original isolated-period hypothesis itself is inherited by a finite
comparison respecting arrows, provided the new reduced atlas also has isolated
singularities. This last condition is a field of the conclusion: it is *not*
used to transfer the period. No resolution or lifting data on I are inputs. -/
theorem IsolatedAfterResolution.of_finite_comparison [IsAffine R.U]
    (h : IsolatedAfterResolution J) (f : I.obj ⟶ J.obj) [IsFinite f.hom]
    (l : B.R ⟶ R.R) (ls : l ≫ R.s = B.s ≫ f.hom) (lt : l ≫ R.t = B.t ≫ f.hom)
    (di : topologicalKrullDim ↥((I.reduced.obj.π.smoothLocus : Set I.reduced.obj.X)ᶜ) ≤ 0) :
    IsolatedAfterResolution I := by
  cases h with
  | @resolved Z i _ L r V _ _ _ W _ _ D b Γ _ hΓ period dim hr hi hf ha hl =>
    have : IsAffine B.U := isAffine_of_isAffineHom f.hom
    have : IsAffine (AtlasReduction.atlas B).U := isAffine_of_isAffineHom (AtlasReduction.ι B.U)
    have := I.reduced_obj_isReduced
    obtain ⟨_,hd,N,q,hq,_⟩ := intrinsic_resolution I.reduced
    refine .resolved (H := D) (β := b) (hΓ := hΓ) (period := period ∘ f.pt) di hq hd ?_ ?_ ?_
    · exact fun d ↦ (hf d).preimage' (f := f.pt) (fun y _ ↦ Set.finite_coe_iff.mp (f.finite_pointsFiber y))
    · intro z
      obtain ⟨w,es,et⟩ := arrows_of_squares I J f l ls lt z
      simp only [Function.comp_apply,← es,← et,ha]
    · have up := pure_on_node_test (I := I.reduced) dim hr hi hl (I.reductionObj ≫ f) q hq.over
      have eq : (I.reductionObj ≫ f).pt (s := Sp.pt (RingHom.id ℂ)) = f.pt ∘ I.objPoints := by
        funext z
        exact SFT.pt_comp I.reductionObj f z
      rw [eq,← Function.comp_assoc] at up
      exact up
end Positive.TheoremSix
end
