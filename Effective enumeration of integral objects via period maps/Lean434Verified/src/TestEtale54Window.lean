import TestEtale54Action

/-! # Complex windows on the given normal equivariant modification
A target sheet need not lie over the chosen saturated isomorphism locus.
Restrict by its inverse image and keep dominance. For the actual return cover, the chart already
lands in the isomorphism locus, and no global density assumption is needed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated HypothesisCut AtlasAction AtlasAction.ArithmeticStage
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Isolated.Etale54
open Strict46 Strict49
variable {S X M W V : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}
  {C : AtlasAction D a π} {p : M ⟶ X} {b : M ⟶ D.U} {B : AtlasAction D b (p ≫ π)}
  {c : W ⟶ D.U} {ρ : W ⟶ Sp ℂ} {E : AtlasAction D c ρ}

private theorem on_iso {R : X.Opens} [IsIso (p ∣_ R)] (hb : B.Equivariant C p)
    {i : W ⟶ X} (he : E.Equivariant C i) (hr : range i ⊆ (R : Set X))
    {k : W ⟶ M} (hk : k ≫ p = i) : E.Equivariant B k := by
  let w := IsOpenImmersion.lift R.ι i (by rw [R.range_ι]; exact hr)
  have t : w ≫ R.ι = i := IsOpenImmersion.lift_fac ..
  have eq : k = w ≫ sectionOver p R := by
    apply unique_over_open (sectionOver_cartesian p R) (i := w)
    · rw [t,hk]
    · rw [Category.assoc,(sectionOver_cartesian p R).w,Category.id_comp]
  rw [eq]
  have hh : E.Equivariant C (w ≫ R.ι) := by rw [t]; exact he
  intro P r x y z
  exact Normal52.lift_equivariant hb hh z

variable [GroupoidLaws D]

private theorem window_of_image {σ : M ⟶ Sp ℂ} {B₀ : AtlasAction D b σ}
    {q : V ⟶ M} [IsFinite q] [Etale q] [Surjective q]
    {L : AtlasAction D (q ≫ b) (q ≫ σ)} (hq : L.Equivariant B₀ q)
    {l : W ⟶ V} [IsOpenImmersion l] (cl : E.Equivariant L l) (hπ : l ≫ q ≫ σ = ρ)
    {R : M.Opens} (hr : range (l ≫ q) ⊆ (R : Set M))
    {H : W.Opens} (hH : E.Saturated H) {Z : SchFT ℂ} (g : H.toScheme ⟶ Z.X) [IsDominant g]
    (hi : E.Invariant H g) (eg : g ≫ Z.π = H.ι ≫ ρ) (target : OpenTarget Z) :
    ComplexWindow B₀ R := by
  obtain ⟨hl',hd',hi',eg'⟩ := cl.open_image hπ hH hi eg
  let U := l ''ᵁ H
  have hle : U ≤ q ⁻¹ᵁ R := by
    rintro _ ⟨x,_,rfl⟩
    exact hr ⟨x,rfl⟩
  let f := openImageMap l H g
  obtain ⟨T,sm,hT,pr,hdim,hbig,K,j,hj,ej⟩ := target
  have := isDominant_restrictTarget U f K
  let k := restrictTarget U f K
  have hdom : IsDominant (k ≫ j) := by unfold k; infer_instance
  obtain ⟨u⟩ := (k ≫ j).denseRange.nonempty
  refine ⟨V,q,inferInstance,inferInstance,inferInstance,L,hq,targetOpen U f K,⟨u.val,u.property⟩,
    L.saturated_targetOpen U hl' f hi' K,(targetOpen_le U f K).trans hle,
    T,sm,pr,hT,hdim,hbig,k ≫ j,hdom,?_,?_⟩
  · intro T' t x y z
    have eq := L.invariant_restrictTarget U f hi' K z
    simpa only [k,Category.assoc] using congrArg (· ≫ j) eq
  · simp only [k,Category.assoc,ej,restrictTarget_ι_assoc,f,U,eg',Scheme.homOfLE_ι_assoc]

/-- Restrict the given target sheet over the saturated isomorphism locus `O`.
Density upstairs makes this restriction dominant, even on the invariant open `H`.
No smoothness or density condition on `O` downstairs is used. -/
theorem window_on_of_target_sheet [IsSFT (p ≫ π)] {O : X.Opens} [IsIso (p ∣_ O)]
    (sat : C.Saturated O) (hn : nnNormal M) (hd : Dense ((p ⁻¹ᵁ O : M.Opens) : Set M))
    (hb : B.Equivariant C p) (h : HasTargetSheet C p) : ComplexWindow B (p ⁻¹ᵁ O) := by
  obtain ⟨V,W,f,hf,het,d,hdi,c,ρ,E,hc,ec,H,hH,Z,g,dom,hi,eg,target⟩ := h
  let R := (d ≫ f ≫ p) ⁻¹ᵁ O
  have dr : IsDominant R.ι := by
    constructor
    rw [DenseRange,R.range_ι]
    exact (hd.preimage f.isOpenMap).preimage d.isOpenMap
  have hr : E.Saturated R := hc.saturated_preimage sat
  have incl : (E.restrict hr).Equivariant E R.ι := E.restrict_equivariant hr
  have hw : (E.restrict hr).Equivariant C (R.ι ≫ d ≫ f ≫ p) := by
    intro T s x y z
    simpa only [Category.assoc] using hc (incl z)
  have he : (E.restrict hr).Equivariant B ((R.ι ≫ d) ≫ f) := by
    intro P r x y z
    refine on_iso (R := O) (k := (R.ι ≫ d) ≫ f) hb hw ?_ ?_ z
    · rintro _ ⟨x,rfl⟩; exact x.property
    · simp only [Category.assoc]
  obtain ⟨V',q,hf',he',hs,L,hq,l,hl,cl,el⟩ := complete_open hn B f (R.ι ≫ d) (E.restrict hr) he
  have hπ : l ≫ q ≫ p ≫ π = R.ι ≫ ρ := by
    rw [← Category.assoc,el]; simp only [Category.assoc,ec]
  let K := R.ι ⁻¹ᵁ H
  let u := R.ι ∣_ H
  have eu : u ≫ H.ι = K.ι ≫ R.ι := morphismRestrict_ι ..
  have : IsDominant u := isDominant_fst_of_isPullback_open
    (isPullback_morphismRestrict R.ι H) H.ι.isOpenMap
  refine window_of_image hq cl hπ ?_ (incl.saturated_preimage hH) (u ≫ g) ?_ ?_ target
  · rw [el]; rintro _ ⟨x,rfl⟩; exact x.property
  · intro T s x y z
    rw [← Category.assoc,← Category.assoc]
    apply hi
    simpa only [Category.assoc,eu] using incl z
  · rw [Category.assoc,eg,← Category.assoc,eu,Category.assoc]

/-- Consume the original existential target sheet without strengthening it.
The existing modification carries B; no map to a smooth model is required. -/
theorem window_of_target_sheet [IsSFT π] [IsSFT (p ≫ π)] [IsIso (p ∣_ π.smoothLocus)]
    (hn : nnNormal M) (hd : Dense ((p ⁻¹ᵁ π.smoothLocus : M.Opens) : Set M))
    (hb : B.Equivariant C p) (h : HasTargetSheet C p) : ComplexWindow B (p ⁻¹ᵁ π.smoothLocus) :=
  window_on_of_target_sheet (IsolatedCentre.smooth_open C) hn hd hb h

/-- Direct route for the selected return cover. Only the support must be
quasi-projective. The chart and its lift are related by `fac` on the nose.
The action on the modified model is the prescribed B. -/
theorem window_of_normal_returns [IsSFT (p ≫ π)]
    {R : X.Opens} [IsIso (p ∣_ R)] (hn : nnNormal M) (hb : B.Equivariant C p)
    {T O A : SchFT ℂ} [Smooth T.π] {i : T.X ⟶ X} {aT : T.X ⟶ D.U}
    (E : AtlasAction D aT T.π) (he : E.Equivariant C i) (hr : range i ⊆ (R : Set X))
    (g : T ⟶ O) [Surjective g.hom]
    (hg : ∀ {Y : Scheme.{0}} {r : Y ⟶ D.R} {x y : Y ⟶ T.X},
      Carries E.act r x y → y ≫ g.hom = x ≫ g.hom)
    (τ : A ⟶ O) [IsFinite τ.hom] [Etale τ.hom] (target : OpenTarget A)
    {U : M.Opens} [IsClosedImmersion U.ι] [IsQuasiProjective (U.ι ≫ p ≫ π)]
    (j : T.X ⟶ U.toScheme) [IsOpenImmersion j] [IsDominant j]
    (wj : j ≫ U.ι ≫ p ≫ π = T.π) (fac : j ≫ U.ι ≫ p = i)
    (ret : Component52.Returns g τ j wj) : ComplexWindow B (p ⁻¹ᵁ R) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (p ≫ π)
  have := QuasiCompact.compactSpace_of_compactSpace (p ≫ π)
  have : AlgebraicGeometry.IsNoetherian M := {}
  have : IsSFT (U.ι ≫ p ≫ π) := {}
  obtain ⟨V,f,hf,het,d,sd⟩ := cartesian_of_normal_returns (nnNormal_of_open U.ι hn) g τ j wj ret
  have eh : E.Equivariant B (j ≫ U.ι) := by
    intro P r x y z
    exact on_iso (k := j ≫ U.ι) hb he hr (by rw [Category.assoc,fac]) z
  let G : AtlasAction D aT g.hom :=
    { act := E.act, source := E.source, «over» := hg E.universal_carries,
      unit := E.unit, cocycle := E.cocycle }
  let u := pullback.fst g.hom τ.hom
  let v := pullback.snd g.hom τ.hom
  have sq : IsPullback u v g.hom τ.hom := IsPullback.of_hasPullback ..
  let F := (G.baseChange sq).compBase A.π
  have eqv : F.Equivariant B (u ≫ j ≫ U.ι) := by
    intro Y r x y hxy
    have k : Carries E.act r (x ≫ u) (y ≫ u) := ((G.carries_baseChange_iff sq).mp hxy).1
    simpa only [Category.assoc] using eh k
  obtain ⟨Z,q,hfin,heq,hs,L,hq,l,hl,cl,el⟩ := complete_cartesian hn B sd F eqv
  change l ≫ q = u ≫ j ≫ U.ι at el
  have hπ : l ≫ q ≫ p ≫ π = v ≫ A.π := by
    rw [← Category.assoc,el,Category.assoc,Category.assoc,wj,← g.over,← Category.assoc,sq.w,
      Category.assoc,τ.over]
  let H : (pullback g.hom τ.hom : Scheme.{0}).Opens := ⊤
  have : IsDominant H.ι := ⟨by rw [DenseRange,H.range_ι]; exact dense_univ⟩
  have : Surjective v := MorphismProperty.of_isPullback (P := @Surjective) sq inferInstance
  refine window_of_image hq cl hπ ?_ (H := H) ?_ (H.ι ≫ v) ?_ (Category.assoc ..) target
  · rintro _ ⟨x,rfl⟩
    change ((l ≫ q) ≫ p) x ∈ R
    rw [el,Category.assoc,Category.assoc,fac]
    exact hr ⟨u x,rfl⟩
  · simp [AtlasAction.Saturated,H]
  · intro Y r x y hxy
    simpa only [Category.assoc] using ((G.carries_baseChange_iff sq).mp hxy).2

#print axioms window_on_of_target_sheet
#print axioms window_of_target_sheet
#print axioms window_of_normal_returns
end Positive.TheoremSix.Isolated.Etale54
end
