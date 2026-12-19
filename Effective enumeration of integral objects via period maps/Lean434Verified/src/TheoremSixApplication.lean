import TheoremSix
import RelativeEnumeration

/-!
# Applying §6 on a single complex fibre of the integral presentation

The input period is on the original fibre. The finite-fibre and arrow
conditions are pulled back through the canonical homeomorphisms of the
reduction. All analytic choices occur in the correctness proof.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.Active Positive.PathGeneration
open Positive.ResolutionFinite Positive.ResolutionArrows
namespace Positive.TheoremSix
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}

/-- Conditions belong to the original period on the given arrows. -/
structure Original (J : ComplexAtlas R) (period : J.obj.ratPt → Set (Fil V)) : Prop where
  finite : ∀ d, (period ⁻¹' {d}).Finite
  arrows : ∀ r, period (J.source r) = period (J.target r)

variable {period : J.obj.ratPt → Set (Fil V)}

omit [FiniteDimensional ℂ V] in
theorem Original.reduction (h : Original J period) : Original J.reduced (period ∘ J.objPoints) where
  finite d := by
    change (J.objPoints ⁻¹' (period ⁻¹' {d})).Finite
    exact (h.finite d).preimage J.objPoints.injective.injOn
  arrows r := by
    simp only [Function.comp_apply, J.objPoints_source, J.objPoints_target]
    exact h.arrows (J.arrPoints r)

/-- A germ is required to project to the actual period on its whole domain.
This permits stating the section estimate only for one system of such germs. -/
structure Represents (M : Model V) (period : J.obj.ratPt → Set (Fil V))
    (L : ∀ x : J.obj.ratPt, PathGeneration.LiftGerm (Flag M) x) : Prop where
  projects : ∀ i x, M.orbit ((L i).val x).fil = period x.val
  orbits : J.GermOrbits (Marking M) L
  horizontal : ∀ x, (L x).BranchHorizontal

theorem representatives (h : Original J period)
    (desc : AtlasLifts M (period ∘ J.objPoints)) (ht : SingularTests M (period ∘ J.objPoints)) :
    ∃ L, Represents (J := J) M period L := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : LocallyOfFinitePresentation J.reduced.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨P, proj⟩ := presentation J.reduced desc ht h.reduction.arrows
  let A : ∀ x : J.reduced.obj.ratPt, PathGeneration.LiftGerm (Flag M) x := fun x ↦
    ⟨P.dom (P.cover x).choose, P.isOpen _, (P.cover x).choose_spec, P.val _, P.hol _,
      (discrete_fibres_iff_isolated _).mpr (P.isolated _)⟩
  refine ⟨J.liftReduced A, ?_, J.germOrbits_liftReduced ?_, J.branchHorizontal_liftReduced ?_⟩
  · intro i x
    change M.orbit ((A _).val ⟨J.objPoints.symm x.val,x.property⟩).fil = _
    exact (proj _ _).trans (congrArg period (J.objPoints.apply_symm_apply x.val))
  · intro x y r hx hy
    exact MulAction.mem_orbit_iff.mp (MulAction.orbit_eq_iff.mp
      (P.orbits (P.cover x).choose (P.cover y).choose r hx hy).symm)
  · exact fun x ↦ ((A x).branchHorizontal_iff).mpr (P.horizontal (P.cover x).choose)

/-- Fix just one family of representatives arising from the descent proof. -/
def chosen (h : Original J period) (desc : AtlasLifts M (period ∘ J.objPoints))
    (ht : SingularTests M (period ∘ J.objPoints)) := (representatives h desc ht).choose

variable {S : Scheme.{0}} {D : Atlas S} {σ : Sp ℂ ⟶ S}

section Descent
variable [IsSFT (pullback.fst σ D.p)]

/-- No additional representation or holomorphic group action is supplied:
use the original marking group acting on the underlying real vector space. -/
theorem of_descent [S.IsSeparated] [GroupoidLaws D] [IsAffine D.U]
    {period : (RelativeDiagonal.J₀ D σ).obj.ratPt → Set (Fil V)}
    (h : Original (RelativeDiagonal.J₀ D σ) period)
    (desc : AtlasLifts M (period ∘ (RelativeDiagonal.J₀ D σ).objPoints))
    (ht : SingularTests M (period ∘ (RelativeDiagonal.J₀ D σ).objPoints))
    (quo : OpenQuotients)
    (est : FibreEstimates (Marking M) V (RelativeDiagonal.J₀ D σ) (chosen h desc ht)) :
    ChartStepAt D σ := by
  have ok : Represents M period (chosen h desc ht) := (representatives h desc ht).choose_spec
  exact ChartStepAt.of_relative (RelativeDiagonal.scalarAtlas D σ) (chosen h desc ht)
    ok.orbits marking_hol ok.horizontal quo est
end Descent

section Normalized
variable {B : Atlas (Sp ℂ)} {I : ComplexAtlas B}

omit [FiniteDimensional ℂ V] in
/-- The new period has finite fibres because the normalization comparison
is finite. No finiteness is imposed on the projective resolution. -/
theorem Original.comparison (h : Original J period) (f : I.obj ⟶ J.obj) [IsFinite f.hom]
    (b : B.R ⟶ R.R) (hs : b ≫ R.s = B.s ≫ f.hom) (ht : b ≫ R.t = B.t ≫ f.hom) :
    Original I (period ∘ f.pt) where
  finite d := by
    have hf (y : J.obj.ratPt) : (f.pt ⁻¹' {y}).Finite :=
      Set.finite_coe_iff.mp (f.finite_pointsFiber y)
    apply ((h.finite d).biUnion (fun x _ ↦ hf x)).subset
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨f.pt x, hx, rfl⟩
  arrows r := by
    obtain ⟨u,hs',ht'⟩ := arrows_of_squares I J f b hs ht r
    simp only [Function.comp_apply, ← hs', ← ht']
    exact h.arrows u

/-- An actual local flag and its pullbacks to complex coordinate domains. -/
def FlagAt (M : Model V) (obs : I.obj.ratPt → Set (Fil V)) (x : I.obj.ratPt) : Prop :=
  ∃ (U : Set I.obj.ratPt) (F : I.obj.ratPt → Flag M), IsOpen U ∧ x ∈ U ∧
    (∀ y ∈ U, HolAt F y ∧ M.orbit (F y).fil = obs y) ∧
    ∀ {n : ℕ} (φ : Cn n → I.obj.ratPt) (t : Cn n), HolAt φ t → φ t ∈ U →
      Horizontal (fun w ↦ (F (φ w)).fil) t

/-- Only germwise factorization is used here. The lifts to the resolution
need not agree between different centres. -/
theorem flagAt_of_factor {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ} {s : (Sp ℂ).pt ℂ}
    {obs : I.obj.ratPt → Set (Fil V)} {up : ρ.An s → Set (Fil V)}
    (hl : LocalLifts M up) (x : I.obj.ratPt) (d : I.obj.ratPt → ρ.An s) (hd : HolAt d x)
    (eq : up ∘ d =ᶠ[𝓝 x] obs) : FlagAt (I := I) M obs x := by
  obtain ⟨A, hm, _⟩ := hl.patch (d x) univ_mem
  have test {n : ℕ} (φ : Cn n → ρ.An s) (t : Cn n) (hφ : HolAt φ t) (hz : φ t ∈ A.domain) :
      Horizontal (fun w ↦ (A.flags (φ w)).fil) t := by
    obtain ⟨_,c,hc,hh⟩ := A.horizontal _ hz
    apply (hh.comp (φ := c ∘ φ) (z := t) ((c.regAt hc).comp hφ).analyticAt).congr
    filter_upwards [hφ.continuousAt.eventually (c.eventually_left_inv hc)] with z he
    exact congrArg (fun y ↦ (A.flags y).fil) he
  have hol (y : ρ.An s) (hy : y ∈ A.domain) : HolAt A.flags y := by
    obtain ⟨_,c,hc,_⟩ := A.horizontal _ hy
    have hcs := c.symm_regAt (c.map_source hc)
    have hm' : c.symm (c y) ∈ A.domain := by rwa [c.left_inv hc]
    have h : HolAt (A.flags ∘ c.symm) (c y) := by
      apply flag_horizontal_hol
      filter_upwards [hcs.eventually, hcs.continuousAt.eventually (A.isOpen.eventually_mem hm')]
        with z hz hmem
      exact test c.symm z hz hmem
    apply (h.comp (c.regAt hc)).congr
    filter_upwards [c.eventually_left_inv hc] with z hz
    exact congrArg A.flags hz
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp
    (hd.eventually.and ((hd.continuousAt.eventually (A.isOpen.eventually_mem hm)).and eq))
  refine ⟨U,A.flags ∘ d,ho,hx,fun y hy ↦ ?_, ?_⟩
  · obtain ⟨hy',hh,he⟩ := hu hy
    exact ⟨(hol _ hh).comp hy', (A.projects _ hh).trans he⟩
  · intro n φ t hφ ht
    exact test (d ∘ φ) t ((hu ht).1.comp hφ) (hu ht).2.1

/-- The estimate may use germs on this normalized part only. -/
theorem representatives_on_part {obs : I.obj.ratPt → Set (Fil V)}
    (h : Original I obs) (hf : ∀ x, FlagAt (I := I) M obs x) :
    ∃ L, Represents (J := I) M obs L := by
  choose U F ho hm hp ht using hf
  have : IsSFT I.obj.π := I.objFT
  let L : ∀ x : I.obj.ratPt, PathGeneration.LiftGerm (Flag M) x := fun i ↦
    ⟨U i, ho i, hm i, fun z ↦ F i z.val,
     fun y ↦ ((hp i _ y.property).1).comp regAt_subtype_val, fun d ↦ by
      apply Set.Finite.isDiscrete
      apply (Set.Finite.preimage (f := (Subtype.val : U i → I.obj.ratPt))
        Subtype.val_injective.injOn (h.finite (M.orbit d.fil))).subset
      intro y hy
      change F i y.val = d at hy
      change obs y.val = M.orbit d.fil
      rw [← (hp i _ y.property).2, hy]⟩
  refine ⟨L, fun i z ↦ (hp i _ z.property).2, ?_, ?_⟩
  · intro i j r hi hj
    apply MulAction.mem_orbit_iff.mp
    apply MulAction.orbit_eq_iff.mp
    symm
    apply same_orbit
    exact ((hp i _ hi).2.trans (h.arrows r)).trans (hp j _ hj).2.symm
  · intro i
    apply (L i).branchHorizontal_iff.mpr
    intro Z _ a j y hy hs
    obtain ⟨c,hc⟩ := hs.hasDim_an (x := y)
    have hφ : HolAt (j ∘ c.symm) (c y) := (a.regAt_an rfl _).comp (c.symm_regAt (c.map_source hc))
    have hu : (j ∘ c.symm) (c y) ∈ U i := by rw [Function.comp_apply, c.left_inv hc]; exact hy
    refine ⟨_,c,F i ∘ j ∘ c.symm,hc,?_,?_⟩
    · filter_upwards [hφ.continuousAt.eventually ((ho i).eventually_mem hu)] with w hw
      exact ⟨hw,rfl⟩
    · exact (horizontal_iff_griffiths ((hp i _ hu).1.comp hφ)).mp (ht i _ _ hφ hu)

scoped instance reducedLfp (J : ComplexAtlas R) : LocallyOfFinitePresentation J.reduced.obj.π := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

/-- The exceptional centres on a finite comparison are a literal finite
set of complex points, also for nonreduced original atlases. -/
def bad (J : ComplexAtlas R) (f : I.obj ⟶ J.obj) : Set I.obj.ratPt :=
  {x | J.objPoints.symm (f.pt x) ∉ locus J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π
    (Sp.pt (.id ℂ))}

theorem bad_finite (f : I.obj ⟶ J.obj) [IsFinite f.hom]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0) :
    (bad (I := I) J f).Finite := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : LocallyOfFinitePresentation J.reduced.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian J.reduced.obj.π
  have := QuasiCompact.compactSpace_of_compactSpace J.reduced.obj.π
  have : AlgebraicGeometry.IsNoetherian J.reduced.obj.X := {}
  have fin := finite_singular_of_dim_le_zero J.reduced.obj.π dim
  have red := fin.preimage J.reduced.obj.support_injective.injOn
  have orig := red.preimage J.objPoints.symm.injective.injOn
  have hf (y : J.obj.ratPt) : (f.pt ⁻¹' {y}).Finite :=
    Set.finite_coe_iff.mp (f.finite_pointsFiber y)
  apply (orig.biUnion (fun x _ ↦ hf x)).subset
  intro x hx
  refine Set.mem_iUnion₂.mpr ⟨f.pt x, ⟨SFT.ratPt_closed _,?_⟩,rfl⟩
  intro hreg
  apply (show J.objPoints.symm (f.pt x) ∉ locus J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π (Sp.pt (.id ℂ)) from hx)
  unfold Q478.Res.Glue.locus
  rw [J.reduced.obj.π.smoothLocus.range_ι]
  exact hreg

variable {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X}

/-- Outside the finite set use the actual inverse of the fixed resolution.
Only the exceptional centres on this normal part require extensions. -/
theorem of_isolated_part (h : Original J period)
    (hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (f : I.obj ⟶ J.obj) [IsFinite f.hom] (b : B.R ⟶ R.R)
    (hs : b ≫ R.s = B.s ≫ f.hom) (ht : b ≫ R.t = B.t ≫ f.hom)
    (ext : (bad (I := I) J f).Finite → ∀ x ∈ bad (I := I) J f,
      FlagAt (I := I) M (period ∘ f.pt) x) :
    ∃ L, Represents (J := I) M (period ∘ f.pt) L := by
  apply representatives_on_part (h.comparison f b hs ht)
  intro x
  by_cases hx : x ∈ bad (I := I) J f
  · exact ext (bad_finite (I := I) f dim) x hx
  have hx' : J.objPoints.symm (f.pt x) ∈ locus J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π
      (Sp.pt (.id ℂ)) := not_not.mp hx
  obtain ⟨d, hd, he⟩ := inverse_on_open hp (Sp.pt (.id ℂ)) _ hx'
  have hφ := (J.hol_objPoints_symm (f.pt x)).comp (f.regAt_pt x)
  apply flagAt_of_factor hl x _ (hd.comp (f := J.objPoints.symm ∘ f.pt) hφ)
  filter_upwards [hφ.continuousAt.eventually he] with y hy
  change p.an hp.over (d (J.objPoints.symm (f.pt y))) = J.objPoints.symm (f.pt y) at hy
  simp only [Function.comp_apply, hy, Homeomorph.apply_symm_apply]

/-- A local holomorphic factorization into the resolution suffices even
at an exceptional centre. Equality of the period germs is enough. -/
theorem exceptional_of_factor
    (hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
    (f : I.obj ⟶ J.obj) (x : I.obj.ratPt) (d : I.obj.ratPt → P.π.An (Sp.pt (.id ℂ))) (hd : HolAt d x)
    (eq : ((period ∘ J.objPoints) ∘ p.an hp.over) ∘ d =ᶠ[𝓝 x] period ∘ f.pt) :
    FlagAt (I := I) M (period ∘ f.pt) x := flagAt_of_factor hl x d hd eq

end Normalized

section Parts
open Positive.OrderComparison Positive.Resolved

/-- The residual input for a normal connected part of the finite comparison.
The first clause is confined to the finite exceptional set. The second
concerns only the selected germs for this particular pulled-back period. -/
def PartInput (J : ComplexAtlas R) (M : Model V) (period : J.obj.ratPt → Set (Fil V)) : Prop :=
  ∀ (B : Atlas (Sp ℂ)) [GroupoidLaws B] (I : ComplexAtlas B), I.base = B.p →
    IsAffine B.U → nnNormal B.U → SaturatedConnected I → 0 < topologicalKrullDim B.U →
    ∀ (f : I.obj ⟶ J.obj) [IsFinite f.hom] (b : B.R ⟶ R.R) [IsFinite b],
      b ≫ R.s = B.s ≫ f.hom → IsPullback b B.t R.t f.hom →
      ((bad (I := I) J f).Finite → ∀ x ∈ bad (I := I) J f, FlagAt (I := I) M (period ∘ f.pt) x) ∧
      ∀ (rep : ∃ L, Represents (J := I) M (period ∘ f.pt) L),
      ∀ (O T : SchFT ℂ) (v : T ⟶ I.obj) (g : T ⟶ O),
        Nonempty T.X → IsOpenImmersion v.hom → Surjective g.hom → Etale g.hom →
        Smooth O.π → IsQuasiProjective O.π → LocalOrbit I v g →
        IrreducibleSpace O.X → 0 < topologicalKrullDim O.X → DenseRange v.hom →
        LocalSections (Marking M) V rep.choose I (𝟙 I.obj) v g

variable {N W : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}
    {J₀ : ComplexAtlas R} {obs : J₀.obj.ratPt → Set (Fil V)}
    {Z : Resolution.Model (J₀.reduced.obj.π.smoothLocus.ι ≫ J₀.reduced.obj.π)}
    {z : Z.Y ⟶ J₀.reduced.obj.X}

/-- Use the finite map to prove finiteness and preserve arrows, then apply
local-orbit chart construction directly to the normal part. -/
theorem isolated_part [IsAffine D.U] {R₁ : Atlas (Sp ℂ)} [GroupoidLaws R₁]
    (J : ComplexAtlas R₁) (hp : J.base = R₁.p) (hconn : SaturatedConnected J)
    (hc : IsClosedImmersion (prod.lift W.π a)) (hσ : W.π ≫ σ = a ≫ D.p)
    [IsFinite p.hom] (hn : nnNormal N.X) (ha : HasAction D (U.ι ≫ a) (U.ι ≫ W.π))
    (e : J.obj ⟶ N) [IsOpenImmersion e.hom] [IsClosedImmersion e.hom]
    (hd : 0 < topologicalKrullDim R₁.U) (hdense : Dense ((e ≫ p).hom ⁻¹' (U : Set W.X)))
    (l : R₁.R ⟶ D.R) (tgt : IsPullback l R₁.t D.t ((e ≫ p).hom ≫ a))
    (src : R₁.s ≫ (e ≫ p).hom ≫ a = l ≫ D.s)
    (P : RelativeScalarAtlas D σ J₀)
    (h : Original J₀ obs)
    (hz : Z.Resolves J₀.reduced.obj.π.smoothLocus.ι J₀.reduced.obj.π z)
    (hl : LocalLifts M ((obs ∘ J₀.objPoints) ∘ z.an hz.over))
    (dim : topologicalKrullDim ↥((J₀.reduced.obj.π.smoothLocus : Set J₀.reduced.obj.X)ᶜ) ≤ 0)
    (quo : OpenQuotients) (parts : PartInput J₀ M obs) : ChartData D p a U := by
  have : IsAffine N.X := node_affine hc p
  have hf : IsAffine R₁.U := isAffine_of_isAffineHom e.hom
  have hn' := nnNormal_of_open e.hom hn
  have : IsFinite (e ≫ p).hom := inferInstanceAs (IsFinite (e.hom ≫ p.hom))
  obtain ⟨f,hfin,_,b,hb,_,hs,pb⟩ := P.finite_comparison J hσ.symm hc (e ≫ p) l tgt src
  have sat := part_good_saturated J (e ≫ p) U ha l tgt.w src
  obtain ⟨O,T,v,g,ht,hv,hg,het,hsm,hpr,hsub,Q⟩ := quo R₁ J hp hf hn' hconn hd
    ((e ≫ p).hom ⁻¹ᵁ U) hdense sat
  have good : range ((v ≫ e) ≫ p).hom ⊆ range U.ι := by
    rw [Category.assoc,U.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hsub (mem_range_self x)
  have : LocallyQuasiFinite g.hom :=
    Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified g.hom
  have dv := Q.dense hconn hn'
  obtain ⟨ext, bound⟩ := parts R₁ J hp hf hn' hconn hd f b hs pb
  have rep := of_isolated_part (I := J) h hz hl dim f b hs pb.w ext
  have sec := bound rep O T v g ht hv hg het hsm hpr Q
    (Q.irreducible hconn hn') (coarse_positive_dimension v g dv hd) dv
  have : IsFinite (𝟙 J.obj : J.obj ⟶ J.obj).hom := inferInstanceAs (IsFinite (𝟙 J.obj.X))
  exact ChartData.of_local_orbit J hn' hconn e hd l tgt src v g Q good J (𝟙 J.obj) (𝟙 R₁.R)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    rep.choose rep.choose_spec.orbits marking_hol rep.choose_spec.horizontal sec

/-- Single-embedding arithmetic recursion. All normalizations, connected
parts and finite Cartesian comparisons are selected internally. -/
theorem isolated_step [S.IsSeparated] [GroupoidLaws D] [IsAffine D.U]
    (P : RelativeScalarAtlas D σ J₀)
    (h : Original J₀ obs)
    (hz : Z.Resolves J₀.reduced.obj.π.smoothLocus.ι J₀.reduced.obj.π z)
    (hl : LocalLifts M ((obs ∘ J₀.objPoints) ∘ z.an hz.over))
    (dim : topologicalKrullDim ↥((J₀.reduced.obj.π.smoothLocus : Set J₀.reduced.obj.X)ᶜ) ≤ 0)
    (quo : OpenQuotients) (parts : PartInput J₀ M obs) : ChartStepAt D σ := by
  intro W a hσ _ hd _ hc U hq hf _ hi _ ha hn he
  obtain ⟨act,_,hb,hs⟩ := he
  have : AlgebraicGeometry.IsReduced U.ι.normalization := by
    refine @isReduced_of_isReduced_stalk _ fun x => ?_
    have : IsDomain (U.ι.normalization.presheaf.stalk x) := (hn x).1
    infer_instance
  have laws := NormAction.laws D U a act hb hs
  obtain ⟨C⟩ := exists_part (NormAction.complex D U a act hb hs) (positive_normalization U hd)
  have laws' := C.laws
  have ht := C.target (NormAction.target D U a act hb hs)
  have hs' := C.source (NormAction.source D U a act hb hs)
  rw [← Category.assoc] at ht hs'
  have hp : C.complex.base = C.atlas.p := C.e.over.symm
  have hnorm : IsFinite (normMap W U).hom := hf
  have hop : IsOpenImmersion C.inc.hom := C.op
  have hcl : IsClosedImmersion C.inc.hom := C.cl
  exact isolated_part C.complex hp C.saturatedConnected hc hσ hn ha C.inc C.pos
    (part_dense U C.inc) _ ht hs'.w.symm P h hz hl dim quo parts
end Parts

#print axioms isolated_step

/-- Two sufficient inputs for the effective application. In the isolated
case no comparison of fundamental groups or descent on the original atlas
is required. In the first case the estimate uses just the descended family. -/
inductive Branch (J : ComplexAtlas R) (M : Model V) {period : J.obj.ratPt → Set (Fil V)}
    (h : Original J period) : Prop where
  | klt {X : Scheme.{0}} (i : X ⟶ J.reduced.obj.X) [IsOpenImmersion i] (hd : DenseRange i)
      {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}
      (hp : P.Resolves i J.reduced.obj.π p)
      (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
      (comparison : ExceptionalComparison i hp.over (Sp.pt (.id ℂ)))
      (tests : SingularTests M (period ∘ J.objPoints))
      (estimate : FibreEstimates (Marking M) V J
        (chosen h (klt_descent hp hd comparison h.reduction.finite hl) tests))
  | isolated {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
      {p : P.Y ⟶ J.reduced.obj.X}
      (hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p)
      (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
      (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
      (parts : PartInput J M period)

/-- Forgetting the estimates gives exactly the geometric route of §6. -/
theorem Branch.route {h : Original J period} (b : Branch J M h) :
    Route M (period ∘ J.objPoints) := by
  cases b with
  | klt i hd hp hl cmp _ _ => exact .klt i hd hp hl cmp
  | isolated hp hl dim _ => exact .isolated hp hl dim

/-- Resolution, original finiteness and invariance can be checked with any
one model. Neither a group action nor a real representation is an input. -/
inductive Input (J : ComplexAtlas R) : Prop where
  | mk {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      {M : Model V} {period : J.obj.ratPt → Set (Fil V)} (h : Original J period) (b : Branch J M h)

/-- Output in the exact place-fibre interface consumed by the enumerator. -/
theorem normal_step [S.IsSeparated] [GroupoidLaws D]
    {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A] {d w k : ℕ}
    (T : ZeroJoin.Chart D U A B d w k) (σ : Sp ℂ ⟶ S) (quo : OpenQuotients)
    (input : letI := ChartFiniteType.pullback_sft T σ
             Input (RelativeDiagonal.J₀ D σ)) : PlaceFiber.NormalStepAt D σ := by
  have := ChartFiniteType.obj_affine T
  let := ChartFiniteType.pullback_sft T σ
  obtain ⟨h,b⟩ := input
  cases b with
  | klt i hd hp hl cmp tests est =>
    exact (of_descent h (klt_descent hp hd cmp h.reduction.finite hl) tests quo est).normal
  | isolated hp hl dim parts =>
    exact (isolated_step (RelativeDiagonal.scalarAtlas D σ) h hp hl dim quo parts).normal

#print axioms Branch.route
#print axioms normal_step
end Positive.TheoremSix
end

open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Positive.Output.PlaceClasses
open Descent AtlasComparison AtlasYoneda StackTransport PlaceInput PlacePresentation Active
universe u v
/-- Conditional §6.1, with the same output type as `can_enumerate_polarized`. The analytic witnesses occur only in the correctness
hypotheses of `Can`. The output supplies a computable descent table, counts,
and the exact essential-image criterion, including uniqueness of the row. -/
theorem theorem_6_1 (quo : OpenQuotients) :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT rows : List (List (𝓞 K)), INPUT d w k r : ℕ,
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code,
      INPUT q : Fin k → ZeroJoin.Code, INPUT E : Fin r → MvPolynomial (Fin k) (𝓞 K),
      INPUT unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K), INPUT invCode : Fin d → ZeroJoin.Code,
      ALL (S : Finset (FinPlace K)) (h : Presents S rows)
        (D : Atlas (placeOpen K (products rows)).toScheme)
        (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
        [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
        [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
        (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
        (T : Chart D U A B d w k),
      letI := coefficients T
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ALL (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l))
        (_ : letI := ChartFiniteType.pullback_sft T (affineMap K ℂ ≫ h.generic)
             TheoremSix.Input (RelativeDiagonal.J₀ D (affineMap K ℂ ≫ h.generic))),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (rowIdeal (products rows) = ⨅ x ∈ S, x.asIdeal ∧
          (Set.range (placeOpen K (products rows)).ι)ᶜ = PlaceInput.point '' (S : Set (FinPlace K)) ∧
          t.yoneda.atlas = D ∧ Complete (D := D) h.generic z ∧ (∀ i, Batch.Correct h.generic (z (g i).val) (L i)) ∧
          CategoricalRows h.generic L ∧ AllCoverRows h.generic L ∧ AllFamilyRows h.generic L ∧
          IntegralTable t.present h.generic L ∧
          (∀ Y : Value F (Over.mk h.generic), (restrictStack F h.generic).essImage Y ↔
            ∃! r : Row L, Occurs h.generic L ((overFibre t.present h.generic).obj Y) r) ∧
          (∀ Y Z : Value F (Over.mk h.generic), ∀ i j : Row L,
            Occurs h.generic L ((overFibre t.present h.generic).obj Y) i →
            Occurs h.generic L ((overFibre t.present h.generic).obj Z) j →
              (i = j ↔ Nonempty (Y ≅ Z))) ∧
          (∃ e : Skeleton (restrictStack F h.generic).EssImageSubcategory ≃ Row L,
            ∀ Y i, e (toSkeleton Y) = i ↔
              Occurs h.generic L ((overFibre t.present h.generic).obj Y.obj) i) ∧
          Finite (IntegralClasses F) ∧
          Finite (Skeleton (restrictStack F h.generic).EssImageSubcategory) ∧
          Nat.card (IntegralClasses F) =
            ∑ i, (L i).t ∧
          Nat.card (Skeleton (restrictStack F h.generic).EssImageSubcategory) = ∑ i, (L i).t)
        (getE (products rows) ∧ₑ getE (Nat.card (IntegralClasses F)) ∧ₑ
          getE (Nat.card (Skeleton (restrictStack F h.generic).EssImageSubcategory)) ∧ₑ
          getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
          getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := PlaceClasses.can_enumerate_classes.{u,v}
  eff_intro K _ hK rows d w k r v p q E unitCode invCode S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  eff_intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  eff_intro hq hE lifts
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have progress := TheoremSix.normal_step T (affineMap K ℂ ≫ h.generic) quo lifts
  eff_apply run K rows d w k r v p q E unitCode invCode S h D F t U A B T hv H hq hE progress
  all_goals eff

#print axioms Positive.Output.PlaceClasses.theorem_6_1
end Positive.Output.PlaceClasses
end
