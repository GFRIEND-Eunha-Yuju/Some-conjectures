import SixFibreStep
import SixNormalTransfer

/-!
# §6. Tests on the intrinsic singular locus and on the geometric exceptional fibres

The smooth points lost on restricting to a resolution open need not be finite or closed.
First extend on the smooth locus; use density to glue the extensions with their original
bound, then apply the singular-point test.  The topology argument uses the *double locus*
of a parametrization, not a connectedness assumption on each of its point fibres.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Set Topology Filter
open scoped Manifold ContDiff
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Q478.Res.Glue.FibreNerve
open Positive.Active Positive.PathGeneration Positive.ResolutionGerms Positive.ResolutionAnalytic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.TheoremSix
section Removal

variable {T : Type} [TopologicalSpace T] {m : ℕ} {e : T → Cn m} {R U : Set T}

/-- Gluing bounded extensions across two successive complements. The intermediate values
are forced by density, even at limit points of the deleted part of the larger open. -/
private theorem remove_in_stages (he : Continuous e) (hd : Dense R) (sub : R ⊆ U)
    (hu : ScalarRemovable e U)
    (localExt : ∀ y ∈ U, ∀ (u : T → ℂ) (C : ℝ),
      (∀ᶠ z in 𝓝 y, z ∈ R → ‖u z‖ ≤ C ∧ AmbientGerm ℂ e u z) →
      ∃ f : Cn m → ℂ, AnalyticAt ℂ f (e y) ∧ ∀ᶠ z in 𝓝 y, z ∈ R → u z = f (e z)) :
    ScalarRemovable e R := by
  classical
  intro x u C h
  let E (y : T) (f : Cn m → ℂ) := AnalyticAt ℂ f (e y) ∧
    ∀ᶠ z in 𝓝 y, z ∈ R → u z = f (e z)
  let v (y : T) := if a : ∃ f, E y f then a.choose (e y) else u y
  have value (y : T) (f : Cn m → ℂ) (hf : E y f) : v y = f (e y) := by
    have a : ∃ g, E y g := ⟨f, hf⟩
    rw [show v y = a.choose (e y) by simp only [v, dite_eq_left a]]
    apply tendsto_nhds_unique_of_frequently_eq
      (a.choose_spec.1.continuousAt.comp he.continuousAt)
      (hf.1.continuousAt.comp he.continuousAt)
    refine (mem_closure_iff_frequently.mp (hd y)).mp ?_
    filter_upwards [a.choose_spec.2, hf.2] with z hz hz' hR
    exact (hz hR).symm.trans (hz' hR)
  have hv : ∀ᶠ y in 𝓝 x, y ∈ U → ‖v y‖ ≤ C ∧ AmbientGerm ℂ e v y := by
    filter_upwards [h.eventually_nhds] with y hy hyU
    obtain ⟨f, hf, eq⟩ := localExt y hyU u C hy
    refine ⟨?_, f, contMDiffAt_iff_contDiffAt.mpr hf.contDiffAt, ?_⟩
    · rw [value y f ⟨hf,eq⟩]
      apply isClosed_Iic.mem_of_frequently_of_tendsto _
        (hf.continuousAt.comp he.continuousAt).norm.tendsto
      refine (mem_closure_iff_frequently.mp (hd y)).mp ?_
      filter_upwards [hy, eq] with z hz heq hzR
      change ‖f (e z)‖ ≤ C
      rw [← heq hzR]
      exact (hz hzR).1
    · filter_upwards [he.continuousAt.eventually hf.eventually_analyticAt,
        eq.eventually_nhds] with z hz hz'
      exact value z f ⟨hz,hz'⟩
  obtain ⟨b,hb,eq⟩ := hu x v C hv
  refine ⟨b,hb,?_⟩
  filter_upwards [eq] with z hz hzR
  refine Eq.trans (b := v z) ?_ (hz (sub hzR))
  unfold v
  split
  · rename_i a
    exact a.choose_spec.2.self_of_nhds hzR
  · rfl

/-- Restrict the scalar test to any dense smooth Zariski open. No projection sheets or
normal-stalk hypotheses are needed at omitted smooth points. -/
theorem removable_of_smoothLocus {K : Type} [Field K] {X Z : Scheme.{0}}
    {π : X ⟶ Sp K} [LocallyOfFinitePresentation π] {s : (Sp K).pt ℂ}
    {i : Z ⟶ X} [IsOpenImmersion i] (hi : Smooth (i ≫ π)) (hd : DenseRange i)
    {e : π.An s → Cn m} (he : Ambient e (locus π.smoothLocus.ι π s))
    (hn : ScalarRemovable e (locus π.smoothLocus.ι π s)) :
    Ambient e (locus i π s) ∧ ScalarRemovable e (locus i π s) := by
  obtain ⟨k,hk,_⟩ := Isolated.factor_open hi hd
  have sub : locus i π s ⊆ locus π.smoothLocus.ι π s := by
    rintro z ⟨a,ha⟩
    exact ⟨k a, by rw [← Scheme.Hom.comp_apply,hk]; exact ha⟩
  have op := i.isOpenEmbedding.isOpen_range
  refine ⟨⟨he.embed,he.hol,fun y hy ↦ he.immersive y (sub hy)⟩,
    remove_in_stages he.embed.continuous (π.dense_anSupport_open s op hd) sub hn ?_⟩
  intro y hy u C hu
  have sm : π.SmoothAt y.val.support := by
    change y.val.support ∈ range π.smoothLocus.ι at hy
    rw [π.smoothLocus.range_ι] at hy
    change y.val.support ∈ π.smoothLocus at hy
    rw [Scheme.Hom.mem_smoothLocus] at hy
    exact ⟨π.fpAt _,hy⟩
  obtain ⟨h,hh,hne,hr⟩ := equation_of_open op hd y
  obtain ⟨g,hg,eg⟩ := hol_extension_of_equation (R := locus i π s) (u := u) (C := C)
    (sm.hasDim_an (x := y)) hh hne hr (by
      filter_upwards [hu] with z hz hzR
      obtain ⟨bd,v,hv,ev⟩ := hz hzR
      exact ⟨bd, ((holAt_iff.mpr (contMDiffAt_iff_contDiffAt.mp hv).analyticAt).comp
        (he.hol z)).congr ev.symm⟩)
  obtain ⟨d,hd',ed⟩ := (he.immersive y hy).exists_retract
  have edy : d (e y) = y := ed.self_of_nhds
  have hv : HolAt (g ∘ d) (e y) := RegAt.comp (by rwa [edy]) hd'
  refine ⟨g ∘ d, hv.analyticAt, ?_⟩
  filter_upwards [eg,ed] with z hz hez hzR
  exact (hz hzR).trans (congrArg g hez.symm)

end Removal

local notation "s₀" => Sp.pt (RingHom.id ℂ)
local notation "Caff" n:max => 𝔸(Fin n; Sp ℂ)

section Algebraic

/-- A closed embedding and data only at intrinsic singular points suffice for *any*
dense smooth resolution open, independently of its exceptional locus. -/
theorem removal_of_singular_projections {X Z : Scheme.{0}} {π : X ⟶ Sp ℂ}
    [LocallyOfFinitePresentation π] {i : Z ⟶ X} [IsOpenImmersion i]
    (hi : Smooth (i ≫ π)) (hd : DenseRange i)
    {m : ℕ} (t : X ⟶ Caff m) [IsClosedImmersion t] (ht : t ≫ (Caff m ↘ Sp ℂ) = π)
    (hn : ∀ x ∉ locus π.smoothLocus.ι π s₀, let A := localCompletion (X.Os x.val.support)
                                            IsDomain A ∧ IsIntegrallyClosed A)
    (hs : ∀ x ∉ locus π.smoothLocus.ι π s₀, AlgebraicProjectionAt t ht (locus π.smoothLocus.ι π s₀) x) :
    let e := AffineSpace.anHomeomorph (Fin m) s₀ ∘ t.an ht
    Ambient e (locus i π s₀) ∧ ScalarRemovable e (locus i π s₀) := by
  have sm : Smooth (π.smoothLocus.ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  exact removable_of_smoothLocus hi hd (affine_ambient sm t ht)
    (scalarRemovable_of_algebraicCompletion t ht _ hn hs)

end Algebraic

section DoubleLocus
variable {Y W : Scheme.{0}} {π : Y ⟶ Sp ℂ}

/-- The equal-image relation is the continuous image of the *scheme* double locus.
Connectedness is required only for that locus, not separately over every point of `Y`. -/
private theorem connected_relation (g : W ⟶ Y) [LocallyOfFiniteType g]
    [LocallyOfFiniteType (g ≫ π)] (hc : ConnectedSpace ↥(pullback g g)) :
    let f := g.an (s := s₀) (π' := π) rfl
    _root_.IsConnected {z : (g ≫ π).An s₀ × (g ≫ π).An s₀ | f z.1 = f z.2} := by
  intro f
  let ρ := pullback.fst g g ≫ g ≫ π
  have w : pullback.snd g g ≫ g ≫ π = ρ := (pullback.condition_assoc (f := g) (g := g) π).symm
  let a := (pullback.fst g g).an (s := s₀) (π' := g ≫ π) rfl
  let b := (pullback.snd g g).an (s := s₀) w
  have : ConnectedSpace (ρ.An s₀) := (ρ.connected_an_iff s₀).mpr hc
  have eq : {z : (g ≫ π).An s₀ × (g ≫ π).An s₀ | f z.1 = f z.2} =
      range (fun z : ρ.An s₀ ↦ (a z, b z)) := by
    ext ⟨x,y⟩
    constructor
    · intro h
      have he : x.val.hom ≫ g = y.val.hom ≫ g :=
        congrArg (fun z : π.An s₀ ↦ z.val.hom) (show f x = f y from h)
      let z : (pullback g g).pt ℂ := ⟨pullback.lift x.val.hom y.val.hom he⟩
      have hz : ρ.pt z = s₀ := by
        apply Scheme.pt.ext
        change pullback.lift x.val.hom y.val.hom he ≫ pullback.fst g g ≫ g ≫ π = _
        rw [pullback.lift_fst_assoc]
        exact congrArg Scheme.pt.hom x.property
      exact ⟨⟨z,hz⟩, Prod.ext (Subtype.ext (Scheme.pt.ext (pullback.lift_fst ..)))
        (Subtype.ext (Scheme.pt.ext (pullback.lift_snd ..)))⟩
    · rintro ⟨z,he⟩
      rw [← he]
      refine Subtype.ext (Scheme.pt.ext ?_)
      change (z.val.hom ≫ pullback.fst g g) ≫ g = (z.val.hom ≫ pullback.snd g g) ≫ g
      rw [Category.assoc, pullback.condition, Category.assoc]
  rw [eq]
  exact isConnected_range (((pullback.fst g g).continuous_an rfl).prodMk
    ((pullback.snd g g).continuous_an w))

/-- A proper parametrization with connected double locus suffices. A marked self-edge
slides along that locus to the diagonal and then cancels. -/
theorem covered_of_connected_double (g : W ⟶ Y) [IsProper g] [Surjective g]
    [Smooth (g ≫ π)] [SimplyConnectedSpace ((g ≫ π).An s₀)]
    (hc : ConnectedSpace ↥(pullback g g)) : Covered (univ : Set (π.An s₀)) := by
  let f (_ : Unit) := g.an (s := s₀) (π' := π) rfl
  let := smooth_lpc (g ≫ π) s₀
  have prop : IsProperMap (f ()) := g.isProperMap_an rfl
  refine .maps (X := fun _ : Unit ↦ (g ≫ π).An s₀) f
    (.of_closed (fun _ ↦ prop.continuous) (fun _ ↦ prop.isClosedMap)) ?_ ?_
  · refine ⟨(), fun _ ↦ .nil, ?_⟩
    rintro ⟨⟩ ⟨⟩ x y h
    let q : Walk (X := fun _ : Unit ↦ (g ≫ π).An s₀) f () () := .nil
    refine Move.trans ?_ (Move.unit (i := ()) q x)
    exact Move.slide q (connected_relation (π := π) g hc).isPreconnected (fun _ a ↦ a) h rfl
  · exact fun z _ ↦ mem_iUnion.mpr ⟨(), (g.mem_range_an rfl z).mpr (g.surjective _)⟩

/-- A purely scheme-theoretic alternative to closed smooth branches. The source
of the parametrization has a dense cell; the map need not be an immersion. -/
inductive DoubleParametrization (π : Y ⟶ Sp ℂ) : Prop where
  | mk {W : Scheme.{0}} (g : W ⟶ Y) [IsProper g] [Surjective g] [Smooth (g ≫ π)]
      {n : ℕ} (a : Caff n ⟶ W) [IsOpenImmersion a] (dense : DenseRange a)
      (base : a ≫ g ≫ π = (Caff n ↘ Sp ℂ)) (double : ConnectedSpace ↥(pullback g g)) :
      DoubleParametrization π

theorem DoubleParametrization.covered (h : DoubleParametrization π) :
    Covered (univ : Set (π.An s₀)) := by
  obtain ⟨g,a,hd,ha,hc⟩ := h
  have := simple_of_affine_cell s₀ a hd ha
  exact covered_of_connected_double g hc

end DoubleLocus

section Exceptional
variable {K : Type} [Field K] {X I : Scheme.{0}} {π : X ⟶ Sp K} [LocallyOfFiniteType π]
    {s : (Sp K).pt ℂ} {i : I ⟶ X} [IsOpenImmersion i] {u : I ⟶ Sp K}
    {P : Resolution.Model u} {p : P.Y ⟶ X}

/-- A geometric fibre may use either kind of certificate, independently at each
exceptional point. Neither a topological comparison nor a normality input is used. -/
theorem comparison_of_exceptional_covers (hp : P.Resolves i π p) (hd : DenseRange i)
    (fib : ∀ x ∉ locus i π s, CellCover (pullback.snd p x.val.hom) ∨
      DoubleParametrization (pullback.snd p x.val.hom)) : ExceptionalComparison i hp.over s := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  apply (exceptionalComparison_iff_fibre_loops hp hd).mpr
  intro x hx
  have := IsProjective.isQuasiProjective (pullback.snd p x.val.hom)
  have cov : Covered (univ : Set ((pullback.snd p x.val.hom).An s₀)) :=
    (fib x hx).elim (fun h ↦ h.covered s₀) DoubleParametrization.covered
  have con := (connected_fibre_iff p hp.over x).mpr
    (((pullback.snd p x.val.hom).connected_an_iff s₀).mp cov.connectedSpace)
  exact ⟨con, vanishing_of_covered (.of_geometricFibre p hp.over x cov) con.nonempty⟩

end Exceptional

section Coordinates
local notation "E₀" n:max => AffineSpace.anHomeomorph (Fin n) s₀
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {m n : ℕ}

/-- Lift the individual coordinates through the quotient on global sections. -/
private theorem coordinate_lift (t : X ⟶ Caff m) [IsClosedImmersion t]
    (ht : t ≫ (Caff m ↘ Sp ℂ) = π) (u : X ⟶ Caff n) (hu : u ≫ (Caff n ↘ Sp ℂ) = π) :
    ∃ (q : Caff m ⟶ Caff n) (hq : q ≫ (Caff n ↘ Sp ℂ) = (Caff m ↘ Sp ℂ)), t ≫ q = u ∧
      ∀ z : π.An s₀, ((E₀ n) ∘ q.an hq ∘ (E₀ m).symm) ((E₀ m) (t.an ht z)) = (E₀ n) (u.an hu z) := by
  have hs : Function.Surjective t.appTop := (IsClosedImmersion.isAffine_surjective_of_isAffine t).2
  choose v hv using fun i : Fin n ↦ hs (u.appTop (AffineSpace.coord (Sp ℂ) i))
  let q := AffineSpace.homOfVector (Caff m ↘ Sp ℂ) v
  have hq : q ≫ (Caff n ↘ Sp ℂ) = (Caff m ↘ Sp ℂ) := AffineSpace.homOfVector_over ..
  have h : t ≫ q = u := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc,hq,ht,hu]
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord]
      exact hv i
  refine ⟨q,hq,h,fun z ↦ ?_⟩
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  apply congrArg (E₀ n)
  apply Subtype.ext
  change q.pt (t.pt z.val) = u.pt z.val
  rw [← Scheme.pt.pt_comp,h]

/-- The very same sheets, without relabelling. One map changes the base and separator;
the other transports the local holomorphic enumerations of the sheets. -/
private def changeProjection {T : Type} [TopologicalSpace T] {R : Set T} {x : T} {k d : ℕ}
    {e : T → Cn m} {f : T → Cn n} (p : FiniteProjection f R x k d)
    {a : Cn m → Cn n} {b : Cn n → Cn m} (ha : ∀ z, AnalyticAt ℂ a z)
    (hb : ∀ z, AnalyticAt ℂ b z) (ea : ∀ z, a (e z) = f z) (eb : ∀ z, b (f z) = e z) :
    FiniteProjection e R x k d where
  base := p.base ∘ a
  sep := p.sep ∘ a
  cut := p.cut
  baseHol := AnalyticAt.comp (by rw [ea]; exact p.baseHol) (ha _)
  sepHol := AnalyticAt.comp (by rw [ea]; exact p.sepHol) (ha _)
  cutHol := by simpa only [Function.comp_apply, ea] using p.cutHol
  dense := by simpa only [Function.comp_apply, ea] using p.dense
  sheet := p.sheet
  shrink := by simpa only [Function.comp_apply, ea] using p.shrink
  covers := by simpa only [Function.comp_apply, ea] using p.covers
  regular := by
    simp only [Function.comp_apply, ea]
    filter_upwards [p.regular] with z hz h
    obtain ⟨reg,inj,ψ,hψ,perm⟩ := hz h
    refine ⟨reg,inj,ψ,fun i ↦ ⟨(hψ i).1,?_⟩,perm⟩
    exact ((hb _).comp (hψ i).2).congr (.of_forall fun w ↦ eb (ψ i w))

private theorem analytic_coords (q : Caff m ⟶ Caff n)
    (hq : q ≫ (Caff n ↘ Sp ℂ) = (Caff m ↘ Sp ℂ)) (z : Cn m) :
    AnalyticAt ℂ ((E₀ n) ∘ q.an hq ∘ (E₀ m).symm) z :=
  ((AffineSpace.regAt_anHomeomorph _).comp ((q.regAt_an hq _).comp
    (AffineSpace.regAt_anHomeomorph_symm s₀ z))).analyticAt

/-- The singular-point projection criterion is invariant under changing the closed
embedding. In particular the witness embedding can be chosen separately at every point. -/
theorem projection_change_embedding (t : X ⟶ Caff m) [IsClosedImmersion t]
    (ht : t ≫ (Caff m ↘ Sp ℂ) = π) (u : X ⟶ Caff n) [IsClosedImmersion u]
    (hu : u ≫ (Caff n ↘ Sp ℂ) = π) {R : Set (π.An s₀)} {x : π.An s₀}
    (h : AlgebraicProjectionAt u hu R x) : AlgebraicProjectionAt t ht R x := by
  obtain ⟨a,ha,h₁,ea⟩ := coordinate_lift t ht u hu
  obtain ⟨b,hb,_,eb⟩ := coordinate_lift u hu t ht
  obtain ⟨k,d,q,hq,hfin,p,hw⟩ := h
  have w : (a ≫ q) ≫ (Caff k ↘ Sp ℂ) = (Caff m ↘ Sp ℂ) := by rw [Category.assoc,hq,ha]
  let A := (E₀ n) ∘ a.an ha ∘ (E₀ m).symm
  let r := changeProjection (e := (E₀ m) ∘ t.an ht) p
    (analytic_coords a ha) (analytic_coords b hb) ea eb
  refine ⟨k,d,a ≫ q,w,?_,r,?_⟩
  · rwa [← Category.assoc,h₁]
  · have lim : Tendsto A (𝓝 ((E₀ m) (t.an ht x))) (𝓝 ((E₀ n) (u.an hu x))) := by
      rw [← ea x]
      exact (analytic_coords a ha _).continuousAt.tendsto
    filter_upwards [lim.eventually hw] with z hz
    change p.base (A z) = (E₀ k) ((a ≫ q).an w ((E₀ m).symm z))
    rw [hz]
    simp only [A,Function.comp_apply,Homeomorph.symm_apply_apply]
    apply congrArg (E₀ k)
    apply Subtype.ext
    exact (Scheme.pt.pt_comp _ _ _).symm

end Coordinates

section Windows
open Positive.ResolutionArrows
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Twelve.PeriodFrames Q478.Hodge Positive.TransportAdapter PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.inc
  WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {period : J.obj.ratPt → Set (Fil V)}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}

/-- At each nonsmooth complex point, use any closed embedding, a finite algebraic
projection in those coordinates, and its compatible analytic sheets. -/
def PointwiseProjections (I : ComplexAtlas R) : Prop :=
  ∀ x ∉ Isolated.regular I, ∃ (m : ℕ) (t : I.obj.X ⟶ Caff m)
    (ht : t ≫ (Caff m ↘ Sp ℂ) = I.obj.π), IsClosedImmersion t ∧
      AlgebraicProjectionAt t ht (Isolated.regular I) x

/-- Choose common coordinates internally for an arbitrary affine complex atlas.
Only the dense smooth open, not a choice of resolution, is used here. -/
theorem removal_of_pointwise_projections (I : ComplexAtlas R) [IsAffine R.U]
    {j : Z ⟶ I.obj.X} [IsOpenImmersion j] (hj : Smooth (j ≫ I.obj.π)) (hd : DenseRange j)
    (hn : ∀ x ∉ Isolated.regular I, let A := localCompletion (I.obj.X.Os x.val.support)
                                   IsDomain A ∧ IsIntegrallyClosed A)
    (hs : PointwiseProjections I) :
    ∃ (m : ℕ) (e : I.obj.ratPt → Cn m),
      Ambient e (locus j I.obj.π s₀) ∧ ScalarRemovable e (locus j I.obj.π s₀) := by
  have : IsSFT I.obj.π := I.objFT
  have : LocallyOfFinitePresentation I.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨m,t,ht,_⟩ := Isolated.affine_coordinates I
  refine ⟨m,_,removal_of_singular_projections hj hd t ht hn ?_⟩
  intro x hx
  obtain ⟨n,u,hu,_,h⟩ := hs x hx
  exact projection_change_embedding t ht u hu h

/-- Produce the prescribed representatives without `Ambient`, `ScalarRemovable`,
`SingularTests` or `ExceptionalComparison` as inputs. -/
theorem representatives_of_exceptional_covers [IsAffine R.U] (h : Original J period)
    (hd : DenseRange i) (hp : P.Resolves i J.reduced.obj.π p)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
    (fib : ∀ x ∉ locus i J.reduced.obj.π s₀, CellCover (pullback.snd p x.val.hom) ∨
      DoubleParametrization (pullback.snd p x.val.hom))
    (hn : ∀ x ∉ Isolated.regular J.reduced, let A := localCompletion (J.reduced.obj.X.Os x.val.support)
                                           IsDomain A ∧ IsIntegrallyClosed A)
    (hs : PointwiseProjections J.reduced) : ∃ L, Represents (J := J) M period L := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : LocallyOfFinitePresentation J.reduced.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have hi : Smooth (i ≫ J.reduced.obj.π) := by rw [← P.over]; infer_instance
  obtain ⟨_,_,he,hr⟩ := removal_of_pointwise_projections J.reduced hi hd hn hs
  exact representatives h (klt_descent hp hd (comparison_of_exceptional_covers hp hd fib)
    h.reduction.finite hl) (tests_of_removable he (analytic_resolution hp s₀ hd).2.1 hr)

variable {S : Scheme.{0}} [S.IsSeparated] {D : Atlas S} [IsAffine D.U] {σ : Sp ℂ ⟶ S}

/-- Affineness of the complex atlas follows by base change from the arithmetic atlas. -/
theorem affine_relative (A : RelativeScalarAtlas D σ J) : IsAffine R.U := by
  have : IsAffineHom D.p := IsAffineHom.of_comp D.p (terminal.from S)
  have : IsAffineHom J.base := MorphismProperty.of_isPullback (P := @IsAffineHom) A.base.flip this
  exact isAffine_of_isAffineHom J.base

/-- Arithmetic endpoint. The projection data are intrinsic to the singular locus,
the two fibre criteria can be mixed, and the only positivity test is on the chosen
frame for one completion of each immersed patch. -/
theorem normalStep_of_exceptional_covers [GroupoidLaws D] (A : RelativeScalarAtlas D σ J)
    (h : Original J period) (hd : DenseRange i) (hp : P.Resolves i J.reduced.obj.π p)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
    (fib : ∀ x ∉ locus i J.reduced.obj.π s₀, CellCover (pullback.snd p x.val.hom) ∨
      DoubleParametrization (pullback.snd p x.val.hom))
    (hn : ∀ x ∉ Isolated.regular J.reduced, let B := localCompletion (J.reduced.obj.X.Os x.val.support)
                                           IsDomain B ∧ IsIntegrallyClosed B)
    (hs : PointwiseProjections J.reduced)
    (big : letI := affine_relative A
           let a := (representatives_of_exceptional_covers h hd hp hl fib hn hs).choose_spec
           ∀ I : ImmersedPatch J, ∃ W : WindowCompletion I.patch.O,
             Big (logCanonical W.T.π ((a.windowFrame I).maxBoundary W.tori))) :
    PlaceFiber.NormalStepAt D σ := by
  let := affine_relative A
  have a := (representatives_of_exceptional_covers h hd hp hl fib hn hs).choose_spec
  exact normalStep_of_finite_relative A (a.finite_of_big big)

end Windows
end Positive.TheoremSix

#print axioms Positive.TheoremSix.removable_of_smoothLocus
#print axioms Positive.TheoremSix.removal_of_singular_projections
#print axioms Positive.TheoremSix.covered_of_connected_double
#print axioms Positive.TheoremSix.DoubleParametrization
#print axioms Positive.TheoremSix.DoubleParametrization.covered
#print axioms Positive.TheoremSix.comparison_of_exceptional_covers
#print axioms Positive.TheoremSix.projection_change_embedding
#print axioms Positive.TheoremSix.PointwiseProjections
#print axioms Positive.TheoremSix.removal_of_pointwise_projections
#print axioms Positive.TheoremSix.representatives_of_exceptional_covers
#print axioms Positive.TheoremSix.affine_relative
#print axioms Positive.TheoremSix.normalStep_of_exceptional_covers
