import SixFibreGerms
import OAI.NumberTheory.Transcendence.Geo.Blowup.Projection
import OAI.NumberTheory.Transcendence.Geo.Blowup.Smooth
import OAI.NumberTheory.Transcendence.Geo.Blowup.Proper
import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

/-!
# §6.1. Germs under modifications by smooth centres

The exceptional fibre calculation uses actual blowup charts and the projection to
projective space. No hypothesis about the fundamental group of a fibre is used.
-/

noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm
open Positive.ResolutionGerms Positive.ResolutionAnalytic
open AlgebraicGeometry.Scheme.IdealSheafData AffineSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.TheoremSix.FibreModification

variable {ι : Type} [Finite ι] {S X Y : Scheme.{0}}

section Projective

local notation "s₀" => Sp.pt (RingHom.id ℂ)

private theorem proj_smooth : Smooth (prod.fst : Sp ℂ ⨯ PSpace ι ⟶ Sp ℂ) := by
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth)
    (PSpace.relChart _) (PSpace.iSup_relChart _)
  intro i
  rw [← PSpace.relChartIso_hom_over]
  infer_instance

omit [Finite ι] in
private theorem dense_cell [IrreducibleSpace S] (i : ι) : DenseRange (PSpace.ofAffine S i) := by
  have h : (1 : S.Line).Generates (fun _ : ι ↦ (1 : S.Raw)) :=
    ⟨fun _ ↦ LineBundle.reg_one _, fun _ ↦ ⟨i, isUnit_one⟩⟩
  let x := prod.lift (𝟙 S) h.hom (Classical.ofNonempty : S)
  have hx (j : ι) : x ∈ PSpace.relChart S j := by
    change (prod.lift (𝟙 S) h.hom ≫ prod.snd) _ ∈ PSpace.chart j
    rw [prod.lift_snd, h.hasCoords.mem_chart]
    exact isUnit_one
  change Dense (↑(PSpace.ofAffine S i).opensRange : Set ↥(S ⨯ PSpace ι))
  rw [PSpace.opensRange_ofAffine]
  intro y
  obtain ⟨j, hj⟩ := PSpace.exists_mem_relChart S y
  have hj' : IsIrreducible (PSpace.relChart S j : Set ↥(S ⨯ PSpace ι)) := by
    rw [← PSpace.opensRange_ofAffine]
    change IsIrreducible (range (PSpace.ofAffine S j))
    rw [← image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (Scheme.Hom.continuous _).continuousOn
  exact closure_mono inter_subset_right (subset_closure_inter_of_isPreirreducible_of_isOpen
    hj'.2 (PSpace.relChart S i).isOpen ⟨x, hx j, hx i⟩ hj)

/-- The complex points of the absolute projective space used by `originProjection`. -/
theorem projective_simple [Nonempty ι] : SimplyConnectedSpace ((PSpace ι).pt ℂ) := by
  let i : ι := Classical.ofNonempty
  have := proj_smooth (ι := ι)
  have := FibreNerve.simple_of_affine_cell (p := (prod.fst : Sp ℂ ⨯ PSpace ι ⟶ Sp ℂ)) s₀
    (PSpace.ofAffine (Sp ℂ) i) (dense_cell i) (PSpace.ofAffine_fst _ i)
  exact (Scheme.anFstHomeomorph (PSpace ι) s₀).symm.toHomotopyEquiv.simplyConnectedSpace

end Projective

section Origin

variable {q : Y ⟶ 𝔸(ι; S)} (h : (originIdeal S ι).IsBlowup q)

private theorem chart_rep [DecidableEq ι] (i : ι) (a : 𝔸(ι; S).pt ℂ) :
    PSpace.Rep (h.originProjection.pt ((h.affineSpaceChart i trivial).pt a))
      (fun j ↦ if j = i then 1 else ptCoord a j) := by
  have hr := (h.hasCoords_affineSpaceChart i).rep a
  rw [Scheme.pt.pt_comp] at hr
  convert hr using 1
  funext j
  by_cases e : j = i <;> simp [e, eval_raw]

private theorem lift_chart (y : Y.pt ℂ) {i : ι} (hy : PSpace.InChart (h.originProjection.pt y) i) :
    ∃ a : 𝔸(ι; S).pt ℂ, (h.affineSpaceChart i trivial).pt a = y := by
  rw [PSpace.inChart_iff, Scheme.pt.support_pt, h.originProjection_mem_chart] at hy
  change y ∈ range (h.affineSpaceChart i trivial).pt
  rw [Scheme.Hom.range_pt_support]
  exact hy

private theorem chart_fibre (i : ι) (a : 𝔸(ι; S).pt ℂ) :
    q.pt ((h.affineSpaceChart i trivial).pt a) = (blow S univ i).pt a := by
  rw [← Scheme.pt.pt_comp, h.affineSpaceChart_fac]

private theorem proj_inj (x : 𝔸(ι; S).pt ℂ) :
    Function.Injective (fun y : q.An x ↦ h.originProjection.pt y.val) := by
  classical
  rintro ⟨y, hy⟩ ⟨z, hz⟩ e
  change h.originProjection.pt y = h.originProjection.pt z at e
  obtain ⟨i, hi⟩ := PSpace.exists_inChart (h.originProjection.pt y)
  obtain ⟨a, rfl⟩ := lift_chart h y hi
  obtain ⟨b, rfl⟩ := lift_chart h z (e ▸ hi)
  have eq := (chart_fibre h i a).symm.trans (hy.trans (hz.symm.trans (chart_fibre h i b)))
  have ha := chart_rep h i a
  rw [e] at ha
  apply Subtype.ext
  change (h.affineSpaceChart i trivial).pt a = (h.affineSpaceChart i trivial).pt b
  apply congrArg _
  apply AffineSpace.pt_ext
  · simpa only [← Scheme.pt.pt_comp, blow_over] using congrArg (𝔸(ι; S) ↘ S).pt eq
  intro j
  by_cases hji : j = i
  · subst j
    simpa only [ptCoord_pt_blow, blowCoords_self] using congrArg (fun t ↦ ptCoord t i) eq
  · simpa [hji] using (ha.cross (chart_rep h i b) i j).symm

private theorem proj_surj (x : 𝔸(ι; S).pt ℂ) (hx : ∀ i, ptCoord x i = 0) :
    Function.Surjective (fun y : q.An x ↦ h.originProjection.pt y.val) := by
  classical
  intro v
  obtain ⟨i, hi⟩ := PSpace.exists_inChart v
  let a := AffineSpace.pt ((𝔸(ι; S) ↘ S).pt x) (fun j ↦ if j = i then 0 else PSpace.normVec i v j)
  have ha : (blow S univ i).pt a = x := by
    apply AffineSpace.pt_ext
    · rw [← Scheme.pt.pt_comp, blow_over, pt_over]
    intro j
    rw [ptCoord_pt_blow, hx j]
    by_cases hji : j = i
    · subst j; simp [blowCoords_self, a, ptCoord_pt]
    · rw [blowCoords_mem _ _ _ (mem_univ j) hji]
      simp [a, ptCoord_pt]
  refine ⟨⟨(h.affineSpaceChart i trivial).pt a, (chart_fibre h i a).trans ha⟩,
    (chart_rep h i a).unique (hi.rep_iff.mpr ⟨by simp, ?_⟩)⟩
  intro j
  by_cases hji : j = i <;> simp [a, ptCoord_pt, hji, hi.normVec_self]

/-- The projection identifies the *whole* fibre over a zero section point with projective
space. This also describes the empty fibre for an empty coordinate tuple. -/
def originFibre (x : 𝔸(ι; S).pt ℂ) (hx : ∀ i, ptCoord x i = 0) :
    q.An x ≃ₜ (PSpace ι).pt ℂ := by
  have : IsProper q := h.proper (fg_coordSpan S univ)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨proj_inj h x, proj_surj h x hx⟩)
    (h.originProjection.continuous_pt.comp continuous_subtype_val)

end Origin

section Centre

variable {p : Y ⟶ X} {I : X.IdealSheafData} {f : X ⟶ S}

omit [Finite ι] in
private theorem zero_coords (x : 𝔸(ι; S).pt ℂ) (hx : x.support ∈ (originIdeal S ι).support) :
    ∀ i, ptCoord x i = 0 := by
  have h := ((coordSpan S (univ : Set ι)).eval_ne_top_iff x).mpr hx
  rw [eval_coordSpan] at h
  intro i
  by_contra hn
  exact h (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨⟨i, trivial⟩, rfl⟩)
    (isUnit_iff_ne_zero.mpr hn))

private theorem open_pt {x : X.pt ℂ} {U : X.Opens} (hu : x.support ∈ U) :
    ∃ a : U.toScheme.pt ℂ, U.ι.pt a = x := by
  change x ∈ range U.ι.pt
  rw [Scheme.Hom.range_pt_support, Scheme.Opens.range_ι]
  exact hu

/-- Off the centre the isomorphism on the complementary open suffices. -/
theorem off_centre (h : I.IsBlowup p) (x : X.pt ℂ) (hx : x.support ∉ I.support) :
    Subsingleton (p.An x) := by
  let U : X.Opens := ⟨I.support.carrierᶜ, I.support.isClosed.isOpen_compl⟩
  have := h.isIso_restrict U (fun _ ha ↦ ha)
  obtain ⟨a, ha⟩ := open_pt (U := U) (x := x) hx
  let e := (isPullback_morphismRestrict p U).flip.anHomeomorph ha
  exact ⟨fun y z ↦ e.symm.injective (Subtype.ext ((p ∣_ U).pt_injective
    ((e.symm y).property.trans (e.symm z).property.symm)))⟩

/-- No assumption on the base or on global smoothness. The number of generators
is allowed to vary with the point and may even be zero. -/
theorem exceptional_fibre (h : I.IsBlowup p) (hs : f.SmoothIdeal I) (x : X.pt ℂ)
    (hx : x.support ∈ I.support) :
    ∃ (J : Type) (_ : Finite J), Nonempty (p.An x ≃ₜ (PSpace J).pt ℂ) := by
  obtain ⟨J, _, z, hc, he⟩ := hs.coord x.support hx
  replace he : I.stalk x.support =
      Ideal.span (range (z ∘ (Subtype.val : ↑(univ : Set J) → J))) := by
    simpa [range_comp] using he
  choose t ht et using fun j ↦ X.exists_regAt (z j)
  rw [← funext et] at hc he
  obtain ⟨U, hu, a, ha, _, _, hd⟩ :=
    hc.exists_affineSpace_ideal (C := univ) t ht (hs.fg.fgAt _) he
  obtain ⟨b, hb⟩ := open_pt (x := x) hu
  have hz : (a.pt b).support ∈ (originIdeal S J).support := by
    rw [Scheme.pt.support_pt]
    have hU : b.support ∈ (I.comap U.ι).support := by
      rw [support_comap]
      change U.ι b.support ∈ I.support
      rwa [← Scheme.pt.support_pt, hb]
    rw [hd, support_comap] at hU
    exact hU
  obtain ⟨T, q, hq⟩ := (originIdeal S J).exists_isBlowup
  have hr : ((originIdeal S J).comap a).IsBlowup (p ∣_ U) := hd ▸ h.restrict U
  have pb := hq.isPullback hr (hq.baseChangeMap_fac a hr)
  let e := (isPullback_morphismRestrict p U).flip.anHomeomorph hb
  exact ⟨J, inferInstance, ⟨(e.symm.trans (pb.anHomeomorph rfl)).trans
    (originFibre hq (a.pt b) (zero_coords _ hz))⟩⟩

/-- The nonempty qualifier matters for a centre containing an entire open component. -/
theorem simple_fibre (h : I.IsBlowup p) (hs : f.SmoothIdeal I) (x : X.pt ℂ)
    [Nonempty (p.An x)] : SimplyConnectedSpace (p.An x) ∧ LocallyPathConnectedSpace (p.An x) := by
  by_cases hx : x.support ∈ I.support
  · obtain ⟨J, _, ⟨e⟩⟩ := exceptional_fibre h hs x hx
    obtain ⟨i, _⟩ := PSpace.exists_inChart (e Classical.ofNonempty)
    have : Nonempty J := ⟨i⟩
    have := projective_simple (ι := J)
    have := proj_smooth (ι := J)
    have := smooth_lpc (prod.fst : Sp ℂ ⨯ PSpace J ⟶ Sp ℂ) (Sp.pt (RingHom.id ℂ))
    have := (Scheme.anFstHomeomorph (PSpace J) (Sp.pt (RingHom.id ℂ))).locallyPathConnectedSpace
    exact ⟨e.toHomotopyEquiv.simplyConnectedSpace, e.symm.locallyPathConnectedSpace⟩
  · have := off_centre h x hx
    exact ⟨inferInstance, inferInstance⟩

end Centre

section Geometry

/-- Algebraic models for a single contraction. Strata need not be open or disjoint;
`thicken` permits the inverse image of a stratum to be nonreduced. No topological
conditions on complex fibres enter this definition. -/
inductive Piece : {Y X : Scheme.{0}} → (Y ⟶ X) → Prop where
  | mono {Y X : Scheme.{0}} (p : Y ⟶ X) [Mono p] : Piece p
  | projective (X : Scheme.{0}) (J : Type) [Finite J] : Piece (prod.fst : X ⨯ PSpace J ⟶ X)
  | blowup {S X Y : Scheme.{0}} {p : Y ⟶ X} {f : X ⟶ S} {I : X.IdealSheafData}
      (h : I.IsBlowup p) (hs : f.SmoothIdeal I) : Piece p
  | change {Y X B E : Scheme.{0}} {p : Y ⟶ X} {r : E ⟶ B} {j : E ⟶ Y} {i : B ⟶ X}
      (sq : IsPullback j r p i) (h : Piece p) : Piece r
  | strata {Y X : Scheme.{0}} {p : Y ⟶ X} {A : Type} {B E : A → Scheme.{0}}
      (i : ∀ a, B a ⟶ X) [∀ a, SurjectiveOnStalks (i a)]
      (j : ∀ a, E a ⟶ Y) (r : ∀ a, E a ⟶ B a) (cover : ∀ x : X, ∃ a, x ∈ range (i a))
      (sq : ∀ a, IsPullback (j a) (r a) p (i a)) (h : ∀ a, Piece (r a)) : Piece p
  | thicken {Y X E : Scheme.{0}} {p : Y ⟶ X} (j : E ⟶ Y) [IsClosedImmersion j]
      [Surjective j] (h : Piece (j ≫ p)) : Piece p

variable {p : Y ⟶ X}

/-- All nonempty fibres of a single algebraic piece are simply connected. -/
theorem Piece.simple (hp : Piece p) (x : X.pt ℂ) [Nonempty (p.An x)] :
    SimplyConnectedSpace (p.An x) := by
  induction hp with
  | mono p =>
    have : Subsingleton (p.An x) :=
      ⟨fun y z ↦ Subtype.ext (p.pt_injective (y.property.trans z.property.symm))⟩
    infer_instance
  | projective X J =>
    let e := Scheme.anFstHomeomorph (PSpace J) x
    obtain ⟨i, _⟩ := PSpace.exists_inChart (e Classical.ofNonempty)
    have : Nonempty J := ⟨i⟩
    have := projective_simple (ι := J)
    exact e.toHomotopyEquiv.simplyConnectedSpace
  | blowup h hs => exact (simple_fibre h hs x).1
  | @change Y X B E p r j i sq _ ih =>
    let e := sq.anHomeomorph (y := x) rfl
    have : Nonempty (p.An (i.pt x)) := ⟨e Classical.ofNonempty⟩
    have := ih (i.pt x)
    exact e.toHomotopyEquiv.simplyConnectedSpace
  | @strata Y X p A B E i _ j r cover sq _ ih =>
    obtain ⟨a, ha⟩ := cover x.support
    have hx : x ∈ range (i a).pt := by rw [Scheme.Hom.range_pt_support]; exact ha
    obtain ⟨b, hb⟩ := hx
    let e := (sq a).anHomeomorph hb
    have : Nonempty ((r a).An b) := ⟨e.symm Classical.ofNonempty⟩
    have := ih a b
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace
  | @thicken Y X E p j _ _ _ ih =>
    have sur : Function.Surjective (j.an (π' := p) (s := x) rfl) :=
      fun y ↦ (j.mem_range_an rfl y).mpr (j.surjective _)
    let e := (isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨j.isEmbedding_an rfl, sur⟩).homeomorph
    have : Nonempty ((j ≫ p).An x) := ⟨e.symm Classical.ofNonempty⟩
    have := ih x
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace

/-- An actual exceptional replacement: the complement is unchanged and the inverse
image of the centre is, up to thickening, a product with projective space. This
criterion makes no smoothness assumption on the contracted space. -/
theorem Piece.replacement {B E : Scheme.{0}} {i : B ⟶ X} [IsClosedImmersion i]
    {j : E ⟶ Y} {r : E ⟶ B} (sq : IsPullback j r p i) (U : X.Opens) [IsIso (p ∣_ U)]
    (cov : ∀ x : X, x ∈ U ∨ x ∈ range i) (k : B ⨯ PSpace ι ⟶ E) [IsClosedImmersion k]
    [Surjective k] (w : k ≫ r = prod.fst) : Piece p := by
  let A : Bool → Scheme.{0} := fun b ↦ if b then B else U.toScheme
  let F : Bool → Scheme.{0} := fun b ↦ if b then E else (p ⁻¹ᵁ U).toScheme
  let u : ∀ b, A b ⟶ X := fun b ↦ by cases b; exact U.ι; exact i
  let v : ∀ b, F b ⟶ Y := fun b ↦ by cases b; exact (p ⁻¹ᵁ U).ι; exact j
  let q : ∀ b, F b ⟶ A b := fun b ↦ by cases b; exact p ∣_ U; exact r
  have : ∀ b, SurjectiveOnStalks (u b) := by
    intro b; cases b
    · exact inferInstanceAs (SurjectiveOnStalks U.ι)
    · exact inferInstanceAs (SurjectiveOnStalks i)
  refine .strata u v q ?_ ?_ ?_
  · intro x
    rcases cov x with h | h
    · exact ⟨false, (U.range_ι.symm ▸ h : x ∈ range U.ι)⟩
    · exact ⟨true, h⟩
  · intro b; cases b
    · exact (isPullback_morphismRestrict p U).flip
    · exact sq
  · intro b; cases b
    · exact .mono (p ∣_ U)
    · exact .thicken k (w.symm ▸ Piece.projective B ι : Piece (k ≫ r))

end Geometry

open private pointFibre overComplex from ResolutionLoops
open private smooth_charts from SixFibreStep

section Local

/-- Extend the projective-fibre local path connectivity argument to locally finite
type by working in an affine open on the complex scheme fibre. -/
theorem fibre_lpc (p : Y ⟶ X) [LocallyOfFiniteType p] (x : X.pt ℂ) :
    LocallyPathConnectedSpace (p.An x) := by
  let Z := pullback p x.hom
  let g : Z ⟶ Sp ℂ := pullback.snd p x.hom
  suffices LocallyPathConnectedSpace (g.An (Sp.pt (.id ℂ))) from
    (overComplex p x).locallyPathConnectedSpace
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro z V hv hz
  obtain ⟨U, hu, h, _⟩ := exists_isAffineOpen_mem_and_subset
    (show z.val.support ∈ (⊤ : Z.Opens) from trivial)
  have : IsAffine U := hu
  have : IsQuasiProjective (U.ι ≫ g) := IsQuasiProjective.of_affine _
  have := analytic_lpc (U.ι ≫ g) (Sp.pt (.id ℂ))
  let j := U.ι.an (π' := g) (s := Sp.pt (.id ℂ)) rfl
  have hj : IsOpenEmbedding j := U.ι.isOpenEmbedding_an rfl
  have hz' : z ∈ range j := by
    unfold j
    rw [U.ι.range_an_support, U.range_ι]
    exact h
  obtain ⟨a, rfl⟩ := hz'
  have ha : a ∈ j ⁻¹' V := hz
  have ht := pathComponentIn_mem_nhds ((hv.preimage hj.continuous).mem_nhds ha)
  apply Filter.mem_of_superset (hj.isOpenMap.image_mem_nhds ht)
  rintro _ ⟨b, ⟨γ, hγ⟩, rfl⟩
  exact ⟨γ.map hj.continuous, hγ⟩

end Local

section Tower

/-- Finite composites of proper, onto algebraic pieces. In particular, neither the
intermediate spaces nor the target are required to be smooth. -/
inductive Tower : {Y X : Scheme.{0}} → (Y ⟶ X) → Prop where
  | single {Y X : Scheme.{0}} {p : Y ⟶ X} [IsProper p] [Surjective p] (h : Piece p) : Tower p
  | append {Y Z X : Scheme.{0}} {r : Y ⟶ Z} {p : Z ⟶ X} [IsProper p] [Surjective p]
      (t : Tower r) (h : Piece p) : Tower (r ≫ p)

variable {Z : Scheme.{0}} {p : Y ⟶ X} {I : X.IdealSheafData} {f : X ⟶ S}

theorem Tower.proper (t : Tower p) : IsProper p := by
  induction t with
  | single => infer_instance
  | append _ _ ih => infer_instance

theorem Tower.surjective (t : Tower p) : Surjective p := by
  induction t with
  | single => infer_instance
  | append _ _ ih => infer_instance

/-- Concatenate two towers, independently of the bracketing of the composite. -/
theorem Tower.comp {r : Z ⟶ Y} (tr : Tower r) (tp : Tower p) : Tower (r ≫ p) := by
  induction tp generalizing Z with
  | single h => exact .append tr h
  | append _ h ih => rw [← Category.assoc]; exact .append (ih tr) h

/-- A smooth-centre blowup with dense complement is automatically a proper surjection.
In particular this excludes the empty-fibre phenomenon without a rank assumption. -/
theorem Tower.blowup (h : I.IsBlowup p) (hs : f.SmoothIdeal I)
    (hd : Dense (I.support.carrierᶜ : Set X)) : Tower p := by
  have := h.proper hs.fg
  let U : X.Opens := ⟨I.support.carrierᶜ, I.support.isClosed.isOpen_compl⟩
  have := h.isIso_restrict U (fun _ ha ↦ ha)
  have ran : I.support.carrierᶜ ⊆ range p := by
    intro x hx
    obtain ⟨y, hy⟩ := (p ∣_ U).surjective (⟨x, hx⟩ : U.toScheme)
    refine ⟨(p ⁻¹ᵁ U).ι y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← (isPullback_morphismRestrict p U).w,
      Scheme.Hom.comp_apply, hy]
    rfl
  have : Surjective p := ⟨fun x ↦ closure_minimal ran p.isClosedMap.isClosed_range (hd x)⟩
  exact .single (.blowup h hs)

end Tower

section Composition

/-- If the next fibre is simply connected, a loop in its inverse image dies after
the first map. Injectivity for that map kills the loop in the original ambient
space, not necessarily inside the composite fibre. -/
private theorem extend_loops {T A B : Type} [TopologicalSpace T] [TopologicalSpace A]
    [TopologicalSpace B] (g : C(T, A)) (f : C(A, B)) (hg : IsClosedMap g)
    (hc : ∀ a, _root_.IsConnected (g ⁻¹' {a}))
    (hi : ∀ y, Function.Injective (FundamentalGroup.map g y))
    (hs : ∀ b, SimplyConnectedSpace ↥(f ⁻¹' {b})) (b : B) :
    _root_.IsConnected (f.comp g ⁻¹' {b}) ∧ VanishingLoops (f.comp g ⁻¹' {b}) := by
  have := hs b
  let F := f ⁻¹' {b}
  have hF : _root_.IsConnected F := isConnected_iff_connectedSpace.mpr inferInstance
  have h := connected_resolution_preimage g F hg hF (fun a _ ↦ hc a)
  obtain ⟨y, hy⟩ := h.nonempty
  let a : ↥(g ⁻¹' F) := ⟨y, hy⟩
  refine ⟨h, a, fun γ ↦ ?_⟩
  let j : C(↥(g ⁻¹' F), T) := ⟨Subtype.val, continuous_subtype_val⟩
  let k : C(↥(g ⁻¹' F), F) := ⟨F.restrictPreimage g, g.continuous.restrictPreimage⟩
  let l : C(F, A) := ⟨Subtype.val, continuous_subtype_val⟩
  have he : γ.toPath.map k = .refl (k a) := Subsingleton.elim (FundamentalGroup.map k a γ) 1
  apply hi a.val
  rw [map_one]
  change (γ.toPath.map j).map g = .refl (g a.val)
  rw [← Path.Homotopic.Quotient.map_comp]
  change γ.toPath.map (l.comp k) = .refl (g a.val)
  rw [Path.Homotopic.Quotient.map_comp, he]
  rfl

end Composition

section Descent

variable {K : Type} [Field K] {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K} {p : Y ⟶ X}

private theorem piece_simple (h : Piece p) [IsProper p] [Surjective p] (w : p ≫ π = ρ)
    {s : (Sp K).pt ℂ} (x : π.An s) : SimplyConnectedSpace ↥(p.an w ⁻¹' {x}) := by
  obtain ⟨y, hy⟩ := p.ac_surjective x.val
  have : Nonempty (p.An x.val) := ⟨y, hy⟩
  have := h.simple x.val
  exact (pointFibre p w x).toHomotopyEquiv.simplyConnectedSpace

private theorem compare_of_loops [Smooth ρ] [IsSeparated ρ] [IsProper p] (w : p ≫ π = ρ)
    (s : (Sp K).pt ℂ) (h : ∀ x : π.An s, _root_.IsConnected (p.an w ⁻¹' {x}) ∧
      VanishingLoops (p.an w ⁻¹' {x})) :
    (∀ x : π.An s, _root_.IsConnected (p.an w ⁻¹' {x})) ∧
      ∀ y, Function.Injective (FundamentalGroup.map
        (⟨p.an w, p.continuous_an w⟩ : C(ρ.An s, π.An s)) y) := by
  have := smooth_lpc ρ s
  refine ⟨fun x ↦ (h x).1, FibreStep.injective_of_fibre_loops smooth_charts _
    (p.isProperMap_an w) ?_ (fun x ↦ (h x).1) (fun x ↦ (h x).2)⟩
  intro x
  have := fibre_lpc p x.val
  exact (pointFibre p w x).symm.locallyPathConnectedSpace

/-- At each stage descend endpoint coverings from the *same* smooth source. This
avoids both local cone hypotheses on singular intermediate spaces and any claim of
simple connectivity for the composite fibres. -/
theorem Tower.comparison [Smooth ρ] [IsSeparated ρ] (t : Tower p) (w : p ≫ π = ρ)
    (s : (Sp K).pt ℂ) :
    (∀ x : π.An s, _root_.IsConnected (p.an w ⁻¹' {x})) ∧
      ∀ y, Function.Injective (FundamentalGroup.map
        (⟨p.an w, p.continuous_an w⟩ : C(ρ.An s, π.An s)) y) := by
  induction t with
  | single h =>
    apply compare_of_loops w s
    intro x
    have := piece_simple h w x
    exact ⟨isConnected_iff_connectedSpace.mpr inferInstance, Classical.ofNonempty,
      fun γ ↦ by rw [Subsingleton.elim γ 1, map_one]⟩
  | @append Z X r p _ _ tr h ih =>
    have := tr.proper
    have wr : r ≫ p ≫ π = ρ := by rw [← Category.assoc, w]
    obtain ⟨hc, hi⟩ := ih wr
    let g : C(ρ.An s, (p ≫ π).An s) := ⟨r.an wr, r.continuous_an wr⟩
    let f : C((p ≫ π).An s, π.An s) := ⟨p.an rfl, p.continuous_an rfl⟩
    apply compare_of_loops w s
    intro x
    rw [r.an_comp wr p rfl]
    exact extend_loops g f (r.isProperMap_an wr).isClosedMap hc hi (piece_simple h rfl) x

open KltTopology Filter OAI.NumberTheory.Transcendence.MumfordTate.H
variable [Smooth ρ] [IsSeparated ρ] {s : (Sp K).pt ℂ}

/-- The comparison used by `klt_descent`, for any proposed open locus. -/
theorem Tower.exceptionalComparison (t : Tower p) (w : p ≫ π = ρ) {A : Scheme.{0}}
    (i : A ⟶ X) (s : (Sp K).pt ℂ) : ExceptionalComparison i w s := by
  have := t.proper
  obtain ⟨hc, hi⟩ := t.comparison w s
  intro x _
  obtain ⟨y, hy⟩ := (hc x).nonempty
  exact ⟨(FibreNerve.connected_fibre_iff p w x).mp (hc x), ⟨y, hy⟩, hi y⟩

/-- The entire kernel acts trivially, for every covering and every starting sheet. -/
theorem Tower.kernelFixes (t : Tower p) (w : p ≫ π = ρ) {E : Type*} [TopologicalSpace E]
    {q : E → ρ.An s} (hq : IsCoveringMap q) {y : ρ.An s} (d : ↥(q ⁻¹' {y})) :
    KernelFixes (⟨p.an w, p.continuous_an w⟩ : C(ρ.An s, π.An s)) hq d :=
  kernelFixes_of_injective _ _ _ ((t.comparison w s).2 y)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {period : π.An s → Set (Fil V)}

/-- Choose an actual horizontal flag germ on each component. Neither finiteness of
the period map nor finiteness of monodromy is needed for this conclusion. -/
theorem Tower.componentFixed (t : Tower p) (w : p ≫ π = ρ)
    (hl : LocalLifts M (period ∘ p.an w)) :
    ComponentFixed (⟨p.an w, p.continuous_an w⟩ : C(ρ.An s, π.An s)) hl.covering := by
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, hy⟩ := ((t.comparison w s).1 x).nonempty
  obtain ⟨j, hj, _⟩ := hl.patch y univ_mem
  let d : FlagGerm M (period ∘ p.an w) := sectionAt _ _ j 1 ⟨y, hj⟩
  exact ⟨y, congrArg ConnectedComponents.mk (show p.an w y = x from hy),
    ⟨d, rfl⟩, t.kernelFixes w hl.covering _⟩

/-- Single-step interface for smooth-centre blowups, with smoothness and separation
upstairs deduced rather than assumed. -/
theorem componentFixed_of_blowup [Smooth π] [IsSeparated π] {I : X.IdealSheafData}
    (h : I.IsBlowup p) (hs : π.SmoothIdeal I) (hd : Dense (I.support.carrierᶜ : Set X))
    (hl : LocalLifts M (period ∘ p.an (π' := π) rfl)) :
    ComponentFixed (⟨p.an rfl, p.continuous_an rfl⟩ : C((p ≫ π).An s, π.An s)) hl.covering := by
  have := h.proper hs.fg
  have := h.smooth hs
  exact (Tower.blowup h hs hd).componentFixed rfl hl

/-- Any specified initial branch descends, without requiring finite period fibres. -/
theorem Tower.pointed [CharZero K] [LocallyOfFiniteType π] (t : Tower p) (w : p ≫ π = ρ)
    (hl : LocalLifts M (period ∘ p.an w)) {x : π.An s} {N : Set (π.An s)} (hn : N ∈ 𝓝 x)
    (a : ↥(p.an w ⁻¹' {x})) (d : FlagGerm M (period ∘ p.an w)) (hd : d.base = a.val) :
    ∃ U : Set (π.An s), IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ ∃ B : π.An s → Flag M,
      HorizontalRepresentative period U B ∧
      ∀ (i : Patch M (period ∘ p.an w)) (g : Marking M), d ∈ sheet _ _ i g →
        B ∘ p.an w =ᶠ[𝓝 a.val] i.branch g := by
  have := t.proper
  have := t.surjective
  have := fibre_lpc p x.val
  have := (pointFibre p w x).symm.locallyPathConnectedSpace
  let f : C(ρ.An s, π.An s) := ⟨p.an w, p.continuous_an w⟩
  have fix := t.kernelFixes w hl.covering (y := a.val) ⟨d, hd⟩
  have loops := KernelFixes.fibre_range_le (f := f) (hq := hl.covering)
    (x := x) (a := a) (z := ⟨d, hd⟩) fix
  exact exists_pointed_lift_of_range_le w hl hn
    (fun b _ ↦ ((t.comparison w s).1 b).isPreconnected) a d hd loops

/-- Local finiteness only over represented flag orbits supplies the final discrete
fibre field. No isomorphism locus or resolution certificate is required. -/
theorem Tower.atlasLifts [CharZero K] [LocallyOfFiniteType π] (t : Tower p) (w : p ≫ π = ρ)
    (hl : LocalLifts M (period ∘ p.an w))
    (hf : ∀ x, ∃ N ∈ 𝓝 x, ∀ D : Flag M, (N ∩ period ⁻¹' {M.orbit D.fil}).Finite) :
    AtlasLifts M period := by
  have := t.proper
  have := t.surjective
  have : T1Space (π.An s) := by
    constructor
    intro x
    obtain ⟨y, rfl⟩ := (p.mem_range_an w x).mpr (p.surjective _)
    simpa only [image_singleton] using
      (p.isProperMap_an (s := s) w).isClosedMap _ (isClosed_singleton (x := y))
  intro x
  obtain ⟨N, hn, fin⟩ := hf x
  obtain ⟨y, hy⟩ := ((t.comparison w s).1 x).nonempty
  obtain ⟨j, hj, _⟩ := hl.patch y univ_mem
  let d : FlagGerm M (period ∘ p.an w) := sectionAt _ _ j 1 ⟨y, hj⟩
  obtain ⟨U, ho, hx, hu, B, hb, _⟩ := t.pointed w hl hn ⟨y, hy⟩ d rfl
  exact ⟨U, ho, hx, B, hb.descended fun D ↦ (fin D).subset (inter_subset_inter_left _ hu)⟩

end Descent

end Positive.TheoremSix.FibreModification

#print axioms Positive.TheoremSix.FibreModification.projective_simple
#print axioms Positive.TheoremSix.FibreModification.originFibre
#print axioms Positive.TheoremSix.FibreModification.off_centre
#print axioms Positive.TheoremSix.FibreModification.exceptional_fibre
#print axioms Positive.TheoremSix.FibreModification.simple_fibre
#print axioms Positive.TheoremSix.FibreModification.Piece
#print axioms Positive.TheoremSix.FibreModification.Piece.simple
#print axioms Positive.TheoremSix.FibreModification.Piece.replacement
#print axioms Positive.TheoremSix.FibreModification.fibre_lpc
#print axioms Positive.TheoremSix.FibreModification.Tower
#print axioms Positive.TheoremSix.FibreModification.Tower.proper
#print axioms Positive.TheoremSix.FibreModification.Tower.surjective
#print axioms Positive.TheoremSix.FibreModification.Tower.comp
#print axioms Positive.TheoremSix.FibreModification.Tower.blowup
#print axioms Positive.TheoremSix.FibreModification.Tower.comparison
#print axioms Positive.TheoremSix.FibreModification.Tower.exceptionalComparison
#print axioms Positive.TheoremSix.FibreModification.Tower.kernelFixes
#print axioms Positive.TheoremSix.FibreModification.Tower.componentFixed
#print axioms Positive.TheoremSix.FibreModification.componentFixed_of_blowup
#print axioms Positive.TheoremSix.FibreModification.Tower.pointed
#print axioms Positive.TheoremSix.FibreModification.Tower.atlasLifts
