import SixKltTransport

/-!
# §6.1. Connected fibres and descent on the original base

Normality is tested on ordinary algebraic local rings. Localize the *map of
points* to an affine open, without choosing a new resolution or assuming that
the whole base is affine. On the chart use the height-one slice theorem. The
proper map and the dense one-to-one locus then give connected fibres.

A single-valued continuation on a pointed component yields a common open
for all the germs on its whole inverse image. The descended flags on the
possibly singular base satisfy the lifting condition on all smooth tests.
Conversely a base lift kills the action on germs, not only on flag values.

The same connectedness argument on a relative normalization identifies
its branches with components of a composite fibre. For a finite étale
detector, a collision over both the resolution and the normalization is
then an exact obstruction. Its proper image gives a Zariski closed failure
locus. We do not assume or prove that this locus is empty for klt bases.
-/

noncomputable section
open Set Topology Filter AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm
open Positive.PathGeneration Positive.PathGeneration.LocalSystem
open Positive.ResolutionGerms Positive.ResolutionAnalytic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000

namespace Positive.TheoremSix.KltFibre
open KltGerm KltTransport
local notation "s₀" => Sp.pt (RingHom.id ℂ)

section Localization
variable {Y X U : Type} [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace U]

/-- A section chosen set-theoretically is continuous at each singleton fibre
of a closed map. No local triviality or section across the exceptional set. -/
private theorem inverse_at {f : Y → X} (hf : IsClosedMap f) (sur : Function.Surjective f)
    {R : Set X} (hinj : InjOn f (f ⁻¹' R)) (x : X) (hx : x ∈ R) :
    ∃ r : X → Y, ContinuousAt r x ∧ f ∘ r =ᶠ[𝓝 x] id := by
  let r := Function.surjInv sur
  have sec (b : X) : f (r b) = b := Function.surjInv_eq sur b
  refine ⟨r, tendsto_def.mpr ?_, Eventually.of_forall sec⟩
  intro S hS
  obtain ⟨V,hVS,hV,hxV⟩ := mem_nhds_iff.mp hS
  have sub : f ⁻¹' {x} ⊆ V := by
    intro y hy
    have eq : f y = x := hy
    have ey : y = r x := hinj (show f y ∈ R by rwa [eq])
      (show f (r x) ∈ R by rwa [sec]) (eq.trans (sec x).symm)
    rwa [ey]
  obtain ⟨B,hB,hxB,hBV⟩ := shrink_under_closed_map hf hV sub
  exact mem_of_superset (hB.mem_nhds hxB) fun z hz ↦ hVS (hBV (show f (r z) ∈ B by rwa [sec]))

/-- Work over an open embedded chart. Properness is restricted by base
change and density by openness; the restricted fibre maps onto the entire
original fibre, not just the part reached along a section. -/
private theorem connected_in_chart [T2Space Y] {f : Y → X} (hf : IsProperMap f)
    (sur : Function.Surjective f) {R : Set X} (ho : IsOpen R)
    (hinj : InjOn f (f ⁻¹' R)) (hd : Dense (f ⁻¹' R))
    {j : U → X} (hj : IsOpenEmbedding j) {m : ℕ} {e : U → Cn m}
    (he : Continuous e) (hr : ScalarRemovable e (j ⁻¹' R)) (x : U) :
    _root_.IsConnected (f ⁻¹' {j x}) := by
  let S := f ⁻¹' range j
  let u := hj.toIsEmbedding.toHomeomorph
  let q : S → U := u.symm ∘ (range j).restrictPreimage f
  have eq (y : S) : j (q y) = f y.val :=
    congrArg Subtype.val (u.apply_symm_apply ((range j).restrictPreimage f y))
  have hq : IsProperMap q := u.symm.isProperMap.comp (hf.restrictPreimage _)
  have sq : Function.Surjective q := u.symm.surjective.comp (sur.restrictPreimage _)
  have pre : q ⁻¹' (j ⁻¹' R) = (Subtype.val : S → Y) ⁻¹' (f ⁻¹' R) := by
    ext y
    change j (q y) ∈ R ↔ f y.val ∈ R
    rw [eq]
  have iq : InjOn q (q ⁻¹' (j ⁻¹' R)) := by
    rw [pre]
    intro a ha b hb hab
    exact Subtype.ext (hinj ha hb (by rw [← eq a,← eq b,hab]))
  have dq : Dense (q ⁻¹' (j ⁻¹' R)) := by
    rw [pre]
    exact hd.preimage (hj.isOpen_range.preimage hf.continuous).isOpenMap_subtype_val
  have con := connected_of_section hr he (ho.preimage hj.continuous) hq sq
    (inverse_at hq.isClosedMap sq iq) iq dq x
  have img : (Subtype.val : S → Y) '' (q ⁻¹' {x}) = f ⁻¹' {j x} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (eq z).symm.trans (congrArg j (show q z = x from hz))
    · intro hy
      let z : S := ⟨y,x,(show f y = j x from hy).symm⟩
      exact ⟨z,hj.injective ((eq z).trans hy),rfl⟩
  rw [← img]
  exact con.image _ continuous_subtype_val.continuousOn

end Localization

section Normal
open LocalAnalytic
variable {X U I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
  {i : I ⟶ X} [IsOpenImmersion i]

/-- Affine coordinates for a chart of a scheme, with no atlas presentation. -/
private theorem coordinates (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π] [IsAffine X] :
    ∃ (n : ℕ) (t : X ⟶ 𝔸(Fin n; Sp ℂ)),
      t ≫ (𝔸(Fin n; Sp ℂ) ↘ Sp ℂ) = π ∧ IsClosedImmersion t := by
  obtain ⟨σ,_,t,ht,_⟩ := exists_isClosedImmersion_affineSpace π
  let b := Finite.equivFin σ
  let a := AffineSpace.reindex b.symm (Sp ℂ)
  let c := AffineSpace.reindex b (Sp ℂ)
  have : IsIso a := by
    refine ⟨c,?_,?_⟩ <;> apply AffineSpace.hom_ext <;> simp [a,c]
  exact ⟨_,t ≫ a,by rw [Category.assoc,AffineSpace.reindex_over,ht],inferInstance⟩

private theorem removal [IsAffine X] (hi : Smooth (i ≫ π)) (hd : DenseRange i)
    (hn : nnNormal X) : ∃ (m : ℕ) (e : π.An s₀ → Cn m),
      Continuous e ∧ ScalarRemovable e (locus i π s₀) := by
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨m,t,ht,_⟩ := coordinates π
  have sm : Smooth (π.smoothLocus.ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  have hr := (scalar_iff_divisor t ht hn).mpr fun x _ ↦
    divisor_of_sliceFaithful hn (SliceEvaluation.sliceFaithful x)
  obtain ⟨he,hr'⟩ := removable_of_smoothLocus hi hd (affine_ambient sm t ht) hr
  exact ⟨m,_,he.embed.continuous,hr'⟩

/-- An individual normal affine neighbourhood of the centre suffices. The
map need not be algebraic: only properness and the dense one-to-one locus
upstairs are needed in addition to the algebraic data downstairs. -/
theorem connected_over_chart {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (hi : Smooth (i ≫ π)) (hd : DenseRange i) {f : Y → π.An s₀}
    (hf : IsProperMap f) (sur : Function.Surjective f)
    (inj : InjOn f (f ⁻¹' locus i π s₀)) (dense : Dense (f ⁻¹' locus i π s₀))
    [IsAffine U] (j : U ⟶ X) [IsOpenImmersion j] (hn : nnNormal U)
    (x : π.An s₀) (hx : x.val.support ∈ range j) :
    _root_.IsConnected (f ⁻¹' {x}) := by
  have ds : DenseRange (pullback.snd i j) := by
    rw [DenseRange,IsOpenImmersion.range_pullbackSnd]
    exact (show Dense (range i) from hd).preimage j.isOpenMap
  have sm : Smooth (pullback.snd i j ≫ j ≫ π) := by
    rw [← Category.assoc,← pullback.condition,Category.assoc]
    infer_instance
  obtain ⟨m,e,he,hr⟩ := removal sm ds hn
  let J := j.an (π' := π) (s := s₀) rfl
  have eq : locus (pullback.snd i j) (j ≫ π) s₀ = J ⁻¹' locus i π s₀ := by
    ext z
    change z.val.support ∈ range (pullback.snd i j) ↔ (j.pt z.val).support ∈ range i
    rw [IsOpenImmersion.range_pullbackSnd,Scheme.pt.support_pt]
    rfl
  rw [eq] at hr
  obtain ⟨z,rfl⟩ := (j.mem_range_an (π := π) rfl x).mpr hx
  exact connected_in_chart hf sur (i.isOpenEmbedding.isOpen_range.preimage
    (π.anSupport s₀).continuous) inj dense (j.isOpenEmbedding_an rfl) he hr z

variable {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- All analytic fibres of the given resolution over a normal locally
finite type complex scheme are connected. In particular no global immersion,
separation of the base, or normality of completions is an input. -/
theorem connected_of_normal (hp : P.Resolves i π p) (hd : DenseRange i)
    (hn : nnNormal X) (x : π.An s₀) : _root_.IsConnected (p.an hp.over ⁻¹' {x}) := by
  have := IsQuasiProjective.isSeparated P.π
  have sm : Smooth (i ≫ π) := by rw [← P.over]; infer_instance
  obtain ⟨_,_,hf,sur,inj,dense⟩ := analytic_resolution hp s₀ hd
  let a := X.affineCover.idx x.val.support
  let j := X.affineCover.f a
  exact connected_over_chart sm hd hf sur inj dense j (Active.nnNormal_of_open j hn)
    x (X.affineCover.covers x.val.support)

/-- The same conclusion for the scheme fibre over each complex point. -/
theorem scheme_connected_of_normal (hp : P.Resolves i π p) (hd : DenseRange i)
    (hn : nnNormal X) (x : π.An s₀) : ConnectedSpace ↥(pullback p x.val.hom) := by
  have := hp.projective
  have := IsProjective.isProper p
  exact (FibreNerve.connected_fibre_iff p hp.over x).mp (connected_of_normal hp hd hn x)

end Normal

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} {period : π.An s₀ → Set (Fil V)}
    {U W : Set (π.An s₀)} {x : π.An s₀} {B C : π.An s₀ → Flag M}

/-- Intrinsic to the original base. The values are actual positive flags;
no resolution, discreteness condition, or choice of local marking is input. -/
structure BaseLift (period : π.An s₀ → Set (Fil V)) (U : Set (π.An s₀))
    (B : π.An s₀ → Flag M) : Prop where
  projects : ∀ b ∈ U, M.orbit (B b).fil = period b
  continuousOn : ContinuousOn B U
  holomorphic : ResolutionTest.PlotHolomorphic B U
  lifts : ∀ {m : ℕ} (φ : Cn m → π.An s₀) (a : Cn m), HolAt φ a → φ a ∈ U →
    M.Lifts (period ∘ φ) (fun z ↦ (B (φ z)).fil) a

/-- Existence of a lift as a germ on the possibly singular base. -/
def HasLocalLift (M : Model V) (period : π.An s₀ → Set (Fil V)) (x : π.An s₀) : Prop :=
  ∃ U : Set (π.An s₀), IsOpen U ∧ x ∈ U ∧ ∃ B : π.An s₀ → Flag M, BaseLift period U B

open private move_one from SixKltGerm
open private Patch.horizontal_branch Patch.branch_orbit from ResolutionGerms

section Germs
variable {R : Scheme.{0}} {ρ : R ⟶ Sp ℂ} {F : ρ.An s₀ → Set (Fil V)}
    {y : ρ.An s₀} {L G : ρ.An s₀ → Flag M} {d : Sheets M F y}

/-- Equality with an ambient germ, not just equality of values at its centre. -/
def Matches (d : Sheets M F y) (L : ρ.An s₀ → Flag M) : Prop :=
  ∀ (k : Patch M F) (g : Marking M), d.val ∈ sheet _ _ k g → L =ᶠ[𝓝 y] k.branch g

omit [FiniteDimensional ℂ V] in
private theorem matches_sheet (k : Patch M F) (g : Marking M)
    (hd : d.val ∈ sheet _ _ k g) (he : L =ᶠ[𝓝 y] k.branch g) : Matches d L := by
  intro j b hj
  have eq : k.branch g =ᶠ[𝓝 d.val.base] j.branch b := Germ.coe_eq.mp (hd.2.symm.trans hj.2)
  rw [show d.val.base = y from d.property] at eq
  exact he.trans eq

omit [FiniteDimensional ℂ V] in
theorem Matches.eventuallyEq (hl : Matches d L) (hg : Matches d G) : L =ᶠ[𝓝 y] G := by
  obtain ⟨j,g,hj,he⟩ := d.val.represented
  exact (hl j g ⟨hj,he⟩).trans (hg j g ⟨hj,he⟩).symm

omit [FiniteDimensional ℂ V] in
/-- A value at a flag with isotropy need not determine the germ, but a
function on a neighbourhood really does. -/
theorem Matches.unique {d' : Sheets M F y} (hl : Matches d L) (hl' : Matches d' L) : d = d' := by
  obtain ⟨j,g,hj,he⟩ := d.val.represented
  obtain ⟨k,b,hk,hb⟩ := d'.val.represented
  have eq := (hl' k b ⟨hk,hb⟩).symm.trans (hl j g ⟨hj,he⟩)
  rw [← show d'.val.base = y from d'.property] at eq
  have base : d.val.base = d'.val.base := d.property.trans d'.property.symm
  apply Subtype.ext
  exact sheet_inj j g ⟨hj,he⟩ ⟨base ▸ hj,hb.trans (Germ.coe_eq.mpr eq)⟩ base

/-- All ambient sheets at *any* point of a single connected lifting patch
are represented by translates on that very patch. No freeness is used. -/
private theorem patch_full (h : LocalLifts M F) (j : Patch M F) (hy : y ∈ j.domain)
    (d : Sheets M F y) : ∃ g : Marking M, d.val ∈ sheet _ _ j g := by
  obtain ⟨k,b,hk,hb⟩ := d.val.represented
  have base : d.val.base = y := d.property
  obtain ⟨t,ht,sub⟩ := h.patch y ((k.isOpen.inter j.isOpen).mem_nhds ⟨base ▸ hk,hy⟩)
  obtain ⟨g,he⟩ := overlap (F := k.branch b) (G := j.flags) t.isOpen t.connected
    (fun z hz ↦ Patch.horizontal_branch k b z (sub hz).1)
    (fun z hz ↦ j.horizontal z (sub hz).2)
    (fun z hz ↦ (Patch.branch_orbit k b z (sub hz).1).trans (j.projects z (sub hz).2).symm)
  refine ⟨g,base.symm ▸ hy,hb.trans (Germ.coe_eq.mpr ?_)⟩
  rw [base]
  exact (t.isOpen.eventually_mem ht).mono fun z hz ↦ he hz

/-- A section over the fibre itself kills the full image: the chosen sheet
is fixed, so the entire permutation is trivial by transitivity of markings. -/
private theorem trivial_of_patch (h : LocalLifts M F) (j : Patch M F)
    {S : Set (ρ.An s₀)} (sub : S ⊆ j.domain) (a : S) : ∀ k : germImage h S a, k = 1 := by
  let u : C(S,ρ.An s₀) := ⟨Subtype.val,continuous_subtype_val⟩
  let t : S → j.domain := fun z ↦ ⟨z.val,sub z.property⟩
  have ct : Continuous t := continuous_subtype_val.subtype_mk _
  let A : S → FlagGerm M F := sectionAt _ _ j 1 ∘ t
  have ca : Continuous A := (continuous_def.mpr (fun _ ho ↦
    Q478.Res.LiftGerm.open_iff.mp ho j 1)).comp ct
  have base (z : S) : (A z).base = u z := rfl
  rintro ⟨_,γ,rfl⟩
  exact image_ext ⟨A a,base a⟩ (Covering.monodromy_lift h.covering u A ca base γ.toPath)

end Germs

section Descent
variable {R : Scheme.{0}} {ρ : R ⟶ Sp ℂ} {p : R ⟶ X}

/-- Pull back an intrinsic lift along any smooth-source model, using the
actual holomorphic tests in the definition, not a choice of branch upstairs. -/
theorem BaseLift.pull [Smooth ρ] (hb : BaseLift period U B) (w : p ≫ π = ρ) :
    HorizontalInCharts (B ∘ p.an w) (p.an w ⁻¹' U) := by
  intro z hz
  obtain ⟨c,hc⟩ := (ρ.smoothAt z.val.support).hasDim_an (x := z)
  have reg : HolAt (p.an w ∘ c.symm) (c z) :=
    (p.regAt_an w _).comp (c.symm_regAt (c.map_source hc))
  have hm : (p.an w ∘ c.symm) (c z) ∈ U := by rw [Function.comp_apply,c.left_inv hc]; exact hz
  exact ⟨_,c,hc,(hb.lifts _ _ reg hm).self_of_nhds.2.1⟩

/-- Descend the actual flags of a whole patch. For every point of the
neighbourhood the *entire* image of its fibre lies in the countable orbit.
Proper descent gives continuity and horizontality on all smooth tests. -/
private theorem descend_patch [LocallyOfFiniteType π] [IsProper p] [Surjective p]
    (w : p ≫ π = ρ) (ho : IsOpen U)
    (hc : ∀ z ∈ U, _root_.IsConnected (p.an w ⁻¹' {z}))
    (j : Patch M (period ∘ p.an w)) (sub : p.an w ⁻¹' U ⊆ j.domain) (g : Marking M) :
    ∃ B : π.An s₀ → Flag M, BaseLift period U B ∧
      EqOn (B ∘ p.an w) (j.branch g) (p.an w ⁻¹' U) := by
  have count (b : π.An s₀) (hb : b ∈ U) : (j.branch g '' (p.an w ⁻¹' {b})).Countable := by
    apply (countable_orbit_fibre M (period b)).mono
    rintro _ ⟨z,hz,rfl⟩
    have mem := preimage_mono (singleton_subset_iff.mpr hb) hz
    exact (Patch.branch_orbit j g z (sub mem)).trans (congrArg period hz)
  obtain ⟨B,eq,cont,hol,hor,_⟩ := exists_horizontal_descent w ho (G := j.branch g)
    (fun z hz ↦ Patch.horizontal_branch j g z (sub hz)) (fun z hz ↦ (hc z hz).isPreconnected) count
  have proj (b : π.An s₀) (hb : b ∈ U) : M.orbit (B b).fil = period b := by
    obtain ⟨y,rfl⟩ := (hc b hb).nonempty
    have hy : y ∈ p.an w ⁻¹' U := hb
    rw [← Function.comp_apply (f := B) (g := p.an w),eq hy]
    exact Patch.branch_orbit j g _ (sub hy)
  refine ⟨B,⟨proj,cont,hol,?_⟩,eq⟩
  intro m φ a hφ ha
  filter_upwards [hφ.eventually,hφ.continuousAt.eventually (ho.eventually_mem ha)] with z hz hu
  exact ⟨(B (φ z)).pos,hor φ z hz hu,(proj _ hu).symm⟩

end Descent

section Resolution
variable [LocallyOfFiniteType π] {i : I ⟶ X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- Equality as germs after pullback at *one* point forces equality on
the whole connected open overlap downstairs. -/
theorem BaseLift.eqOn_of_pull (hp : P.Resolves i π p) (hd : DenseRange i)
    (hn : nnNormal X) (hb : BaseLift period U B) (hc : BaseLift period W C)
    {D : Set (π.An s₀)} (ho : IsOpen D) (hD : _root_.IsConnected D) (sub : D ⊆ U ∩ W)
    {y : P.π.An s₀} (hy : p.an hp.over y ∈ D)
    (he : B ∘ p.an hp.over =ᶠ[𝓝 y] C ∘ p.an hp.over) : EqOn B C D := by
  let f := p.an (s := s₀) hp.over
  obtain ⟨_,_,proper,sur,_⟩ := analytic_resolution hp s₀ hd
  have con := connected_resolution_preimage f D proper.isClosedMap hD
    (fun z _ ↦ connected_of_normal hp hd hn z)
  have eq := horizontal_eqOn (ho.preimage proper.continuous) con.isPreconnected
    (F := B ∘ f) (G := C ∘ f) (fun z hz ↦ hb.pull hp.over z (sub hz).1)
    (fun z hz ↦ hc.pull hp.over z (sub hz).2) hy he
  intro z hz
  obtain ⟨a,rfl⟩ := sur z
  exact eq hz

/-- Different base lifts, possibly obtained from different centres, differ
by a single marking on each connected open overlap. The marking itself
need not be unique. -/
theorem BaseLift.transition (hp : P.Resolves i π p) (hd : DenseRange i)
    (hn : nnNormal X) (hb : BaseLift period U B) (hc : BaseLift period W C)
    {D : Set (π.An s₀)} (ho : IsOpen D) (hD : _root_.IsConnected D) (sub : D ⊆ U ∩ W) :
    ∃ g : Marking M, EqOn B (fun z ↦ move g (C z)) D := by
  let f := p.an (s := s₀) hp.over
  obtain ⟨_,_,proper,sur,_⟩ := analytic_resolution hp s₀ hd
  have con := connected_resolution_preimage f D proper.isClosedMap hD
    (fun z _ ↦ connected_of_normal hp hd hn z)
  obtain ⟨g,eq⟩ := overlap (ho.preimage proper.continuous) con
    (F := B ∘ f) (G := C ∘ f) (fun z hz ↦ hb.pull hp.over z (sub hz).1)
    (fun z hz ↦ hc.pull hp.over z (sub hz).2)
    (fun z hz ↦ (hb.projects _ (sub hz).1).trans (hc.projects _ (sub hz).2).symm)
  refine ⟨g,?_⟩
  intro z hz
  obtain ⟨a,rfl⟩ := sur z
  exact eq hz

omit [LocallyOfFiniteType π] [IsOpenImmersion i] in
/-- Every base lift determines one ambient germ at every point above the
open, even over the exceptional locus. -/
theorem BaseLift.unique_sheet (hp : P.Resolves i π p) (hb : BaseLift period U B)
    (ho : IsOpen U) (y : P.π.An s₀) (hy : p.an hp.over y ∈ U) :
    ∃! d : Sheets M (period ∘ p.an hp.over) y, Matches d (B ∘ p.an hp.over) := by
  let f := p.an (s := s₀) hp.over
  let := smooth_lpc P.π s₀
  let T := connectedComponentIn (f ⁻¹' U) y
  have ot : IsOpen T := (ho.preimage (p.continuous_an hp.over)).connectedComponentIn
  have sub : T ⊆ f ⁻¹' U := connectedComponentIn_subset _ _
  let j : Patch M (period ∘ f) := ⟨T,B ∘ f,ot,isConnected_connectedComponentIn_iff.mpr hy,
    fun z hz ↦ hb.pull hp.over z (sub hz),fun z hz ↦ hb.projects _ (sub hz)⟩
  have yt : y ∈ T := mem_connectedComponentIn hy
  let d : Sheets M (period ∘ f) y := ⟨sectionAt _ _ j 1 ⟨y,yt⟩,rfl⟩
  have hm : Matches d (B ∘ f) := matches_sheet j 1 ⟨yt,rfl⟩
    (Eventually.of_forall fun z ↦ (move_one (B (f z))).symm)
  exact ⟨d,hm,fun _ h' ↦ h'.unique hm⟩

/-- The continuity and smooth tests are intrinsic. Consequently a single
original lift on a neighbourhood annihilates the whole germ obstruction
on the given fibre, not merely its action on flag values. -/
theorem trivial_of_localLift (hp : P.Resolves i π p) (hd : DenseRange i)
    (hn : nnNormal X) (h : LocalLifts M (period ∘ p.an hp.over))
    (a : ↥(p.an hp.over ⁻¹' {x})) (hl : HasLocalLift M period x) :
    ∀ k : germImage h (p.an hp.over ⁻¹' {x}) a, k = 1 := by
  obtain ⟨D,ho,hx,B,hb⟩ := hl
  let f := p.an (s := s₀) hp.over
  let := smooth_lpc P.π s₀
  let T := connectedComponentIn (f ⁻¹' D) a.val
  have ot : IsOpen T := (ho.preimage (p.continuous_an hp.over)).connectedComponentIn
  have sub : T ⊆ f ⁻¹' D := connectedComponentIn_subset _ _
  have small : f ⁻¹' {x} ⊆ f ⁻¹' D := preimage_mono (singleton_subset_iff.mpr hx)
  let j : Patch M (period ∘ f) := ⟨T,B ∘ f,ot,
    isConnected_connectedComponentIn_iff.mpr (small a.property),
    fun z hz ↦ hb.pull hp.over z (sub hz),fun z hz ↦ hb.projects _ (sub hz)⟩
  exact trivial_of_patch h j ((connected_of_normal hp hd hn x).isPreconnected.subset_connectedComponentIn
    a.property small) a

/-- A common arbitrarily small neighbourhood for **all** starting germs at
**all** points of its full inverse image. Each germ determines an actual
base lift uniquely on the entire neighbourhood. Neither finite period
fibres nor a global kernel comparison is needed. -/
theorem uniform_descent (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (a : ↥(p.an hp.over ⁻¹' {x}))
    (sv : SingleValued M (p.an hp.over) period x a) {N : Set (π.An s₀)} (hN : N ∈ 𝓝 x) :
    ∃ U : Set (π.An s₀), IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ IsPathConnected U ∧
      IsPathConnected (p.an hp.over ⁻¹' U) ∧
      ∀ y ∈ p.an hp.over ⁻¹' U, ∀ d : Sheets M (period ∘ p.an hp.over) y,
        ∃ B : π.An s₀ → Flag M, BaseLift period U B ∧ Matches d (B ∘ p.an hp.over) ∧
          ∀ C : π.An s₀ → Flag M, BaseLift period U C → Matches d (C ∘ p.an hp.over) →
            EqOn C B U := by
  have := hp.projective
  have := IsProjective.isProper p
  have := surjective_of_resolves hp hd
  let := smooth_lpc P.π s₀
  let f := p.an (s := s₀) hp.over
  have hc := connected_of_normal hp hd hn
  obtain ⟨_,_,proper,sur,_⟩ := analytic_resolution hp s₀ hd
  let : LocallyPathConnectedSpace (π.An s₀) :=
    (proper.isClosedMap.isQuotientMap proper.continuous sur).locallyPathConnectedSpace
  obtain ⟨D,hD,hx,all⟩ := sv
  let U := connectedComponentIn (D ∩ interior N) x
  have ho : IsOpen U := (hD.inter isOpen_interior).connectedComponentIn
  have xu : x ∈ U := mem_connectedComponentIn ⟨hx,mem_interior_iff_mem_nhds.mpr hN⟩
  have sub : U ⊆ D ∩ interior N := connectedComponentIn_subset _ _
  have cu : _root_.IsConnected U := ⟨⟨x,xu⟩,isPreconnected_connectedComponentIn⟩
  have ct := connected_resolution_preimage f U proper.isClosedMap cu (fun z _ ↦ hc z)
  have ot : IsOpen (f ⁻¹' U) := ho.preimage proper.continuous
  have au : a.val ∈ f ⁻¹' U := preimage_mono (singleton_subset_iff.mpr xu) a.property
  obtain ⟨k,hk,_⟩ := h.patch a.val univ_mem
  let d₀ : Sheets M (period ∘ f) a.val := ⟨sectionAt _ _ k 1 ⟨a.val,hk⟩,rfl⟩
  have real := (all U (sub.trans inter_subset_left) ho xu).2.1 d₀
  rw [ct.isPreconnected.connectedComponentIn au] at real
  obtain ⟨L,hL,proj,_⟩ := real
  let j : Patch M (period ∘ f) := ⟨f ⁻¹' U,L,ot,ct,hL,proj⟩
  refine ⟨U,ho,xu,sub.trans (inter_subset_right.trans interior_subset),
    ho.isConnected_iff_isPathConnected.mp cu,ot.isConnected_iff_isPathConnected.mp ct,?_⟩
  intro y hy d
  obtain ⟨g,hg⟩ := patch_full h j hy d
  obtain ⟨B,hb,eq⟩ := descend_patch hp.over ho (fun z _ ↦ hc z) j (Subset.refl _) g
  have matchB : Matches d (B ∘ f) := matches_sheet j g hg
    ((ot.eventually_mem hy).mono fun _ hz ↦ eq hz)
  refine ⟨B,hb,matchB,?_⟩
  intro C hC matchC
  exact BaseLift.eqOn_of_pull hp hd hn hC hb ho cu (subset_inter (Subset.refl _) (Subset.refl _))
    hy (matchC.eventuallyEq matchB)

/-- Exact local criterion on the original base. No choice of a point on
its resolution fibre affects the answer. -/
theorem singleValued_iff_localLift (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (a : ↥(p.an hp.over ⁻¹' {x})) :
    SingleValued M (p.an hp.over) period x a ↔ HasLocalLift M period x := by
  refine ⟨fun sv ↦ ?_,fun hl ↦ (singleValued_iff hp h x a).mpr (trivial_of_localLift hp hd hn h a hl)⟩
  obtain ⟨D,ho,hx,_,_,_,all⟩ := uniform_descent hp hd hn h a sv univ_mem
  obtain ⟨j,hj,_⟩ := h.patch a.val univ_mem
  obtain ⟨B,hb,_⟩ := all a.val (preimage_mono (singleton_subset_iff.mpr hx) a.property)
    ⟨sectionAt _ _ j 1 ⟨a.val,hj⟩,rfl⟩
  exact ⟨D,ho,hx,B,hb⟩

end Resolution

section Branches
open Q478.Cover KltTopology KltLocalFixed
open private normalization_generic same_branch from SixKltGerm
variable [LocallyOfFiniteType π] {i : I ⟶ X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- The map to the relative normalization of a finite étale cover of the
resolution has connected fibres. The cover need not be surjective, and
this statement does not even require normality of the original base. -/
theorem normalization_connected (hp : P.Resolves i π p) (hd : DenseRange i)
    {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] {ρ : A ⟶ Sp ℂ} (w : e ≫ P.π = ρ) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let g := e ≫ p
    let wu : g.toNormalization ≫ g.fromNormalization ≫ π = ρ := by
      rw [g.toNormalization_fromNormalization_assoc]; unfold g; rw [Category.assoc,hp.over,w]
    ∀ t : (g.fromNormalization ≫ π).An s₀, _root_.IsConnected (g.toNormalization.an wu ⁻¹' {t}) := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  have : IsSeparated ρ := by rw [← w]; infer_instance
  intro g wu t
  let r := g.fromNormalization
  let u := g.toNormalization
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite r := Positive.Whole.nf_fromNormalization g π
  have : IsProper (u ≫ r) := by rw [g.toNormalization_fromNormalization]; infer_instance
  have := IsProper.of_comp u r
  have sq := (IsPullback.of_hasPullback e P.j).paste_vert hp.isPullback
  have : IsFinite (pullback.snd g i) := by
    unfold g; rw [← sq.isoPullback_inv_snd]; infer_instance
  have : Etale (pullback.snd g i) := by
    unfold g; rw [← sq.isoPullback_inv_snd]; infer_instance
  have : Etale (pullback.snd r i) := by
    rwa [← MorphismProperty.cancel_left_of_respectsIso (P := @Etale) (g.normalizationPullback i),
      g.normalizationPullback_snd, ← MorphismProperty.cancel_left_of_respectsIso (P := @Etale)
        (pullback.snd g i).toNormalization, Scheme.Hom.toNormalization_fromNormalization]
  let j := pullback.fst r i
  have sm : Smooth (j ≫ r ≫ π) := by
    have : Smooth (i ≫ π) := by rw [← P.over]; infer_instance
    unfold j; rw [← Category.assoc,pullback.condition,Category.assoc]; infer_instance
  have dr : DenseRange j := by
    rw [DenseRange,IsOpenImmersion.range_pullbackFst]
    have d := (show Dense (range P.j) from P.dense).preimage e.isOpenMap
    refine (u.surjective.denseRange.dense_image u.continuous d).mono ?_
    rintro _ ⟨a,ha,rfl⟩
    change r (u a) ∈ range i
    rw [← Scheme.Hom.comp_apply,g.toNormalization_fromNormalization]
    change e a ∈ p ⁻¹' range i
    rwa [hp.preimage]
  have eq : u.an wu ⁻¹' locus j (r ≫ π) s₀ = e.an w ⁻¹' (p.an hp.over ⁻¹' locus i π s₀) := by
    ext z
    change (u.pt z.val).support ∈ range j ↔ ((e ≫ p).pt z.val).support ∈ range i
    rw [IsOpenImmersion.range_pullbackFst,Scheme.pt.support_pt]
    change r (u z.val.support) ∈ range i ↔ (g.pt z.val).support ∈ range i
    rw [← Scheme.Hom.comp_apply,g.toNormalization_fromNormalization,Scheme.pt.support_pt]
  have inj : InjOn (u.an wu) (u.an wu ⁻¹' locus j (r ≫ π) s₀) := by
    rw [eq]
    exact fun _ ha _ _ he ↦ Subtype.ext (normalization_generic hp e ha (congrArg Subtype.val he))
  have dense : Dense (u.an wu ⁻¹' locus j (r ≫ π) s₀) := by
    rw [eq]
    exact (analytic_resolution hp s₀ hd).2.2.2.2.2.preimage (e.isOpenMap_an w)
  have sur : Function.Surjective (u.an (s := s₀) wu) := fun b ↦
    (u.mem_range_an wu b).mpr (u.surjective _)
  let k := g.normalization.affineCover.f (g.normalization.affineCover.idx t.val.support)
  exact connected_over_chart sm dr (u.isProperMap_an wu) sur inj dense k
    (Active.nnNormal_of_open k (normal_of_proper_smooth π g)) t
    (g.normalization.affineCover.covers t.val.support)

open private locallyPathConnected_total from PathStabilizer

/-- For any finite étale cover upstairs, equality of algebraic branches
is exactly path connectivity *inside the fibre of the composite*. -/
theorem joined_iff_same_branch (hp : P.Resolves i π p) (hd : DenseRange i)
    {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] {ρ : A ⟶ Sp ℂ} (w : e ≫ P.π = ρ)
    (x : π.An s₀) (z z' : ↥(e.an w ⁻¹' (p.an hp.over ⁻¹' {x}))) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    Joined z z' ↔ (e ≫ p).toNormalization.pt z.val.val = (e ≫ p).toNormalization.pt z'.val.val := by
  have := hp.projective
  have := IsProjective.isProper p
  let g := e ≫ p
  let r := g.fromNormalization
  let u := g.toNormalization
  have wu : u ≫ r ≫ π = ρ := by
    rw [g.toNormalization_fromNormalization_assoc]; unfold g; rw [Category.assoc,hp.over,w]
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite r := Positive.Whole.nf_fromNormalization g π
  let S := p.an hp.over ⁻¹' {x}
  let T := e.an w ⁻¹' S
  have fib (a : T) : (u ≫ r).pt a.val.val = x.val := by
    rw [g.toNormalization_fromNormalization]
    exact congrArg Subtype.val (show p.an hp.over (e.an w a.val) = x from a.property)
  refine ⟨same_branch x u r (fun a : T ↦ a.val.val)
    (continuous_subtype_val.comp continuous_subtype_val) fib,?_⟩
  intro eq
  have : LocallyPathConnectedSpace S := resolution_fibre_lpc p hp.over x
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  have : IsSFT ρ := by rw [← w]; exact ⟨⟩
  let b : (⟨A,ρ⟩ : SchFT ℂ) ⟶ (⟨P.Y,P.π⟩ : SchFT ℂ) := ⟨e,w⟩
  have : LocallyPathConnectedSpace T := locallyPathConnected_total
    (b.finCovering_pt.covering.restrictPreimage S)
  let t := u.an (s := s₀) wu z.val
  let F := u.an wu ⁻¹' {t}
  have sub : F ⊆ T := by
    intro a ha
    have b : u.pt a.val = u.pt z.val.val := congrArg Subtype.val (show u.an wu a = t from ha)
    have f : g.pt a.val = x.val := by
      rw [← g.toNormalization_fromNormalization,Scheme.pt.pt_comp,b,← Scheme.pt.pt_comp]
      exact fib z
    exact Subtype.ext f
  have : ConnectedSpace F := isConnected_iff_connectedSpace.mp (normalization_connected hp hd e w t)
  have con := isPreconnected_range (continuous_inclusion sub)
  have az : z ∈ range (inclusion sub) := ⟨⟨z.val,rfl⟩,rfl⟩
  have bz : z' ∈ range (inclusion sub) := ⟨⟨z'.val,Subtype.ext eq.symm⟩,rfl⟩
  exact (connectedComponent_eq_iff_joined _ _).mp
    (connectedComponent_eq (con.subset_connectedComponent az bz))

omit [LocallyOfFiniteType π] [IsOpenImmersion i] in
private theorem evaluation_injective {A Y : Scheme.{0}} (e : A ⟶ Y)
    [IsFinite e] [Etale e] [ConnectedSpace A] {H : Type} [Group H] (D : H →* End A)
    (inj : Function.Injective D) (de : ∀ k, D k ≫ e = e) (z : A.pt ℂ) :
    Function.Injective (fun k ↦ (D k).pt z) := by
  intro a b eq
  change (D a).pt z = (D b).pt z at eq
  have fix : (D (b⁻¹ * a)).pt z = z := by
    rw [map_mul,End.mul_def,Scheme.pt.pt_comp,eq,← Scheme.pt.pt_comp,← End.mul_def,
      ← map_mul,inv_mul_cancel,map_one,End.one_def]
    exact Scheme.pt.ext (Category.comp_id _)
  exact (inv_mul_eq_one.mp (inj ((deck_eq_one_of_fixed e _ (de _) z fix).trans
    (map_one D).symm))).symm

/-- One finite étale cover for an entire resolution component. At **each**
point of this cover the fibre germ group parametrizes, without repetition,
exactly the complex points over the same resolution point and the same
relative normalization branch. Thus failure of an original lift is equivalent
to a collision of two distinct points in this pair of algebraic maps. -/
theorem joint_fibre_detector (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (o : P.π.An s₀) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (A : SchFT ℂ) (e : A.X ⟶ P.Y) (w : e ≫ P.π = A.π) (_ : IsFinite e),
      Etale e ∧ ConnectedSpace A.X ∧
      (∀ y : P.π.An s₀, Nonempty (e.An y.val) ↔ Joined o y) ∧
      ∀ z : A.ratPt,
        let y := e.an w z
        let x := p.an hp.over y
        let a : ↥(p.an hp.over ⁻¹' {x}) := ⟨y,rfl⟩
        let u := (e ≫ p).toNormalization
        (∃ D : germImage h (p.an hp.over ⁻¹' {x}) a →* End A.X,
          (∀ k, D k ≫ e = e) ∧ Function.Injective (fun k ↦ (D k).pt z.val) ∧
          range (fun k ↦ (D k).pt z.val) =
            {b : A.X.pt ℂ | e.pt b = e.pt z.val ∧ u.pt b = u.pt z.val}) ∧
        (HasLocalLift M period x ↔ ∀ b : A.X.pt ℂ,
          e.pt b = e.pt z.val → u.pt b = u.pt z.val → b = z.val) := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  let Y : SchFT ℂ := ⟨P.Y,P.π⟩
  obtain ⟨A,e,hf,he,ca,⟨z₀,ez₀⟩,_,act⟩ := simultaneous_detector (Y := Y)
    (F := period ∘ p.an hp.over) h o
  have := ret_ratPt_connected A
  have := ret_ratPt_locallyPathConnected A
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := A.ratPt)
  have path (z : A.ratPt) : Joined o (e.pt z) := by
    rw [← ez₀]
    exact (PathConnectedSpace.joined z₀ z).map (e.continuous_pt s₀)
  refine ⟨A,e.hom,e.over,hf,he,ca,?_,?_⟩
  · intro y
    constructor
    · rintro ⟨z⟩
      let v : A.ratPt := ⟨z.val,by rw [← e.over,Scheme.pt.pt_comp,z.property]; exact y.property⟩
      exact (show e.pt v = y from Subtype.ext z.property) ▸ path v
    · rintro ⟨γ⟩
      let v := e.finCovering_pt.covering.monodromy (.mk γ) ⟨z₀,ez₀⟩
      exact ⟨⟨v.val.val,congrArg Subtype.val (show e.pt v.val = y from v.property)⟩⟩
  intro z y x a u
  let S := p.an hp.over ⁻¹' {x}
  have : LocallyPathConnectedSpace S := resolution_fibre_lpc p hp.over x
  let v : Pfiber (S.restrictPreimage e.pt) a := ⟨⟨z,rfl⟩,rfl⟩
  have c (b d : S) : period (p.an hp.over b.val) = period (p.an hp.over d.val) :=
    congrArg period ((show p.an hp.over b.val = x from b.property).trans
      (show p.an hp.over d.val = x from d.property).symm)
  obtain ⟨D,inj,de,mov,onto⟩ := act S a (path z) c v
  have mono := evaluation_injective e.hom D inj de z.val
  have eq : range (fun k ↦ (D k).pt z.val) =
      {b : A.X.pt ℂ | e.hom.pt b = e.hom.pt z.val ∧ u.pt b = u.pt z.val} := by
    ext b
    constructor
    · rintro ⟨k,rfl⟩
      obtain ⟨d,hd',ed⟩ := mov k
      refine ⟨by rw [← Scheme.pt.pt_comp,de],?_⟩
      change u.pt ((D k).pt v.val.val.val) = _
      rw [ed]
      exact (joined_iff_same_branch hp hd e.hom e.over x d.val v.val).mp hd'.symm
    · rintro ⟨eb,ub⟩
      let b' : A.ratPt := ⟨b,by
        rw [← e.over,Scheme.pt.pt_comp,eb,← Scheme.pt.pt_comp,e.over]; exact z.property⟩
      have by' : e.pt b' = y := Subtype.ext eb
      let d : Pfiber (S.restrictPreimage e.pt) a :=
        ⟨⟨b',show e.pt b' ∈ S from by'.symm ▸ a.property⟩,Subtype.ext by'⟩
      exact onto d ((joined_iff_same_branch hp hd e.hom e.over x v.val d.val).mpr ub.symm)
  refine ⟨⟨D,de,mono,eq⟩,?_⟩
  have one : (D 1).pt z.val = z.val := by
    rw [map_one,End.one_def]; exact Scheme.pt.ext (Category.comp_id _)
  constructor
  · intro hl b eb ub
    obtain ⟨k,hk⟩ := (Set.ext_iff.mp eq b).mpr ⟨eb,ub⟩
    exact hk.symm.trans (by rw [trivial_of_localLift hp hd hn h a hl k]; exact one)
  · intro sep
    apply (singleValued_iff_localLift hp hd hn h a).mp
    apply (singleValued_iff hp h x a).mpr
    intro k
    obtain ⟨eb,ub⟩ := (Set.ext_iff.mp eq _).mp (mem_range_self k)
    exact mono ((sep _ eb ub).trans one.symm)

end Branches

section AlgebraicLocus

/-- Lift a complex point through the image of a closed subset, retaining
its field-valued point rather than just its scheme support. -/
private theorem closed_image_pt {A : Scheme.{0}} (f : A ⟶ X) [LocallyOfFiniteType f]
    {T : Set A} (ht : IsClosed T) (x : X.pt ℂ) :
    x.support ∈ f '' T ↔ ∃ z : A.pt ℂ, f.pt z = x ∧ z.support ∈ T := by
  constructor
  · intro hx
    let Z : TopologicalSpace.Closeds A := ⟨T,ht⟩
    let k := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
    have ran : range k = T := by
      rw [Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have mem : x.support ∈ range (k ≫ f) := by
      change x.support ∈ range (f ∘ k)
      rwa [range_comp,ran]
    let y : (𝟙 X : X ⟶ X).An x := ⟨x,Scheme.pt.pt_id x⟩
    obtain ⟨z,hz⟩ := ((k ≫ f).mem_range_an (Category.comp_id _) y).mpr mem
    refine ⟨k.pt z.val,congrArg Subtype.val hz,?_⟩
    rw [Scheme.pt.support_pt,← ran]
    exact mem_range_self _
  · rintro ⟨z,rfl,hz⟩
    exact ⟨z.support,hz,(Scheme.pt.support_pt f z).symm⟩

private theorem diagonal_pt {A : Scheme.{0}} (f : A ⟶ X) [IsSeparated f]
    (z : (pullback f f).pt ℂ) : z.support ∈ range (pullback.diagonal f) ↔
      (pullback.fst f f).pt z = (pullback.snd f f).pt z := by
  change z ∈ Scheme.pt.support ⁻¹' range (pullback.diagonal f) ↔ _
  rw [← Scheme.Hom.range_pt_support]
  constructor
  · rintro ⟨t,rfl⟩
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,pullback.diagonal_fst,pullback.diagonal_snd]
  · intro h
    refine ⟨(pullback.fst f f).pt z,Scheme.pt.ext ?_⟩
    apply pullback.hom_ext
    · change (z.hom ≫ pullback.fst f f) ≫ pullback.diagonal f ≫ pullback.fst f f = _
      rw [pullback.diagonal_fst,Category.comp_id]
    · change (z.hom ≫ pullback.fst f f) ≫ pullback.diagonal f ≫ pullback.snd f f = _
      rw [pullback.diagonal_snd,Category.comp_id]
      exact congrArg Scheme.pt.hom h

/-- The off-diagonal in the étale square is closed. Intersecting it with
the inverse image of the normalization diagonal and projecting properly
therefore detects actual collisions by a Zariski closed subset. -/
private theorem collision_closed {Y A N : Scheme.{0}} (p : Y ⟶ X) [IsProper p]
    (e : A ⟶ Y) [IsFinite e] [Etale e] (u : A ⟶ N) (r : N ⟶ X) [IsSeparated r]
    (comm : u ≫ r = e ≫ p) :
    ∃ C : Set X, IsClosed C ∧ ∀ x : X.pt ℂ, x.support ∈ C ↔
      ∃ z b : A.pt ℂ, p.pt (e.pt z) = x ∧ e.pt b = e.pt z ∧ u.pt b = u.pt z ∧ b ≠ z := by
  let l := pullback.fst e e
  let m := pullback.snd e e
  have cond : (l ≫ u) ≫ r = (m ≫ u) ≫ r := by
    rw [Category.assoc,Category.assoc,comm,pullback.condition_assoc]
  let a := pullback.lift (l ≫ u) (m ≫ u) cond
  let T := (range (pullback.diagonal e))ᶜ ∩ a ⁻¹' range (pullback.diagonal r)
  have := FormallyUnramified.isOpenImmersion_diagonal e
  have ht : IsClosed T := (pullback.diagonal e).isOpenEmbedding.isOpen_range.isClosed_compl.inter
    ((pullback.diagonal r).isClosedEmbedding.isClosed_range.preimage a.continuous)
  have test (t : (pullback e e).pt ℂ) : t.support ∈ T ↔
      m.pt t ≠ l.pt t ∧ u.pt (m.pt t) = u.pt (l.pt t) := by
    change (t.support ∉ range (pullback.diagonal e) ∧
      a t.support ∈ range (pullback.diagonal r)) ↔ _
    rw [diagonal_pt,← Scheme.pt.support_pt,diagonal_pt,← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,
      pullback.lift_fst,pullback.lift_snd,Scheme.pt.pt_comp,Scheme.pt.pt_comp]
    exact and_congr ne_comm eq_comm
  let q := l ≫ e ≫ p
  refine ⟨q '' T,q.isClosedMap _ ht,?_⟩
  intro x
  rw [closed_image_pt q ht]
  constructor
  · rintro ⟨t,hx,ht'⟩
    obtain ⟨ne,eq⟩ := (test t).mp ht'
    refine ⟨l.pt t,m.pt t,hx,?_,eq,ne⟩
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,← pullback.condition]
  · rintro ⟨z,b,hx,eb,ub,ne⟩
    let t : (pullback e e).pt ℂ := ⟨pullback.lift z.hom b.hom (congrArg Scheme.pt.hom eb.symm)⟩
    have lt : l.pt t = z := Scheme.pt.ext (pullback.lift_fst ..)
    have mt : m.pt t = b := Scheme.pt.ext (pullback.lift_snd ..)
    refine ⟨t,?_,(test t).mpr ?_⟩
    · change p.pt (e.pt (l.pt t)) = x
      rwa [lt]
    · rwa [lt,mt,and_iff_right ne]

variable [LocallyOfFiniteType π] {i : I ⟶ X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- The intrinsic local lifting locus is Zariski open, with no assumption
that the period map is algebraic. This does not assert that a single branch
can be chosen on that Zariski open. -/
theorem lift_locus (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) :
    ∃ U : X.Opens, range i ⊆ U ∧ ∀ x : π.An s₀, x.val.support ∈ U ↔ HasLocalLift M period x := by
  have := hp.projective
  have := IsProjective.isProper p
  let := smooth_lpc P.π s₀
  let f := p.an (s := s₀) hp.over
  obtain ⟨_,_,proper,sur,_⟩ := analytic_resolution hp s₀ hd
  let Z := (π.anSupport s₀) '' {x | ¬ HasLocalLift M period x}
  refine ⟨⟨(closure Z)ᶜ,isClosed_closure.isOpen_compl⟩,?_,?_⟩
  · apply subset_compl_comm.mpr
    refine closure_minimal ?_ i.isOpenEmbedding.isOpen_range.isClosed_compl
    rintro _ ⟨x,hx,rfl⟩ good
    obtain ⟨a,ha⟩ := loops_on_open hp hd (show x ∈ locus i π s₀ from good)
    apply hx
    apply (singleValued_iff_localLift hp hd hn h a).mp
    apply (singleValued_iff hp h x a).mpr
    rintro ⟨_,γ,rfl⟩
    exact Subtype.ext ((congrArg (h.covering.monodromyPerm a.val) (ha γ)).trans (map_one _))
  intro x
  constructor
  · exact fun hx ↦ by_contra fun bad ↦ hx (subset_closure (mem_image_of_mem _ bad))
  intro hl
  obtain ⟨o,ho⟩ := sur x
  obtain ⟨A,e,w,hf,he,_,reach,criterion⟩ := joint_fibre_detector hp hd hn h o
  let g := e ≫ p
  let r := g.fromNormalization
  let u := g.toNormalization
  obtain ⟨C,cC,coll⟩ := collision_closed p e u r g.toNormalization_fromNormalization
  let B := (range e)ᶜ
  have cB : IsClosed B := e.isOpenMap.isOpen_range.isClosed_compl
  have sub : Z ⊆ p '' B ∪ C := by
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨y,hy⟩ := sur b
    by_cases mem : y.val.support ∈ range e
    · right
      obtain ⟨z,ez⟩ := (e.mem_range_an w y).mpr mem
      have proj : f (e.an w z) = b := (congrArg f ez).trans hy
      by_contra good
      apply hb
      rw [← proj]
      apply (criterion z).2.mpr
      intro a ea ua
      exact by_contra fun ne ↦ good ((coll b.val).mpr
        ⟨z.val,a,congrArg Subtype.val proj,ea,ua,ne⟩)
    · left
      exact ⟨y.val.support,mem,(Scheme.pt.support_pt p y.val).symm.trans (congrArg
        (fun a : π.An s₀ ↦ a.val.support) hy)⟩
  intro hx
  rcases closure_minimal sub ((p.isClosedMap _ cB).union cC) hx with hx|hx
  · obtain ⟨b,hb,bad⟩ := (closed_image_pt p cB x.val).mp hx
    let y : P.π.An s₀ := ⟨b,by rw [← hp.over,Scheme.pt.pt_comp,hb]; exact x.property⟩
    have path : Joined o y := KltTopology.joined_over_component proper.isClosedMap
      (connected_of_normal hp hd hn) (congrArg ConnectedComponents.mk
        (ho.trans (show f y = x from Subtype.ext hb).symm))
    obtain ⟨z⟩ := (reach y).mpr path
    exact bad ⟨z.val.support,(Scheme.pt.support_pt e z.val).symm.trans
      (congrArg Scheme.pt.support z.property)⟩
  · obtain ⟨z,b,hz,eb,ub,ne⟩ := (coll x.val).mp hx
    let z' : A.ratPt := ⟨z,by
      rw [← w,Scheme.pt.pt_comp,← hp.over,Scheme.pt.pt_comp,hz]; exact x.property⟩
    have proj : f (e.an w z') = x := Subtype.ext hz
    have hl' : HasLocalLift M period (f (e.an w z')) := by rwa [proj]
    exact ne ((criterion z').2.mp hl' b eb ub)

end AlgebraicLocus
end Positive.TheoremSix.KltFibre
