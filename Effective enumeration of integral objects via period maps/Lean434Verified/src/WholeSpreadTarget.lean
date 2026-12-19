import PositiveSpreadBase
import PositiveSpecialTarget
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Proposition 4.2: spreading and specializing the whole general type target

A smooth projective model over a finitely generated `qbar`-subalgebra of `ℂ` has
geometrically integral fibres if its given complex fibre is integral. This uses
analytic propagation for smooth proper families, not an assumption on the special
fibre. On a fixed model, bigness holds over a nonempty open of the base.
On any uniform tower the inverse image of this open is eventually the entire
base, so every field-valued point at every sufficiently late stage works.
-/

open AlgebraicGeometry Filter Topology
open CategoryTheory hiding IsPreconnected IsConnected
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Spread
open OAI.NumberTheory.Vojta.Geometry

namespace Positive.Whole
noncomputable section

set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 3200
set_option backward.isDefEq.respectTransparency false

namespace TargetSpread

/- The separated case of the propagation argument in OAI Geo/An/Propagation.
We work on complex points of a separated total space, so disjoint compact sets
have disjoint neighbourhoods. No `PropagateConnected` instance is required. -/
section Topology
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {f : E → B}

private lemma nearby_cover (hp : IsProperMap f) {b : B} {U : Set E}
    (ho : IsOpen U) (h : f ⁻¹' {b} ⊆ U) : ∀ᶠ t in 𝓝 b, f ⁻¹' {t} ⊆ U :=
  hp.isClosedMap.eventually_nhds_fiber (p := fun x ↦ x ∈ U) b
    (fun _ hx ↦ ho.eventually_mem (h hx))

private lemma closed_preconnected [T2Space E] (hp : IsProperMap f) (ho : IsOpenMap f) :
    IsClosed {b | IsPreconnected (f ⁻¹' {b})} := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun b (hb : ¬ IsPreconnected (f ⁻¹' {b})) ↦ ?_
  rw [isPreconnected_closed_iff] at hb
  push Not at hb
  obtain ⟨A, D, ha, hd, hcov, ⟨x, hx, hxa⟩, ⟨y, hy, hyd⟩, hdis⟩ := hb
  have hk := hp.isCompact_preimage (isCompact_singleton (x := b))
  obtain ⟨U, V, hu, hv, hau, hdv, huv⟩ := SeparatedNhds.of_isCompact_isCompact
    (hk.inter_right ha) (hk.inter_right hd) (Set.disjoint_left.mpr fun z hz hz' ↦
      Set.notMem_empty z (hdis ▸ (show z ∈ f ⁻¹' {b} ∩ (A ∩ D) from ⟨hz.1, hz.2, hz'.2⟩)))
  have h : f ⁻¹' {b} ⊆ U ∪ V := fun _ hz ↦
    (hcov hz).imp (fun h' ↦ hau ⟨hz, h'⟩) (fun h' ↦ hdv ⟨hz, h'⟩)
  filter_upwards [nearby_cover hp (hu.union hv) h,
    (ho _ hu).eventually_mem ⟨x, hau ⟨hx, hxa⟩, hx⟩,
    (ho _ hv).eventually_mem ⟨y, hdv ⟨hy, hyd⟩, hy⟩]
    with t ht htu htv
  obtain ⟨u, hu', eu⟩ := htu
  obtain ⟨v, hv', ev⟩ := htv
  intro hc
  obtain ⟨_, _, hz, hz'⟩ := hc U V hu hv ht ⟨u, eu, hu'⟩ ⟨v, ev, hv'⟩
  exact Set.disjoint_left.mp huv hz hz'

-- A finite cover by charts on the fibre at `b` still covers nearby fibres.
-- Every edge in its intersection graph persists because `f` is open.
private lemma nearby_preconnected (hp : IsProperMap f) (ho : IsOpenMap f)
    {b : B} (hb : IsPreconnected (f ⁻¹' {b})) {ι : Type} [Finite ι]
    (U : ι → Set E) (hu : ∀ i, IsOpen (U i)) (hc : ∀ i t, IsPreconnected (f ⁻¹' {t} ∩ U i))
    (hne : ∀ i, (f ⁻¹' {b} ∩ U i).Nonempty) (hcov : f ⁻¹' {b} ⊆ ⋃ i, U i) :
    ∀ᶠ t in 𝓝 b, IsPreconnected (f ⁻¹' {t}) := by
  let V (i : ι) : Set ↥(f ⁻¹' {b}) := Subtype.val ⁻¹' U i
  have hv : IsPreconnected (⋃ i, V i) := by
    have := isPreconnected_iff_preconnectedSpace.mp hb
    rw [Set.eq_univ_of_forall (s := ⋃ i, V i) fun x ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov x.property)
      exact Set.mem_iUnion.mpr ⟨i, hi⟩]
    exact isPreconnected_univ
  have hn (i) : (V i).Nonempty := by
    obtain ⟨x, hx, hi⟩ := hne i
    exact ⟨⟨x, hx⟩, hi⟩
  have edges : ∀ᶠ t in 𝓝 b, ∀ i j, (V i ∩ V j).Nonempty → t ∈ f '' (U i ∩ U j) := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    rw [eventually_all]
    rintro ⟨x, hi, hj⟩
    exact (ho _ ((hu i).inter (hu j))).mem_nhds ⟨x, ⟨hi, hj⟩, x.property⟩
  filter_upwards [nearby_cover hp (isOpen_iUnion hu) hcov, edges] with t ht he
  rw [← Set.inter_eq_self_of_subset_left ht, Set.inter_iUnion]
  refine IsPreconnected.iUnion_of_reflTransGen (fun i ↦ hc i t) fun i j ↦ ?_
  refine Relation.ReflTransGen.mono ?_ i j (hv.transGen_of_iUnion
    (fun i ↦ (hu i).preimage continuous_subtype_val) i j (hn i) (hn j)).to_reflTransGen
  intro a d had
  obtain ⟨x, ⟨ha, hd⟩, hx⟩ := he a d had
  exact ⟨x, ⟨hx, ha⟩, hx, hd⟩

private lemma clopen_fibres [T2Space E] (hp : IsProperMap f) (ho : IsOpenMap f)
    (h : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ t, IsPreconnected (f ⁻¹' {t} ∩ U)) :
    IsClopen {b | ConnectedSpace ↥(f ⁻¹' {b})} := by
  have hpc : IsClopen {b | IsPreconnected (f ⁻¹' {b})} := by
    refine ⟨closed_preconnected hp ho, isOpen_iff_mem_nhds.mpr fun b hb ↦ ?_⟩
    choose U hu hx hc using h
    obtain ⟨s, hs⟩ := (hp.isCompact_preimage (isCompact_singleton (x := b))).elim_finite_subcover
      (fun x : f ⁻¹' {b} ↦ U x) (fun x ↦ hu x) (fun x hxb ↦ Set.mem_iUnion.mpr ⟨⟨x, hxb⟩, hx x⟩)
    refine nearby_preconnected hp ho hb (fun x : s ↦ U x.val) (fun _ ↦ hu _) (fun _ ↦ hc _)
      (fun x ↦ ⟨_, x.val.property, hx _⟩) ?_
    simpa only [Set.iUnion_subtype] using hs
  have hr : IsClopen (Set.range f) := ⟨hp.isClosedMap.isClosed_range, ho.isOpen_range⟩
  convert! hr.inter hpc using 1
  ext b
  exact isConnected_iff_connectedSpace.symm

end Topology

private lemma clopen_an {Y S : Scheme.{0}} [S.IsSeparated] (p : Y ⟶ S)
    [Smooth p] [IsProper p] : IsClopen {b | ConnectedSpace (p.An b)} := by
  have : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from p]
    infer_instance
  refine clopen_fibres p.isProperMap_pt p.isOpenMap_pt fun x ↦ ?_
  obtain ⟨e, hx, he⟩ := Scheme.Hom.SmoothAt.exists_ptChart (x := x) (p.smoothAt _)
  obtain ⟨U, V, hu, hv, h₁, h₂, hs⟩ := isOpen_prod_iff.mp e.open_target
    (e x).1 (e x).2 (e.map_source hx)
  obtain ⟨W, ⟨hw, hwx, hwc⟩, hwv⟩ :=
    (LocallyConnectedSpace.open_connected_basis _).mem_iff.mp (hv.mem_nhds h₂)
  have hsub : U ×ˢ W ⊆ e.target := (Set.prod_mono_right hwv).trans hs
  refine ⟨e.symm '' (U ×ˢ W), e.symm.isOpen_image_of_subset_source (hu.prod hw) hsub,
    ⟨e x, ⟨h₁, hwx⟩, e.left_inv hx⟩, fun t ↦ ?_⟩
  have hfst {z} (hz : z ∈ U ×ˢ W) : p.pt (e.symm z) = z.1 := by
    rw [← he, e.right_inv (hsub hz)]
  have hslice : (U ∩ {t}).Subsingleton := Set.subsingleton_singleton.anti Set.inter_subset_right
  rw [Set.inter_comm, ← Set.image_inter_preimage]
  apply IsPreconnected.image _ _ (e.symm.continuousOn.mono fun _ hz ↦ hsub hz.1)
  convert! hslice.isPreconnected.prod hwc.isPreconnected using 1
  ext z
  exact ⟨fun h ↦ ⟨⟨h.1.1, (hfst h.1).symm.trans h.2⟩, h.1.2⟩,
    fun h ↦ ⟨⟨h.1.1, h.2⟩, (hfst ⟨h.1.1, h.2⟩).trans h.1.2⟩⟩

/-- One connected complex fibre of a smooth proper family over a connected separated
base locally of finite type over an algebraically closed subfield suffices. -/
theorem geometricallyIntegral_of_complex {k : Type} [Field k] [IsAlgClosed k]
    {S Y X : Scheme.{0}} [S.IsSeparated] [PreconnectedSpace S]
    (a : S ⟶ Sp k) [LocallyOfFiniteType a] {p : Y ⟶ S} [Smooth p] [IsProper p]
    {b : X ⟶ Y} {π : X ⟶ Sp ℂ} {u : Sp ℂ ⟶ S} [ConnectedSpace X]
    (sq : IsPullback b π p u) : GeometricallyIntegral p := by
  have : LocallyOfFiniteType π := MorphismProperty.of_isPullback
    (P := @LocallyOfFiniteType) sq inferInstance
  let v := Sp.pt (RingHom.id ℂ)
  let s := a.pt (u.pt v)
  let x : a.An s := ⟨u.pt v, rfl⟩
  have hx : ConnectedSpace (p.An x.val) :=
    (sq.anHomeomorph (y := v) rfl).connectedSpace_iff.mp ((π.connected_an_iff v).mpr inferInstance)
  have : PreconnectedSpace (a.An s) := (a.preconnected_an_iff s).mpr inferInstance
  have hg : GeometricallyConnected p := by
    apply (a.geometricallyConnected_iff_an s p).mpr
    have hc := (clopen_an p).preimage (continuous_subtype_val (p := fun y ↦ a.pt y = s))
    exact fun t ↦ isPreconnected_univ.subset_isClopen hc ⟨x, trivial, hx⟩ (Set.mem_univ t)
  constructor
  intro F _ f Z c ρ sz
  have : Smooth ρ := MorphismProperty.of_isPullback (P := @Smooth) sz inferInstance
  have : ConnectedSpace Z := GeometricallyConnected.geometrically_connectedSpace _ _ _ sz
  exact ρ.isIntegral_of_smooth

end TargetSpread

section Model
variable {A : Subalgebra qbar ℂ} [Algebra.FiniteType qbar A]
  {Y X : Scheme.{0}} {p : Y ⟶ Sp A} [Smooth p] [IsProjective p]
  {b : X ⟶ Y} {π : X ⟶ Sp ℂ} [Smooth π] [IsIntegral X]
  (sq : IsPullback b π p (Sp.map A.val.toRingHom))

include sq in
/-- Applies to an already chosen common model. The base is a domain because it
is a subalgebra of `ℂ`; the family need not have been constructed by our tower. -/
theorem TargetSpread.model (hb : Big (canonical π)) :
    GeometricallyIntegral p ∧ IsIntegral Y ∧ Big (canonical p) := by
  have := IsProjective.isProper p
  have : LocallyOfFiniteType (Sp.map (algebraMap qbar A)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hg := TargetSpread.geometricallyIntegral_of_complex (Sp.map (algebraMap qbar A)) sq
  have := LocallyOfFiniteType.isLocallyNoetherian (Sp.map (algebraMap qbar A))
  have hi := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian p
  exact ⟨hg, hi, family_big sq (flat_complex A) hb⟩

omit [Algebra.FiniteType qbar A] in
include sq in
/-- The dimension statement is global, even at points outside the bigness open. -/
theorem TargetSpread.dimension [GeometricallyIntegral p] {F : Type} [Field F]
    {z : Sp F ⟶ Sp A} {Z : Scheme.{0}} {c : Z ⟶ Y} {ρ : Z ⟶ Sp F}
    (sz : IsPullback c ρ p z) :
    Smooth ρ ∧ IsProjective ρ ∧ GeometricallyIntegral ρ ∧ IsIntegral Z ∧
      topologicalKrullDim Z = topologicalKrullDim X := by
  have hs : Smooth ρ := MorphismProperty.of_isPullback (P := @Smooth) sz inferInstance
  have hp : IsProjective ρ := MorphismProperty.of_isPullback (P := @IsProjective) sz inferInstance
  have hg : GeometricallyIntegral ρ :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) sz inferInstance
  have hi := GeometricallyIntegral.geometrically_isIntegral _ _ _ sz
  have := GeometricallyIrreducible.irreducibleSpace p p.isOpenMap
  exact ⟨hs, hp, hg, hi, family_dimension sz sq⟩

/-- Data on the entire fibre. `U` can be an open in the image of a map which
must remain dominant. No assumption on smoothness of the pullback is needed. -/
structure TargetSpread.Fibre (T : Scheme.{0}) {Y Z : Scheme.{0}} {F : Type} [Field F]
    (U : Y.Opens) (c : Z ⟶ Y) (ρ : Z ⟶ Sp F) : Prop where
  smooth : Smooth ρ
  projective : IsProjective ρ
  geom : GeometricallyIntegral ρ
  integral : IsIntegral Z
  dim_eq : topologicalKrullDim Z = topologicalKrullDim T
  pos : 0 < topologicalKrullDim Z
  big : letI := smooth; Big (canonical ρ)
  meets : ((c ⁻¹ᵁ U : Z.Opens) : Set Z).Nonempty

/-- Feed this the cartesian comparison of the specialized map on the patch. -/
theorem TargetSpread.Fibre.dominant {T Y Z L L' : Scheme.{0}} {F : Type} [Field F]
    {U : Y.Opens} {c : Z ⟶ Y} {ρ : Z ⟶ Sp F} (h : TargetSpread.Fibre T U c ρ)
    {g : L ⟶ Y} {u : L' ⟶ L} {g' : L' ⟶ Z} (hr : (U : Set Y) ⊆ Set.range g)
    (sg : IsPullback u g' g c) : IsDominant g' := by
  have := h.integral
  exact open_dominant sg U hr h.meets

include sq in
/-- A single nonempty open of parameters works for *every* field-valued point
in it and *any* cartesian realization. Intersect `U` with the affine nonvanishing
open witnessing relative bigness before taking the image under the smooth map. -/
theorem specialize_target_open (hd : 0 < topologicalKrullDim X) (hb : Big (canonical π))
    (U : Y.Opens) (hu : (U : Set Y).Nonempty) :
    ∃ V : (Sp A).Opens, (V : Set (Sp A)).Nonempty ∧
      ∀ {F : Type} [Field F] (z : Sp F ⟶ Sp A), z default ∈ V →
      ∀ {Z : Scheme.{0}} {c : Z ⟶ Y} {ρ : Z ⟶ Sp F},
        IsPullback c ρ p z → TargetSpread.Fibre X U c ρ := by
  obtain ⟨hg, hi, hbig⟩ := TargetSpread.model sq hb
  obtain ⟨W, ⟨w⟩, hw⟩ := big_fiber hbig
  have hne := nonempty_preirreducible_inter U.isOpen W.isOpen hu ⟨w.val, w.property⟩
  refine ⟨⟨_, p.isOpenMap _ (U.isOpen.inter W.isOpen)⟩, hne.image p, ?_⟩
  rintro F _ z ⟨y, ⟨hy, hy'⟩, he⟩ Z c ρ sz
  obtain ⟨hs, hp, hg', hi', heq⟩ := TargetSpread.dimension sq sz
  obtain ⟨x, hx, _⟩ := Scheme.Pullback.exists_preimage_pullback y default he
  let t := sz.isoPullback.inv x
  have ht : c t = y := by
    change (sz.isoPullback.inv ≫ c) x = y
    rw [sz.isoPullback_inv_fst, hx]
  have : IsAffineHom c := MorphismProperty.of_isPullback (P := @IsAffineHom) sz.flip inferInstance
  refine ⟨hs, hp, hg', hi', heq, by rwa [heq], ?_, t, show c t ∈ U by rwa [ht]⟩
  exact (canonical_baseChange sz (constRdim p)).big_iff.mpr
    (hw c ⟨⟨t, show c t ∈ W by rwa [ht]⟩⟩)

include sq in
/-- Choose the same algebraic point as other data requiring a nonempty parameter
open `V₀`. The splitting identity is the one needed by `Positive.recover_node`. -/
theorem specialize_target (hd : 0 < topologicalKrullDim X) (hb : Big (canonical π))
    (U : Y.Opens) (hu : (U : Set Y).Nonempty)
    (V₀ : (Sp A).Opens) (hv : (V₀ : Set (Sp A)).Nonempty) :
    ∃ z : Sp qbar ⟶ Sp A, z ≫ Sp.map (algebraMap qbar A) = 𝟙 _ ∧ z default ∈ V₀ ∧
      ∀ {Z : Scheme.{0}} {c : Z ⟶ Y} {ρ : Z ⟶ Sp qbar},
        IsPullback c ρ p z → TargetSpread.Fibre X U c ρ := by
  obtain ⟨V, hV, good⟩ := specialize_target_open sq hd hb U hu
  obtain ⟨z, hz, hz₀, hzV⟩ := spread_point A _ (V₀.isOpen.inter V.isOpen)
    (nonempty_preirreducible_inter V₀.isOpen V.isOpen hv hV)
  exact ⟨z, hz, hz₀, good z hzV⟩

end Model

namespace TargetSpread

/-- All field-valued fibres, in any cartesian presentation, including the
incidence condition on `U`. This property is stable under arbitrary base change. -/
def AllFibres (T : Scheme.{0}) {Y B : Scheme.{0}} (p : Y ⟶ B) (U : Y.Opens) : Prop :=
  ∀ {F : Type} [Field F] {z : Sp F ⟶ B} {Z : Scheme.{0}} {c : Z ⟶ Y} {ρ : Z ⟶ Sp F},
    IsPullback c ρ p z → Fibre T U c ρ

/-- It suffices that the change of parameters land in the good open; in
particular neither flatness nor dominance of this change is required. -/
theorem allFibres_of_range {T Y Y' B B' : Scheme.{0}} {p : Y ⟶ B} {p' : Y' ⟶ B'}
    {a : Y' ⟶ Y} {u : B' ⟶ B} (sq : IsPullback a p' p u) {U : Y.Opens} {V : B.Opens}
    (good : ∀ {F : Type} [Field F] (z : Sp F ⟶ B), z default ∈ V →
      ∀ {Z : Scheme.{0}} {c : Z ⟶ Y} {ρ : Z ⟶ Sp F}, IsPullback c ρ p z → Fibre T U c ρ)
    (h : ∀ t, u t ∈ V) : AllFibres T p' (a ⁻¹ᵁ U) := by
  intro F _ z Z c ρ sz
  have hf := good (z ≫ u) (h (z default)) (sz.paste_horiz sq)
  exact ⟨hf.smooth, hf.projective, hf.geom, hf.integral, hf.dim_eq, hf.pos, hf.big,
    by simpa only [Scheme.Hom.comp_preimage] using hf.meets⟩

theorem AllFibres.geometricallyIntegral {T Y B : Scheme.{0}} {p : Y ⟶ B} {U : Y.Opens}
    (h : AllFibres T p U) : GeometricallyIntegral p := by
  constructor
  intro F _ z Z b ρ sz
  exact (h sz).integral

theorem AllFibres.baseChange {T Y Y' B B' : Scheme.{0}} {p : Y ⟶ B} {p' : Y' ⟶ B'}
    {a : Y' ⟶ Y} {u : B' ⟶ B} {U : Y.Opens} (h : AllFibres T p U)
    (sq : IsPullback a p' p u) : AllFibres T p' (a ⁻¹ᵁ U) :=
  allFibres_of_range (V := ⊤) sq (fun _ _ ↦ h) (fun _ ↦ trivial)

variable {c : Finset ℂ} {Y : ∀ i : Scope c, SFT (parameterTower.obj i.idx)}
  (T : Unif parameterTower Y) [Smooth (Y ⊤).π] [IsIntegral (Y ⊤).X]

/-- Keep a prescribed stage and a prescribed nonempty open there. Every fibre
at every sufficiently late stage meets its pullback and is of general type.
The apex point is dense in the parameter scheme, so the spectral limit detects
that the complement of the good open eventually disappears. -/
theorem eventually_fibres (hd : 0 < topologicalKrullDim (Y ⊤).X) (hb : Big (canonical (Y ⊤).π))
    {i : Scope c} (hi : i ≠ ⊤) [Smooth (Y i).π] [IsProjective (Y i).π]
    (U : (Y i).X.Opens) (hu : (U : Set (Y i).X).Nonempty) :
    ∀ᶠ j in stages (Scope c), ∀ e : i ≤ j,
      AllFibres (Y ⊤).X (Y j).π ((T.cart e).hom ⁻¹ᵁ U) := by
  obtain ⟨s, hs, rfl⟩ := Scope.exists_of hi
  let A := Algebra.adjoin qbar (s : Set ℂ)
  have : Algebra.FiniteType qbar A := RingTower.finiteType_fg qbar ℂ s
  let S := parameterTower.onScope c
  let i : Scope c := Scope.of s hs
  obtain ⟨V, hv, good⟩ := specialize_target_open (A := A) (T.cart (le_top : i ≤ ⊤)).pb hd hb U hu
  have := dominant_complex A
  obtain ⟨x, hx⟩ := (Sp.map A.val.toRingHom).denseRange.exists_mem_open V.isOpen hv
  have hle : S.map (le_top : i ≤ ⊤) ⁻¹ᵁ ⊤ ≤ S.map (le_top : i ≤ ⊤) ⁻¹ᵁ V := by
    intro y _
    have e : y = x := Subsingleton.elim (show Sp ℂ from y) x
    subst y
    exact hx
  filter_upwards [S.eventually_preimage_le hi isCompact_univ hle] with j hj e
  exact allFibres_of_range (T.cart e).pb good (fun t ↦ hj e (show t ∈ S.map e ⁻¹ᵁ ⊤ from trivial))

end TargetSpread

/-- Works on the caller's uniform models, hence can be combined by `filter_upwards`
with the spreading of the cover, the open, the action and the map to the target. -/
theorem eventually_spread_target {c : Finset ℂ}
    {Y : ∀ i : Scope c, SFT (parameterTower.obj i.idx)} (T : Unif parameterTower Y)
    [hs : Smooth (Y ⊤).π] [hp : IsProjective (Y ⊤).π] [IsIntegral (Y ⊤).X]
    (hd : 0 < topologicalKrullDim (Y ⊤).X) (hb : Big (canonical (Y ⊤).π)) :
    ∀ᶠ i in stages (Scope c), Smooth (Y i).π ∧ IsProjective (Y i).π ∧
      GeometricallyIntegral (Y i).π ∧ TargetSpread.AllFibres (Y ⊤).X (Y i).π ⊤ := by
  obtain ⟨i, hi, hsi, hpi⟩ := ((T.spread @Smooth hs).and (T.spread @IsProjective hp)).exists_stage
  have hu : ((⊤ : (Y i).X.Opens) : Set (Y i).X).Nonempty :=
    ⟨(T.cart (le_top : i ≤ ⊤)).hom (Classical.ofNonempty), trivial⟩
  filter_upwards [eventually_ge_stages hi, TargetSpread.eventually_fibres T hd hb hi ⊤ hu]
    with j e hj
  have h : TargetSpread.AllFibres (Y ⊤).X (Y j).π ((T.cart e).hom ⁻¹ᵁ ⊤) := hj e
  rw [Scheme.Hom.preimage_top] at h
  exact ⟨MorphismProperty.of_isPullback (P := @Smooth) (T.cart e).pb hsi,
    MorphismProperty.of_isPullback (P := @IsProjective) (T.cart e).pb hpi,
    h.geometricallyIntegral, h⟩

/-- Starting just with the complex target: for all sufficiently large finite sets
of coefficients, a model over the generated `qbar`-subalgebra of `ℂ` exists
with big relative canonical bundle and **all** field-valued fibres good. -/
theorem spread_complex_target (X : SchFT ℂ) [hs : Smooth X.π] [hp : IsProjective X.π]
    [hi : IsIntegral X.X] (hd : 0 < topologicalKrullDim X.X) (hb : Big (canonical X.π)) :
    ∀ᶠ d : Finset ℂ in atTop,
      let A := Algebra.adjoin qbar (d : Set ℂ)
      ∃ (Y : SFT (Sp A)) (_ : SFT.Cart (Sp.map A.val.toRingHom) X Y)
        (_ : Smooth Y.π) (_ : IsProjective Y.π) (_ : GeometricallyIntegral Y.π) (_ : IsIntegral Y.X),
        Big (canonical Y.π) ∧ TargetSpread.AllFibres X.X Y.π ⊤ := by
  obtain ⟨c, Y, ⟨T⟩⟩ := (spread_obj parameterTower X (sft_fp X)).exists
  have : Smooth (Y.val ⊤).π := hs
  have : IsProjective (Y.val ⊤).π := hp
  have : IsIntegral (Y.val ⊤).X := hi
  refine From.start c ((eventually_spread_target T hd hb).from_scope.mono ?_)
  intro d hcd h
  let i : Scope c := Scope.of d hcd
  let A := Algebra.adjoin qbar (d : Set ℂ)
  have : Algebra.FiniteType qbar A := RingTower.finiteType_fg qbar ℂ d
  obtain ⟨hs', hp', hg, hf⟩ := h ⊥
  have : Smooth (Y.val i).π := hs'
  have : IsProjective (Y.val i).π := hp'
  let b : SFT.Cart (Sp.map A.val.toRingHom) X (Y.val i) := T.cart (le_top : i ≤ ⊤)
  obtain ⟨_, hi', hb'⟩ := TargetSpread.model (A := A) b.pb hb
  exact ⟨Y.val i, b, hs', hp', hg, hi', hb', hf⟩

/-- A concrete simultaneous model and specialization, containing any required
finite set of coefficients. The two comparison maps are cartesian, not just
abstract isomorphisms of schemes. The algebraic point splits the structure map. -/
theorem spread_specialize_target (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π]
    [IsIntegral X.X] (hd : 0 < topologicalKrullDim X.X) (hb : Big (canonical X.π))
    (s : Finset ℂ) :
    ∃ (A : Subalgebra qbar ℂ) (_ : Algebra.FiniteType qbar A) (_ : (s : Set ℂ) ⊆ A)
      (Y : SFT (Sp A)) (_ : SFT.Cart (Sp.map A.val.toRingHom) X Y)
      (_ : Smooth Y.π) (_ : IsProjective Y.π) (_ : GeometricallyIntegral Y.π) (_ : IsIntegral Y.X)
      (_ : Big (canonical Y.π)) (z : Sp qbar ⟶ Sp A) (_ : z ≫ Sp.map (algebraMap qbar A) = 𝟙 _)
      (Z : SchFT qbar) (w : SFT.Cart z Z Y),
      TargetSpread.Fibre X.X ⊤ w.hom Z.π ∧ TargetSpread.AllFibres X.X Y.π ⊤ := by
  obtain ⟨d, hsd, Y, b, hs, hp, hg, hi, hbig, hf⟩ :=
    ((eventually_ge_atTop s).and (spread_complex_target X hd hb)).exists
  let A := Algebra.adjoin qbar (d : Set ℂ)
  have ht : Algebra.FiniteType qbar A := RingTower.finiteType_fg qbar ℂ d
  obtain ⟨z, hz, _⟩ := spread_point A Set.univ isOpen_univ Set.univ_nonempty
  exact ⟨A, ht, fun _ hx ↦ Algebra.subset_adjoin (hsd hx), Y, b, hs, hp, hg, hi, hbig,
    z, hz, Y.baseChange z, Y.cart z, hf (Y.cart z).pb, hf⟩

#print axioms TargetSpread.geometricallyIntegral_of_complex
#print axioms TargetSpread.model
#print axioms TargetSpread.dimension
#print axioms TargetSpread.Fibre.dominant
#print axioms specialize_target_open
#print axioms specialize_target
#print axioms TargetSpread.allFibres_of_range
#print axioms TargetSpread.AllFibres.geometricallyIntegral
#print axioms TargetSpread.AllFibres.baseChange
#print axioms TargetSpread.eventually_fibres
#print axioms eventually_spread_target
#print axioms spread_complex_target
#print axioms spread_specialize_target

end
end Positive.Whole
