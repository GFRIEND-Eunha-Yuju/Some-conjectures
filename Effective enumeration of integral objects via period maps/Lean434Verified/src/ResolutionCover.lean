import ResolutionLoops
import ResolutionAnalytic

/-!
# From local branches on one proper fibre to a period chart (§6)

An intrinsic incidence certificate lives on the fibre itself. Thus the path
classes constructed by `Filled.lift` can be taken in *any* open containing the
fibre, including the union of the domains of the given local lifts. Compactness
thickens their section, and closedness gives a saturated neighbourhood. The
covering of germs is only constructed over that union.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Set Filter Topology

noncomputable section
namespace Q478.Res.Glue
namespace FibreNerve

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The chosen words in the nerve already imply connectedness when the
certificate is intrinsic. No local path connectivity of the fibre is needed. -/
theorem Covered.connectedSpace (h : Covered (univ : Set Y)) : ConnectedSpace Y := by
  obtain ⟨f, b, ⟨r, p, _⟩, cover⟩ := h
  obtain ⟨x, _⟩ := (b.assembly r).connected.nonempty
  let o := f r x
  have pieces (i) : IsPreconnected (range (f i)) := by
    simpa only [image_univ] using
      (b.assembly i).connected.isPreconnected.image (f i) (b.cont i).continuousOn
  have reach (i) (w : Walk f r i) : range (f i) ⊆ connectedComponent o := by
    induction w with
    | nil => exact (pieces r).subset_connectedComponent (mem_range_self x)
    | @step i j _ y z e ih =>
      have hz : f j z ∈ connectedComponent o := e ▸ ih (mem_range_self y)
      rw [connectedComponent_eq hz]
      exact (pieces j).subset_connectedComponent (mem_range_self z)
  have he : (univ : Set Y) = connectedComponent o := by
    refine subset_antisymm (fun y hy ↦ ?_) (subset_univ _)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (cover hy)
    exact reach i (p i) hi
  exact connectedSpace_iff_univ.mpr (he.symm ▸ isConnected_connectedComponent (x := o))

/-- Compactness turns a fibre certificate into a certificate for the copy
of the fibre in an arbitrary (possibly much smaller) ambient space. -/
theorem Covered.inclusion [T2Space Y] {K U : Set Y}
    (h : Covered (univ : Set K)) (hk : IsCompact K) (sub : K ⊆ U) :
    Covered (range (Set.inclusion sub)) := by
  let i := Set.inclusion sub
  let := isCompact_iff_compactSpace.mp hk
  have hi : IsClosedEmbedding i := ⟨IsEmbedding.inclusion sub,
    (isCompact_range (IsEmbedding.inclusion sub).continuous).isClosed⟩
  simpa only [image_univ] using h.image i hi

/-- Thicken in the space where continuation is actually available. The
output works for all covering spaces and all prescribed initial values. -/
theorem Covered.saturated [T2Space Y] [LocallyPathConnectedSpace Y]
    {π : Y → X} (hp : IsProperMap π) {x : X} (h : Covered (univ : Set ↥(π ⁻¹' {x})))
    {U : Set Y} (hu : IsOpen U) (sub : π ⁻¹' {x} ⊆ U)
    (sc : ∀ y : U, ∃ W : Set U, IsOpen W ∧ y ∈ W ∧ SimplyConnectedSpace W)
    {N : Set X} (hn : N ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ ∃ hVU : π ⁻¹' V ⊆ U,
      ∀ {Z : Type*} [TopologicalSpace Z] {p : Z → U}, IsCoveringMap p →
        ∀ z : ↥(π ⁻¹' V), ∀ d : Z, p d = Set.inclusion hVU z →
          ∃ A : C(↥(π ⁻¹' V), Z), A z = d ∧ ∀ w, p (A w) = Set.inclusion hVU w := by
  let : LocallyPathConnectedSpace U := hu.locallyPathConnectedSpace
  have hk := hp.isCompact_preimage (isCompact_singleton (x := x))
  let := isCompact_iff_compactSpace.mp hk
  let := h.connectedSpace
  let j := Set.inclusion sub
  have cj : Continuous j := (IsEmbedding.inclusion sub).continuous
  obtain ⟨f, b, fill, cover⟩ := h.inclusion hk sub
  obtain ⟨o, s, hs, he⟩ := fill.lift sc b
  obtain ⟨T, ht, hkt, t, ct, et, _⟩ := Endpoint.thicken sc (isCompact_range cj) s
    (hs.mono cover) (fun y hy ↦ he y (cover hy))
  obtain ⟨a, ha⟩ := (isConnected_range cj).nonempty
  let S := connectedComponentIn T a
  have hsT : S ⊆ T := connectedComponentIn_subset _ _
  have hks : range j ⊆ S := (isConnected_range cj).isPreconnected.subset_connectedComponentIn ha hkt
  have hso : IsOpen S := ht.connectedComponentIn
  have hsc : IsConnected S := ⟨⟨a, hks ha⟩, isPreconnected_connectedComponentIn⟩
  let : LocallyPathConnectedSpace S := hso.locallyPathConnectedSpace
  let : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp
    (hso.isConnected_iff_isPathConnected.mp hsc)
  obtain ⟨B, hb, hx, hbS⟩ := shrink_under_closed_map (x := x) hp.isClosedMap
    (hu.isOpenMap_subtype_val _ hso) (fun y hy ↦ ⟨j ⟨y, hy⟩, hks (mem_range_self _), rfl⟩)
  let V := B ∩ interior N
  have subS : π ⁻¹' V ⊆ Subtype.val '' S := (preimage_mono inter_subset_left).trans hbS
  have subU : π ⁻¹' V ⊆ U := by
    intro y hy
    obtain ⟨u, _, rfl⟩ := subS hy
    exact u.property
  let k := ContinuousMap.inclusion subU
  have km (z : ↥(π ⁻¹' V)) : k z ∈ S := by
    obtain ⟨u, hu', he'⟩ := subS z.property
    exact (show u = k z from Subtype.ext he') ▸ hu'
  let i : C(↥(π ⁻¹' V), S) := ⟨_, k.continuous.codRestrict km⟩
  let m : C(S, U) := ⟨_, continuous_subtype_val⟩
  have mt (z : S) : m z ∈ T := hsT z.property
  refine ⟨V, hb.inter isOpen_interior, ⟨hx, mem_interior_iff_mem_nhds.mpr hn⟩,
    inter_subset_right.trans interior_subset, subU, ?_⟩
  intro Z _ p cov z d hd
  obtain ⟨A, ⟨ha', eq⟩, _⟩ := cov.existsUnique_continuousMap_lifts_of_range_le
    (f := m) (a₀ := i z) (e₀ := d) hd (by
      rintro _ ⟨γ, rfl⟩
      rw [Endpoint.map_eq_one sc m (t ∘ m) (ct.comp_continuous m.continuous mt)
        (fun w ↦ et _ (mt w)) (i z) γ]
      exact Subgroup.one_mem _)
  exact ⟨A.comp i, ha', fun w ↦ congrFun eq (i w)⟩

end Topology

/-- Transport the algebraic certificate to the fibre with its own topology.
Passing directly to the full resolution would lose the restriction on paths. -/
theorem CellCover.intrinsic {S X Y : Scheme.{0}} {π : X ⟶ S} {ρ : Y ⟶ S}
    {s : S.pt ℂ} (p : Y ⟶ X) [IsProjective p] (wp : p ≫ π = ρ) (x : π.An s)
    (h : CellCover (pullback.snd p x.val.hom)) :
    Covered (univ : Set ↥(p.an wp ⁻¹' {x})) := by
  have := IsProjective.isQuasiProjective (pullback.snd p x.val.hom)
  let e : (pullback.snd p x.val.hom).An (Sp.pt (.id ℂ)) ≃ₜ p.An x.val :=
    (IsPullback.of_hasPullback p x.val.hom).anHomeomorph (by
      apply Scheme.pt.ext
      change (Sp.map (RingHom.id ℂ) ≫ x.val.hom : Sp ℂ ⟶ X) = x.val.hom
      rw [Sp.map_id, Category.id_comp])
  let d : p.An x.val ≃ₜ ↥(p.an wp ⁻¹' {x}) := {
    toFun := fun z ↦ ⟨⟨z.val, by rw [← wp, Scheme.pt.pt_comp, z.property, x.property]⟩,
      Subtype.ext z.property⟩
    invFun := fun z ↦ ⟨z.val.val, congrArg Subtype.val (show p.an wp z.val = x from z.property)⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let g := e.trans d
  simpa only [image_univ, g.surjective.range_eq] using
    (h.covered (Sp.pt (.id ℂ))).image g g.isClosedEmbedding

end FibreNerve

namespace LocalCover
open FibreNerve LiftGerm

section Germs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {I G D : Type*} {W : I → Set Y} {b : I → G → Y → D}

/-- Countably many continuous branches and the identity principle on open
connected overlaps imply compatibility of germs, including at stabilizers. -/
private theorem transfer [LocallyConnectedSpace Y] [BaireSpace Y] [TopologicalSpace D]
    [T2Space D] [Countable G] (ho : ∀ i, IsOpen (W i))
    (hc : ∀ i a, ContinuousOn (b i a) (W i))
    (rigid : ∀ i j a c, ∀ S ⊆ W i ∩ W j, IsOpen S → IsPreconnected S →
      ∀ z ∈ S, b i a =ᶠ[𝓝 z] b j c → EqOn (b i a) (b j c) S)
    (point : ∀ i j a y, y ∈ W i → y ∈ W j → ∃ c, b i a y = b j c y)
    (i j : I) (a : G) (y : Y) (hi : y ∈ W i) (hj : y ∈ W j) :
    ∃ c, b i a =ᶠ[𝓝 y] b j c := by
  obtain ⟨S, ⟨hs, hy, hconn⟩, sub⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp
    (((ho i).inter (ho j)).mem_nhds ⟨hi, hj⟩)
  let : BaireSpace S := hs.baireSpace
  let : Nonempty S := ⟨⟨y, hy⟩⟩
  have eq : ∃ c, S.domRestrict (b i a) = S.domRestrict (b j c) := by
    refine exists_chart_translate _ _
      ((hc i a).mono (sub.trans inter_subset_left)).domRestrict
      (fun c ↦ ((hc j c).mono (sub.trans inter_subset_right)).domRestrict)
      (fun z ↦ point i j a z.val (sub z.property).1 (sub z.property).2) ?_
    rintro c ⟨z, hz⟩
    funext t
    refine rigid i j a c S sub hs hconn.isPreconnected z.val z.property ?_ t.property
    apply hs.isOpenMap_subtype_val.nhds_le z
    exact mem_interior_iff_mem_nhds.mp hz
  obtain ⟨c, he⟩ := eq
  exact ⟨c, (hs.eventually_mem hy).mono fun z hz ↦ congrFun he ⟨z, hz⟩⟩

/-- No covering outside the union of the branches is required. Once the
base neighbourhood is chosen, *any* initial germ on its preimage works. -/
theorem continue_at [LocallyPathConnectedSpace Y] [T2Space Y] [BaireSpace Y]
    [TopologicalSpace D] [T2Space D] [Countable G] [Nonempty G]
    {π : Y → X} (hp : IsProperMap π) {x : X} (h : Covered (univ : Set ↥(π ⁻¹' {x})))
    (sc : ∀ U : Set Y, IsOpen U → ∀ y : U, ∃ S : Set U, IsOpen S ∧ y ∈ S ∧ SimplyConnectedSpace S)
    (ho : ∀ i, IsOpen (W i)) (cover : ∀ y ∈ π ⁻¹' {x}, ∃ i, y ∈ W i)
    (hc : ∀ i a, ContinuousOn (b i a) (W i))
    (rigid : ∀ i j a c, ∀ S ⊆ W i ∩ W j, IsOpen S → IsPreconnected S →
      ∀ z ∈ S, b i a =ᶠ[𝓝 z] b j c → EqOn (b i a) (b j c) S)
    (point : ∀ i j a y, y ∈ W i → y ∈ W j → ∃ c, b i a y = b j c y)
    {N : Set X} (hn : N ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ π ⁻¹' V ⊆ ⋃ i, W i ∧
      ∀ y ∈ π ⁻¹' V, ∀ i, y ∈ W i → ∀ a, ∃ L : Y → D, L =ᶠ[𝓝 y] b i a ∧
        ∀ z ∈ π ⁻¹' V, ∃ j c, z ∈ W j ∧ L =ᶠ[𝓝 z] b j c := by
  let U := ⋃ i, W i
  have hu : IsOpen U := isOpen_iUnion ho
  have sub : π ⁻¹' {x} ⊆ U := fun z hz ↦ mem_iUnion.mpr (cover z hz)
  obtain ⟨V, hv, hx, hvn, hvu, splits⟩ := h.saturated hp hu sub (sc U hu) hn
  let R (j : I × Y) := connectedComponentIn (W j.1) j.2
  let T (j : I × Y) := (Subtype.val : U → Y) ⁻¹' R j
  let B (j : I × Y) (a : G) (z : U) := b j.1 a z.val
  have hr (j : I × Y) : IsOpen (R j) := (ho j.1).connectedComponentIn
  have ht (j : I × Y) : IsOpen (T j) := (hr j).preimage continuous_subtype_val
  have inc (j : I × Y) : R j ⊆ W j.1 := connectedComponentIn_subset _ _
  have cov : IsCoveringMap (Point.base : Point T B → U) := by
    apply covering ht
    · intro z
      obtain ⟨j, hj⟩ := mem_iUnion.mp z.property
      exact ⟨(j, z.val), mem_connectedComponentIn hj⟩
    · intro i j a y hi hj
      obtain ⟨c, eq⟩ := transfer ho hc rigid point i.1 j.1 a y.val (inc i hi) (inc j hj)
      exact ⟨c, eq.comp_tendsto continuous_subtype_val.continuousAt⟩
    · intro i a c y hy he z hz
      exact rigid i.1 i.1 a c (R i) (subset_inter (inc i) (inc i)) (hr i)
        isPreconnected_connectedComponentIn y.val hy (hu.isOpenMap_subtype_val.nhds_le y he) hz
  refine ⟨V, hv, hx, hvn, hvu, ?_⟩
  intro y hy i hi a
  let u : ↥(π ⁻¹' V) := ⟨y, hy⟩
  let j := (i, y)
  let d := sectionAt T B j a ⟨Set.inclusion hvu u, mem_connectedComponentIn hi⟩
  obtain ⟨A, ha, eq⟩ := splits cov u d rfl
  let l (z : ↥(π ⁻¹' V)) := (A z).germ.value
  let L := Function.extend Subtype.val l (b i a)
  have local_eq (z : ↥(π ⁻¹' V)) (k : I × Y) (c : G) (hz : A z ∈ sheet T B k c) :
      z.val ∈ W k.1 ∧ L =ᶠ[𝓝 z.val] b k.1 c := by
    have he : (A z).base.val = z.val := congrArg Subtype.val (eq z)
    refine ⟨he ▸ inc k hz.1, ?_⟩
    apply (hv.preimage hp.continuous).isOpenMap_subtype_val.nhds_le z
    change ∀ᶠ w in 𝓝 z, L w.val = b k.1 c w.val
    filter_upwards [((sheet_open k c (ht k)).preimage A.continuous).mem_nhds hz] with w hw
    have hw' : A w ∈ sheet T B k c := hw
    exact (Subtype.val_injective.extend_apply l (b i a) w).trans
      ((congrArg Germ.value hw'.2).trans (congrArg (B k c) (eq w)))
  refine ⟨L, (local_eq u j a (by rw [ha]; exact ⟨mem_connectedComponentIn hi, rfl⟩)).2, ?_⟩
  intro z hz
  obtain ⟨k, c, hk, he⟩ := (A ⟨z, hz⟩).represented
  exact ⟨k.1, c, local_eq ⟨z, hz⟩ k c ⟨hk, he⟩⟩

end Germs
end LocalCover
end Q478.Res.Glue
