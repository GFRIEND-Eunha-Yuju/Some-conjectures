import OAI.NumberTheory.Transcendence.Geo.QC.Affine
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Basic.Complex.Basic

/-! Restriction of a given class to a component of a smooth scheme.
The partition need not be finite: glue sections in each degree of the
Godement resolution and compare the resulting maps with actual pullbacks. -/
noncomputable section
namespace Q478.Power60.Component
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 500000

section Partition
variable {X ι : Type} [TopologicalSpace X] (U : ι → Opens X)
    (part : ∀ x : X, ∃! i, x ∈ U i)

include part in
private lemma cochains_partition (A : CxSh (TopSite X)) (q : ℤ) :
    Function.Bijective (fun s i => (A.topRes (U i)).f q s) := by
  choose k hk uniq using part
  constructor
  · intro s t h
    refine CxSh.section_ext fun x _ => ?_
    exact congrArg ((A.god.sectionEval ((TopSite X).yon (U (k x))) x ⟨hk x⟩).f q)
      (congrFun h (k x))
  · intro t
    let v (x : X) := (A.god.sectionEval ((TopSite X).yon (U (k x))) x ⟨hk x⟩).f q (t (k x))
    have eq (i : ι) (x : X) (hx : (TopSite X).ptOver (U i) x) :
        v x = (A.god.sectionEval ((TopSite X).yon (U i)) x hx).f q (t i) := by
      obtain rfl := uniq x i hx.down
      rfl
    have reg (V : Opens X) : (A.god.sheets q).RegOn V v := by
      intro x _
      refine ⟨U (k x), hk x, ?_⟩
      have ht := CxSh.map_sectionEval (A := A.god) (U := (TopSite X).yon (U (k x))) (t (k x))
      exact ht.good.congr fun y h => (eq (k x) y h).symm
    refine ⟨A.god.mkSection (fun x _ => v x) (fun V _ _ => (reg V).good), ?_⟩
    exact funext fun i => CxSh.section_ext (fun x h => eq i x h)

include part in
/-- Derived restriction to an arbitrary disjoint open partition is an isomorphism. -/
theorem H_partition (A : CxSh (TopSite X)) (q : ℤ) :
    Function.Bijective (fun s i => (A.topRes (U i)).H q s) := by
  let u := fun i => A.topRes (U i)
  let B := fun i => A.openCx (U i)
  have e : Cx.pi.HEquiv B q ∘ ((Cx.pi.lift u).H q) = fun s i => (u i).H q s :=
    funext fun s => funext (Cx.pi.π_lift_H u s)
  rw [← e]
  exact (Cx.pi.HEquiv B q).bijective.comp
    ((Cx.pi.lift u).qiso_of_bijective (cochains_partition U part A) q)
end Partition

variable {Z : Scheme.{0}} {M : ModSh.{0,0,0} Z.𝒪} {ι : Type}

/-- Each slice may be represented by any base-change model. -/
theorem restriction_bijective (U : ι → Z.Opens) (part : ∀ x : Z, ∃! i, x ∈ U i)
    {N : ∀ i, ModSh.{0,0,0} (U i).toScheme.𝒪}
    (u : ∀ i, ModSh.Map (U i).ι.map𝒪 M (N i)) (hu : ∀ i, (u i).IsBC) (q : ℤ) :
    Function.Bijective (fun a i => (u i).H q a) := by
  let h (i : ι) : ∀ y, (u i).arrow.base y ∈ U i := fun y => y.property
  let v (i : ι) := (u i).arrow.HOn ((u i).arrow.base.pieceOpen (h i)) q
  have hv (i : ι) : Function.Bijective (v i) := by
    apply (u i).arrow.bijective_HOn_pieceOpen (h i) (U i).ι.isOpenEmbedding
    · exact (U i).range_ι.ge
    · exact ((u i).isBC_iff_bijective (U i).ι.bijective_mapOs).mp (hu i)
  have e : (fun a i => (u i).H q a) =
      (fun a i => v i (a i)) ∘ (fun s i => ((M.ab.single 0).topRes (U i)).H q s) := by
    funext a i
    exact DFunLike.congr_fun ((u i).arrow.HOn_post ((u i).arrow.base.pieceOpen (h i))
      (show ((TopSite Z).yon (U i)).Hom (Sh.const (TopSite Z) Unit) from
        ⟨fun _ _ => (), fun _ _ _ => Sheets.global_const _ () _⟩) q) a
  rw [e]
  exact (Function.Bijective.piMap hv).comp (H_partition U part (M.ab.single 0) q)

variable {K : Type} [Field K] (f : Z ⟶ Sp K) [Smooth f]

/-- A whole irreducible component with its open subscheme structure. -/
def piece (c : ↥(irreducibleComponents Z)) : Z.Opens :=
  ⟨c.val, (f.isClopen_component_of_smooth c.property).isOpen⟩

theorem partition (x : Z) : ∃! c, x ∈ piece f c := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have h := irreducibleComponent_mem_irreducibleComponents x
  refine ⟨⟨_,h⟩, mem_irreducibleComponent, fun c hc => Subtype.ext ?_⟩
  exact (Scheme.connectedComponent_eq f.isDomain_os c.property hc).symm.trans
    (Scheme.connectedComponent_eq f.isDomain_os h mem_irreducibleComponent)

theorem piece_spec (c : ↥(irreducibleComponents Z)) :
    IsClopen (piece f c : Set Z) ∧ IsClosedImmersion (piece f c).ι ∧
      IsIntegral (piece f c).toScheme := by
  have cl := f.isClopen_component_of_smooth c.property
  have : IrreducibleSpace (piece f c).toScheme := isIrreducible_iff_irreducibleSpace.mp c.property.1
  exact ⟨cl, IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact cl.isClosed),
    ((piece f c).ι ≫ f).isIntegral_of_smooth⟩

include f in
theorem exists_restriction_bc {q : ℤ} {a : M.H q} (ha : a ≠ 0)
    {N : ∀ C : Z.Opens, ModSh.{0,0,0} C.toScheme.𝒪}
    (u : ∀ C : Z.Opens, ModSh.Map C.ι.map𝒪 M (N C)) (hu : ∀ C, (u C).IsBC) :
    ∃ C : Z.Opens, (C : Set Z) ∈ irreducibleComponents Z ∧ IsClopen (C : Set Z) ∧
      IsClosedImmersion C.ι ∧ IsIntegral C.toScheme ∧ (u C).H q a ≠ 0 := by
  by_contra h
  apply ha
  apply (restriction_bijective (piece f) (partition f) (N := fun c => N (piece f c))
    (fun c => u (piece f c)) (fun c => hu (piece f c)) q).injective
  funext c
  change (u (piece f c)).H q a = (u (piece f c)).H q 0
  rw [map_zero]
  by_contra hn
  obtain ⟨cl,ci,integ⟩ := piece_spec f c
  exact h ⟨piece f c,c.property,cl,ci,integ,hn⟩

include f in
/-- Detect the *specified* cohomology class, in any degree, by restriction to
an integral clopen component. No projectivity or quasi-compactness is required. -/
theorem exists_restriction {L : Z.Line} {q : ℤ} {a : L.toMod.H q} (ha : a ≠ 0) :
    ∃ C : Z.Opens, (C : Set Z) ∈ irreducibleComponents Z ∧ IsClopen (C : Set Z) ∧
      IsClosedImmersion C.ι ∧ IsIntegral C.toScheme ∧ (C.ι.map𝒪.mapLine L).H q a ≠ 0 :=
  exists_restriction_bc (M := L.toMod) f ha (N := fun C => (C.ι.lineMap L).toMod)
    (fun C => C.ι.map𝒪.mapLine L) (fun C => C.ι.map𝒪.isBC_mapLine L)

include f in
theorem exists_unit_restriction {q : ℤ} {a : M.H q} (ha : a ≠ 0) :
    ∃ C : Z.Opens, (C : Set Z) ∈ irreducibleComponents Z ∧ IsClopen (C : Set Z) ∧
      IsClosedImmersion C.ι ∧ IsIntegral C.toScheme ∧ (C.ι.map𝒪.unitMod M).H q a ≠ 0 :=
  exists_restriction_bc (M := M) f ha (N := fun C => C.ι.map𝒪.pullMod M)
    (fun C => C.ι.map𝒪.unitMod M) (fun C => C.ι.map𝒪.isBC_unitMod M)

#print axioms H_partition
#print axioms restriction_bijective
#print axioms exists_restriction
#print axioms exists_unit_restriction
end Q478.Power60.Component
