import WholeDetEnumeration
import WholeCurveWindow
import WholeComponent
import PositiveDescendIrred
import PositiveFiberComponent
import PositiveEmbeddingBase
import PositiveSectionTest
import PositiveTargetBase
import OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens
import OAI.NumberTheory.EffectiveVojta.HomogeneousExceptionalEquation

/-! # From §2.1 to an equation-only cut

The positive-dimensional promise is unchanged. We distinguish the single
algorithm of Hypothesis 2.1, which may inspect a section, from the algorithm
on field and equation words used in §5. In particular we do not use a
prescribed-constant solver in the forward reduction. A separate corollary
instantiates the converse from the imported arithmetic theorem. The last
section reduces the geometric input to domination of a positive-dimensional
general-type target from an open of a finite realization, not necessarily
a general-type model of that realization. It suffices to test nodes over K
that have no nontrivial saturated clopen decomposition over K.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open Q478.External Bridge434.Jac OAI.NumberTheory.Vojta.Geometry
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 3800
set_option synthInstance.maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Whole.HypothesisCut

section Geometric
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K}

/- Above a rational point the base change has only one underlying point. -/
omit [IsIntegral X] in
private theorem over_section {L : Type} [Field L] {f : Sp L ⟶ Sp K}
    {Y : Scheme.{0}} {b : Y ⟶ X} {ρ : Y ⟶ Sp L} (sq : IsPullback b ρ π f)
    {x : Sp K ⟶ X} (hx : x ≫ π = 𝟙 _) {y : Y} (hy : b y ∈ Set.range x) :
    y = (sq.lift (f ≫ x) (𝟙 _) (by simp [hx])) (IsLocalRing.closedPoint L) := by
  let z := sq.lift (f ≫ x) (𝟙 _) (by simp [hx])
  have sz : IsPullback f z x b := by
    refine IsPullback.of_bot ?_ (sq.lift_fst ..).symm sq
    unfold z
    rw [sq.lift_snd, hx]
    exact .of_id_snd
  obtain ⟨w,hw⟩ := hy
  obtain ⟨t,_,ht⟩ := Scheme.Pullback.exists_preimage_pullback (f := x) (g := b) w y hw
  rw [← sz.isoPullback_inv_snd, Scheme.Hom.comp_apply] at ht
  exact ht.symm.trans (congrArg (fun u => z u) (Subsingleton.elim ..))

/-- Every nonempty clopen upstairs contains the lift of the same rational
point: its image contains the generic point by flatness and is closed. -/
private theorem clopen_lift {L : Type} [Field L] {f : Sp L ⟶ Sp K}
    {Y : Scheme.{0}} {b : Y ⟶ X} {ρ : Y ⟶ Sp L} (sq : IsPullback b ρ π f)
    [Flat b] [UniversallyClosed b] {x : Sp K ⟶ X} (hx : x ≫ π = 𝟙 _)
    {U : Set Y} (hU : IsClopen U) (hne : U.Nonempty) :
    (sq.lift (f ≫ x) (𝟙 _) (by simp [hx])) (IsLocalRing.closedPoint L) ∈ U := by
  obtain ⟨y,hy⟩ := hne
  obtain ⟨w,hw,he⟩ := Flat.generalizingMap b (genericPoint_specializes (b y))
  have h : genericPoint X ∈ b '' U := ⟨w,hw.mem_open hU.isOpen hy,he⟩
  obtain ⟨u,hu,hu'⟩ := (genericPoint_specializes (x (IsLocalRing.closedPoint K))).mem_closed
    (b.isClosedMap _ hU.isClosed) h
  rwa [← over_section sq hx (y := u) ⟨_,hu'.symm⟩]

omit [IsIntegral X] in
private theorem geometric_of_connected {L : Type} [Field L] [IsAlgClosed L]
    {σ : K →+* L} {Y : Scheme.{0}} {b : Y ⟶ X} {ρ : Y ⟶ Sp L}
    [Smooth π] [QuasiCompact π] (sq : IsPullback b ρ π (Sp.map σ)) [ConnectedSpace Y] :
    GeometricallyIntegral π := by
  have : Smooth ρ := MorphismProperty.of_isPullback sq (by infer_instance)
  have : QuasiCompact ρ := MorphismProperty.of_isPullback sq (by infer_instance)
  have : GeometricallyIrreducible ρ := smooth_geom_irred ρ
  have : GeometricallyIrreducible π := descend_irred sq
  constructor
  intro F _ t Z a p h
  have : IrreducibleSpace Z := GeometricallyIrreducible.geometrically_irreducibleSpace t a p h
  have : Smooth p := MorphismProperty.of_isPullback h (by infer_instance)
  exact p.isIntegral_of_smooth

/-- Thus an integral, smooth, quasi-compact non-geometrically integral input
in the enlarged domain of `CutsTarget` cannot have a rational point. -/
theorem geometric_of_rational [Smooth π] [QuasiCompact π]
    (x : Sp K ⟶ X) (hx : x ≫ π = 𝟙 _) : GeometricallyIntegral π := by
  let L := AlgebraicClosure K
  let f := Sp.map (algebraMap K L)
  have sq := IsPullback.of_hasPullback π f
  have : IsIntegralHom f := by
    apply IsIntegralHom.SpecMap_iff.mpr
    exact fun y : L => Algebra.IsIntegral.isIntegral (R := K) y
  have : Flat f := by
    apply HasRingHomProperty.Spec_iff.mpr
    change RingHom.Flat (algebraMap K L)
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have : Nonempty ↥(pullback π f) :=
    ⟨(sq.lift (f ≫ x) (𝟙 _) (by simp [hx])) (IsLocalRing.closedPoint L)⟩
  have : PreconnectedSpace ↥(pullback π f) := by
    apply preconnectedSpace_iff_clopen.mpr
    intro U hU
    by_cases h : U.Nonempty
    · right
      by_contra hn
      exact clopen_lift sq hx hU.compl (Set.nonempty_compl.mpr hn) (clopen_lift sq hx hU h)
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)
  have : ConnectedSpace ↥(pullback π f) := ⟨inferInstance⟩
  exact geometric_of_connected sq

omit [IsIntegral X] in
/-- In dimension zero the geometric branch really is the base point.  The
étale diagonal is nonempty and clopen in the integral self-product. -/
theorem isIso_of_dim_le_zero [Smooth π] [IsSeparated π] [QuasiCompact π]
    [GeometricallyIntegral π] (hd : topologicalKrullDim X ≤ 0) : IsIso π := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have : Etale π := by
    apply Scheme.Hom.etale_iff_forall_etaleAt.mpr
    intro x
    apply (π.smoothAt x).etaleAt
    rw [← π.rdim_eq_dim x] at hd
    simpa using hd
  have := LocallyOfFiniteType.isLocallyNoetherian π
  let d := pullback.diagonal π
  have : IsIntegral (pullback π π) := inferInstance
  have : Surjective d := by
    constructor
    intro y
    have hn : genericPoint ↥(pullback π π) ∈ Set.range d :=
      (genericPoint_specializes (d (genericPoint X))).mem_open d.isOpenMap.isOpen_range
        (Set.mem_range_self _)
    exact (genericPoint_specializes y).mem_closed d.isClosedMap.isClosed_range hn
  have : Mono π := (pullback.isIso_diagonal_iff π).mp (Flat.isIso_of_surjective_of_mono d)
  exact Flat.isIso_of_surjective_of_mono π
end Geometric

section ChartTest
variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
  {α : K} {e : ProjectiveEmbedding π} {ps : List Poly}

private theorem complex_patch {Y : Scheme.{0}} {b : Y ⟶ X} {ρ : Y ⟶ Sp ℂ}
    {σ : K →+* ℂ} (sq : IsPullback b ρ π (Sp.map σ))
    (hq : EqProjective.Encodes (e.n,ps) α e) (i : Fin e.n) :
    PatchLocus (σ α) (EqProjective.chart (e.n,ps) i.val) =
      {z | ∃ y : Y.pt ℂ, ρ.pt y = Sp.pt (RingHom.id ℂ) ∧
        y.support ∈ ((embeddingBase sq e).patch i).U ∧
          ((embeddingBase sq e).patch i).ev y = z} := by
  let := σ.toAlgebra
  ext z
  change (EqProjective.chart (e.n,ps) i.val).Holds (algebraMap K ℂ α) (List.ofFn z) ↔ _
  rw [(hq.chart i).2]
  have key (y : Y.pt ℂ) : ((embeddingBase sq e).patch i).ev y = (e.patch i).ev (b.pt y) :=
    funext (embeddingBase_ev sq e i y)
  constructor
  · rintro ⟨x,hx,hu,hz⟩
    let y : Y.pt ℂ := ⟨sq.lift x.hom (Sp.map (RingHom.id ℂ))
      (by rw [Sp.map_id,Category.id_comp]; exact congrArg Scheme.pt.hom hx)⟩
    have hy : b.pt y = x := Scheme.pt.ext (sq.lift_fst ..)
    refine ⟨y,Scheme.pt.ext (sq.lift_snd ..),?_,?_⟩
    · rw [embeddingBase_patch]
      change b y.support ∈ (e.patch i).U
      rwa [← Scheme.pt.support_pt,hy]
    · rw [key,hy]
      exact List.ofFn_injective hz
  · rintro ⟨y,hy,hu,rfl⟩
    refine ⟨b.pt y,?_,?_,?_⟩
    · apply Scheme.pt.ext
      change y.hom ≫ b ≫ π = Sp.map σ
      have hw : y.hom ≫ ρ = Sp.map (RingHom.id ℂ) := congrArg Scheme.pt.hom hy
      rw [sq.w,← Category.assoc,hw,Sp.map_id,Category.id_comp]
    · rw [embeddingBase_patch] at hu
      rw [Scheme.pt.support_pt]
      exact hu
    · rw [key]; rfl

private theorem analytic_patch {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ}
    [LocallyOfFiniteType ρ] [IsIntegral Y] (P : Patch ρ) [Nonempty P.U] :
    _root_.IsPreconnected {z | ∃ y : Y.pt ℂ, ρ.pt y = Sp.pt (RingHom.id ℂ) ∧
      y.support ∈ P.U ∧ P.ev y = z} := by
  let s := Sp.pt (RingHom.id ℂ)
  have hc : ConnectedSpace ((P.U.ι ≫ ρ).An s) :=
    ((P.U.ι ≫ ρ).connected_an_iff s).mpr inferInstance
  have h : _root_.IsPreconnected (ρ.anSupport s ⁻¹' (P.U : Set Y)) := by
    rw [← P.U.range_ι, ← P.U.ι.range_an_support (π := P.U.ι ≫ ρ) (π' := ρ) (s := s) rfl]
    exact isPreconnected_range (P.U.ι.continuous_an rfl)
  have ht : ContinuousOn (fun x : ρ.An s => P.ev x.val) (ρ.anSupport s ⁻¹' (P.U : Set Y)) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_pi.mpr fun j =>
      (Scheme.pt.continuousAt_eval (x := x.val) (P.reg j _ hx)).comp
        continuous_subtype_val.continuousAt
  convert h.image _ ht using 1
  ext z
  exact ⟨fun ⟨y,hy,hu,hz⟩ => ⟨⟨y,hy⟩,hu,hz⟩,fun ⟨y,hu,hz⟩ => ⟨y.val,y.property,hu,hz⟩⟩

/-- A *single* nonempty standard chart suffices, since a flat pullback of
this dense open is dense. This test is independent of the chosen root. -/
theorem chart_test_iff [IsIntegral X] [Smooth π] [QuasiCompact π]
    (σ : K →+* ℂ) (hq : EqProjective.Encodes (e.n,ps) α e) (i : Fin e.n)
    (hu : ((e.patch i).U : Set X).Nonempty) :
    _root_.IsPreconnected (PatchLocus (σ α) (EqProjective.chart (e.n,ps) i.val)) ↔
      GeometricallyIntegral π := by
  let := σ.toAlgebra
  let f := Sp.map σ
  let b := pullback.fst π f
  let ρ := pullback.snd π f
  have sq := IsPullback.of_hasPullback π f
  let P := (embeddingBase sq e).patch i
  have : Flat f := by
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K ℂ)
  have : Surjective f := ⟨fun x => ⟨IsLocalRing.closedPoint ℂ,Subsingleton.elim ..⟩⟩
  have hP : P.U = b ⁻¹ᵁ (e.patch i).U := embeddingBase_patch sq e i
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := b.surjective x
  have : Nonempty ↥(pullback π f) := ⟨y⟩
  have : Nonempty P.U := ⟨⟨y,by rw [hP]; change b y ∈ (e.patch i).U; rwa [hy]⟩⟩
  have : Smooth ρ := MorphismProperty.of_isPullback sq (by infer_instance)
  rw [complex_patch sq hq i]
  constructor
  · intro h
    have hp := (patch_preconnected P (Sp.pt (RingHom.id ℂ)) h).closure
    have hd : Dense (P.U : Set ↥(pullback π f)) := by
      intro z
      obtain ⟨w,hw,he⟩ := Flat.generalizingMap b (genericPoint_specializes (b z))
      apply hw.mem_closed isClosed_closure
      apply subset_closure
      rw [hP]
      change b w ∈ (e.patch i).U
      rw [he]
      exact (genericPoint_specializes x).mem_open (e.patch i).U.isOpen hx
    rw [hd.closure_eq] at hp
    have : PreconnectedSpace ↥(pullback π f) := ⟨hp⟩
    have : ConnectedSpace ↥(pullback π f) := ⟨inferInstance⟩
    exact geometric_of_connected sq
  · intro hg
    have : IsIntegral (pullback π f) := hg.geometrically_isIntegral f b ρ sq
    exact analytic_patch P
end ChartTest

/-- The positive exponent, a Jacobian block and a coefficient table on all
standard charts. The first nonempty chart is read from the same table as
all the others. Missing entries stand for zero. -/
abbrev SectionWord := ℕ × List Poly × List (List Poly)

section Sections
open MvPolynomial OAI.NumberTheory.Transcendence.LineBundle
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K}
    {α : K} {c : Coeff} {q : EqProjective} {e : ProjectiveEmbedding π}

def row (α : K) (n r : ℕ) (l : List Poly) (j : Fin r) :=
  (l[j.val]?.getD []).val α n

def checks (α : K) (c : Coeff) (q : EqProjective) (w : SectionWord) : Prop :=
  0 < w.1 ∧ w.2.1 ∈ (equationFixed (c,q)).2.2.2 ∧
    GlueTest (selectedIdeal α c q) w.1 ((equationFixed (c,q)).2.2.1 * w.1 + 1)
      (fun j : Fin w.2.1.length => (w.2.1.get j).val α q.1)
      (row α q.1 w.2.1.length (w.2.2[patchIndex c q]?.getD []))
      (fun i => row α q.1 w.2.1.length (w.2.2[i.val]?.getD []))

/-- Meaning of the section input, in the local polynomial representation.
The same nonzero rational section is regular everywhere and has the given
coordinates on each nonempty chart, not merely on the chosen one. -/
def Describes (α : K) (c : Coeff) (q : EqProjective) (e : ProjectiveEmbedding π)
    (w : SectionWord) (s : X.Fn) : Prop :=
  letI := π.spFn.toAlgebra
  let t := (equationFixed (c,q)).2.2.1
  0 < w.1 ∧ w.2.1 ∈ (equationFixed (c,q)).2.2.2 ∧
    ∃ v : Fin w.2.1.length → X.Raw,
      (canonical π * pullLine e ^ t).Generates v ∧ s ≠ 0 ∧
      (∀ x, (canonical π ^ w.1 / pullLine e).Regular x s) ∧
      (∃ i : Fin e.n, patchIndex c q = i.val ∧ ∃ a : X.Fn, a ≠ 0 ∧
        ∀ j, aeval ((e.patch i).ev X.ptFn) ((w.2.1.get j).val α e.n) = a * X.atGen (v j)) ∧
      ∀ i : Fin e.n, Nonempty (e.patch i).U →
        s * genericCoords e i ^ (t * w.1 + 1) =
          ∑ j, aeval ((e.patch i).ev X.ptFn)
            (row α e.n w.2.1.length (w.2.2[i.val]?.getD []) j) * X.atGen (v j) ^ w.1

def Presents (α : K) (c : Coeff) (q : EqProjective) (e : ProjectiveEmbedding π)
    (w : SectionWord) : Prop := ∃ s, Describes α c q e w s

private theorem block_data [NumberField K] [Smooth π] {ps : List Poly}
    (hc : c.Represents α) (hq : EqProjective.Encodes (e.n,ps) α e)
    (i : Fin e.n) (hi : patchIndex c (e.n,ps) = i.val) [Nonempty (e.patch i).U]
    (p : List Poly) (hp : p ∈ (equationFixed (c,(e.n,ps))).2.2.2)
    (hn : ∃ f ∈ p, f.eval (π.spFn α) ((e.patch i).coord X.ptFn) ≠ 0) :
    letI := π.spFn.toAlgebra
    ∃ (v : Fin p.length → X.Raw) (a : X.Fn),
      (canonical π * pullLine e ^ (equationFixed (c,(e.n,ps))).2.2.1).Generates v ∧
      a ≠ 0 ∧ ∀ j, aeval ((e.patch i).ev X.ptFn) ((p.get j).val α e.n) = a * X.atGen (v j) := by
  let := π.spFn.toAlgebra
  obtain ⟨r,v,hv,_,hall⟩ := generic_blocks (equationFixed_valid hc hq) i hi
  obtain ⟨a,ha,he⟩ := hall p hp hn
  have hr : p.length = r := by simpa using congrArg List.length he
  subst r
  refine ⟨v,a,hv,ha,fun j => ?_⟩
  have h := congrArg (fun l : List X.Fn => l[j.val]?) he
  simp only [List.getElem?_map,List.getElem?_ofFn,j.isLt,↓reduceDIte,
    List.getElem?_eq_getElem j.isLt, Option.map_some,Option.some.injEq] at h
  change (p.get j).eval (algebraMap K X.Fn α) (List.ofFn ((e.patch i).ev X.ptFn)) = _ at h
  rwa [Poly.eval_ofFn] at h

omit [IsIntegral X] in
private theorem twist (L H : X.Line) (t m : ℕ) :
    (L * H ^ t) ^ m / H ^ (t*m+1) = L ^ m / H := by
  rw [mul_pow,← pow_mul,pow_succ,mul_comm (H ^ (t*m)),mul_div_mul_right_eq_div]

theorem presents_of_checks [NumberField K] [Smooth π] (hc : c.Represents α)
    (hq : q.Encodes α e) {w : SectionWord} (h : checks α c q w) : Presents α c q e w := by
  obtain ⟨n,ps⟩ := q
  have he : n = e.n := hq.1
  subst n
  let := π.spFn.toAlgebra
  obtain ⟨i,hi,hu⟩ := patchIndex_correct hc hq
  have hu' : Nonempty (e.patch i).U := by simpa using hu
  obtain ⟨hm,hp,hg⟩ := h
  rw [selectedIdeal_eq hc hq i hi] at hg
  let t := (equationFixed (c,(e.n,ps))).2.2.1
  let B := fun j : Fin w.2.1.length => (w.2.1.get j).val α e.n
  let b := fun i : Fin e.n => row α e.n w.2.1.length (w.2.2[i.val]?.getD [])
  have hg' := (glueTest_iff (e.patch i) w.1 (t*w.1+1) B _ b).mp hg
  have hn : ∃ f ∈ w.2.1, f.eval (π.spFn α) ((e.patch i).coord X.ptFn) ≠ 0 := by
    by_contra! hz
    obtain ⟨z,hz',he',_⟩ := hg'
    apply hz'
    rw [he']
    apply Finset.sum_eq_zero
    intro j _
    have h0 := hz _ (List.get_mem w.2.1 j)
    change (w.2.1.get j).eval (algebraMap K X.Fn α) (List.ofFn ((e.patch i).ev X.ptFn)) = 0 at h0
    rw [Poly.eval_ofFn] at h0
    change aeval ((e.patch i).ev X.ptFn) (B j) = 0 at h0
    rw [h0,zero_pow hm.ne',mul_zero]
  obtain ⟨v,a,hv,ha,he'⟩ := block_data hc hq i hi w.2.1 hp hn
  obtain ⟨s,hs,_,hb⟩ := (glue_scalar_iff ((e.patch i).ev X.ptFn) B (fun j => X.atGen (v j))
    ha he' (genericCoords e) i ((generic_mem e i).mp hu')
    (congrFun (generic_ratio e i hu')) w.1 (t*w.1+1) _ b).mp hg'
  have hrep (l : Fin e.n) (hl : Nonempty (e.patch l).U) :
      s * genericCoords e l ^ (t*w.1+1) =
        ∑ j, aeval ((e.patch l).ev X.ptFn) (b l j) * X.atGen (v j) ^ w.1 := by
    rw [generic_ratio e l hl]
    exact hb l ((generic_mem e l).mp hl)
  refine ⟨s,hm,hp,v,hv,hs,?_,⟨i,hi,a,ha,he'⟩,hrep⟩
  rw [← twist (canonical π) (pullLine e) t w.1]
  exact regular_of_patch_polynomials e hv (pullCoords_generates e)
    (fun l x hx => (pullCoords_mem_chart e l x).mp hx) (fun l hl => ⟨b l,hrep l hl⟩)

private theorem row_surj [NumberField K] (hc : c.Represents α) (n r : ℕ) :
    Function.Surjective (row α n r) := by
  intro a
  choose v hv using fun j => Poly.val_surjective hc n (a j)
  exact ⟨List.ofFn v,funext fun j => by simp [row,j.isLt,hv]⟩

/-- The ideal test is also complete on *each* such section word. -/
theorem checks_iff_presents [NumberField K] [Smooth π] (hc : c.Represents α)
    (hq : q.Encodes α e) (w : SectionWord) : checks α c q w ↔ Presents α c q e w := by
  refine ⟨presents_of_checks hc hq,?_⟩
  obtain ⟨n,ps⟩ := q
  have he : n = e.n := hq.1
  subst n
  let := π.spFn.toAlgebra
  rintro ⟨s,hm,hp,v,_,hs,_,⟨i,hi,a,ha,hv⟩,hb⟩
  obtain ⟨j,hj,hu⟩ := patchIndex_correct hc hq
  have hij : j = i := Fin.ext (hj.symm.trans hi)
  subst j
  have hn : Nonempty (e.patch i).U := by simpa using hu
  let B := fun j : Fin w.2.1.length => (w.2.1.get j).val α e.n
  let b := fun i : Fin e.n => row α e.n w.2.1.length (w.2.2[i.val]?.getD [])
  let t := (equationFixed (c,(e.n,ps))).2.2.1
  refine ⟨hm,hp,?_⟩
  rw [selectedIdeal_eq hc hq i hi,hi]
  refine (glueTest_iff (e.patch i) w.1 (t*w.1+1) B (b i) b).mpr ?_
  refine (glue_scalar_iff ((e.patch i).ev X.ptFn) B (fun j => X.atGen (v j))
    ha hv (genericCoords e) i ((generic_mem e i).mp hn)
    (congrFun (generic_ratio e i hn)) w.1 (t*w.1+1) (b i) b).mpr ⟨s,hs,hb i hn,?_⟩
  intro l hl
  have hu' := (generic_mem e l).mpr hl
  have h := hb l hu'
  rw [generic_ratio e l hu'] at h
  exact h

/-- Every given nonzero regular rational section, with its *original* m,
has a finite word. No algorithm is asked to read an abstract field. -/
theorem encode_regular [NumberField K] [Smooth π] (hc : c.Represents α)
    (hq : q.Encodes α e) {m : ℕ} (hm : 0 < m) {s : X.Fn} (hs : s ≠ 0)
    (hr : ∀ x, (canonical π ^ m / pullLine e).Regular x s) :
    ∃ w, w.1 = m ∧ Describes α c q e w s := by
  obtain ⟨n,ps⟩ := q
  have he : n = e.n := hq.1
  subst n
  let := π.spFn.toAlgebra
  obtain ⟨i,hi,hu⟩ := patchIndex_correct hc hq
  have : Nonempty (e.patch i).U := by simpa using hu
  obtain ⟨_,_,_,⟨p,hp,hn⟩,_⟩ := generic_blocks (equationFixed_valid hc hq) i hi
  obtain ⟨v,a,hv,ha,he'⟩ := block_data hc hq i hi p hp hn
  let t := (equationFixed (c,(e.n,ps))).2.2.1
  have hr' := hr
  rw [← twist (canonical π) (pullLine e) t m] at hr'
  choose! b hb using patch_polynomials_of_regular e hv (pullCoords_generates e) hr'
  choose u hu using fun j => row_surj hc e.n p.length (b j)
  refine ⟨(m,p,List.ofFn u),rfl,hm,hp,v,hv,hs,hr,⟨i,hi,a,ha,he'⟩,?_⟩
  intro l hl
  have heq : row α e.n p.length ((List.ofFn u)[l.val]?.getD []) = b l := by simp [hu]
  change s * genericCoords e l ^ (t*m+1) =
    ∑ j, aeval ((e.patch l).ev X.ptFn)
      (row α e.n p.length ((List.ofFn u)[l.val]?.getD []) j) * X.atGen (v j) ^ m
  rw [heq]
  exact hb l hl

/-- Generic value of this actual Mathlib sheaf section, not just a dimension test. -/
def sectionValue {L : X.Line} (s : Γ(Bridge.sheaf L, ⊤)) : X.Fn :=
  X.atGen (Line.sections L s).val

private theorem sectionValue_ne {L : X.Line} {s : Γ(Bridge.sheaf L, ⊤)} :
    sectionValue (L := L) s ≠ 0 ↔ s ≠ 0 := by
  apply not_congr
  refine ⟨fun h => (Line.sections L).injective (Subtype.ext ?_),fun h => ?_⟩
  · exact (Line.sections L s).property.eq_of_atGen_eq (Line.sections L 0).property h
  · subst s; rfl

theorem encode_section [NumberField K] [Smooth π] (hc : c.Represents α)
    (hq : q.Encodes α e) {m : ℕ} (hm : 0 < m)
    (s : Γ(Bridge.sheaf (canonical π ^ m / pullLine e), ⊤)) (hs : s ≠ 0) :
    ∃ w, w.1 = m ∧ Describes α c q e w (sectionValue (L := canonical π ^ m / pullLine e) s) :=
  encode_regular hc hq hm (sectionValue_ne.mpr hs)
    (fun x => ((Line.sections _ s).property x).regular)

theorem Presents.section {w : SectionWord} (h : Presents α c q e w) : 0 < w.1 ∧
    ∃ s : Γ(Bridge.sheaf (canonical π ^ w.1 / pullLine e), ⊤), s ≠ 0 ∧
      Describes α c q e w (sectionValue (L := canonical π ^ w.1 / pullLine e) s) := by
  obtain ⟨r,h⟩ := h
  obtain ⟨hm,_,_,_,hr,hreg,_⟩ := id h
  obtain ⟨u,hu,he⟩ := regular_everywhere_iff.mp hreg
  let L := canonical π ^ w.1 / pullLine e
  obtain ⟨s,hs⟩ := (Line.sections L).surjective ⟨u,hu⟩
  have hval : sectionValue (L := L) s = r := (congrArg (fun a => X.atGen a.val) hs).trans he
  refine ⟨hm,s,sectionValue_ne.mp (hval ▸ hr),?_⟩
  rwa [hval]

/-- Every actual section, over an arbitrary number field, has a full input
word. No primitive element, equations or valid row table are assumed. -/
theorem exists_input [NumberField K] [Smooth π] (e : ProjectiveEmbedding π) {m : ℕ}
    (hm : 0 < m) (s : Γ(Bridge.sheaf (canonical π ^ m / pullLine e), ⊤)) (hs : s ≠ 0) :
    ∃ (α : K) (c : Coeff) (q : EqProjective) (w : SectionWord),
      c.Represents α ∧ q.Encodes α e ∧ w.1 = m ∧ checks α c q w ∧
      Describes α c q e w (sectionValue (L := canonical π ^ m / pullLine e) s) := by
  obtain ⟨α,hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨c,hc⟩ := surjective_decodeCoeff (minpoly ℚ α)
  have rep : Coeff.Represents c α := ⟨hc,hα⟩
  have := isProper_of_projective e.projective
  obtain ⟨q,hq⟩ := EqProjective.exists_encodes e rep
  obtain ⟨w,hw,desc⟩ := encode_section rep hq hm s hs
  exact ⟨α,c,q,w,rep,hq,hw,(checks_iff_presents rep hq w).mpr ⟨_,desc⟩,desc⟩

/-- The search promise is intrinsic; it does not depend on which hyperplane
or encoding was chosen. No properness instance needs to be supplied. -/
theorem exists_checks_iff_big [NumberField K] [Smooth π] (hc : c.Represents α)
    (hq : q.Encodes α e) : (∃ w, checks α c q w) ↔ Big (canonical π) := by
  have := isProper_of_projective e.projective
  have := (pullLine_ample e).compactSpace
  have := (pullLine_ample e).isSeparated
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨hm,s,hn,_⟩ := (presents_of_checks hc hq hw).section
    exact big_of_eff_div (pullLine_ample e) hm (eff_of_nonzero_section π _ s hn)
  · intro hbig
    obtain ⟨m,hm,hsec⟩ := hbig.exists_eff_div (pullLine e)
    obtain ⟨r,hr,hreg⟩ := eff_iff_regular.mp hsec
    obtain ⟨w,_,hw⟩ := encode_regular hc hq hm hr hreg
    exact ⟨w,(checks_iff_presents hc hq w).mpr ⟨r,hw⟩⟩

/-- Findable already for the particular hyperplane of the input embedding,
regardless of which ample line was used to witness bigness. -/
theorem exists_checks [NumberField K] [Smooth π] [IsProper π] (hc : c.Represents α)
    (hq : q.Encodes α e) {H : X.Line} (ha : H.IsAmple) {m : ℕ} (hm : 0 < m)
    (s : Γ(Bridge.sheaf (canonical π ^ m / H), ⊤)) (hs : s ≠ 0) :
    ∃ w, checks α c q w := by
  have := (pullLine_ample e).compactSpace
  have := (pullLine_ample e).isSeparated
  exact (exists_checks_iff_big hc hq).mpr
    (big_of_eff_div ha hm (eff_of_nonzero_section π _ s hs))
end Sections

section Output
open OAI.NumberTheory.Vojta
variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {α : K} {c : Coeff} {q : EqProjective} {e : ProjectiveEmbedding π}

/-- The closed output need not be principal. It is given by a finite list
of equations on each standard affine chart, with no degree bound. -/
def ClosedCode (α : K) (e : ProjectiveEmbedding π) (Z : Set X) (l : List (List Poly)) : Prop :=
  ∀ i : Fin e.n, ∀ {F : Type} [Field F] [Algebra K F] (x : X.pt F),
    π.pt x = Sp.pt (algebraMap K F) → x.support ∈ (e.patch i).U →
    (x.support ∈ Z ↔ ∀ p ∈ l[i.val]?.getD [],
      p.eval (algebraMap K F α) ((e.patch i).coord x) = 0)

theorem closedCode_exists [NumberField K] [LocallyOfFiniteType π] [QuasiCompact π]
    (hc : c.Represents α) (e : ProjectiveEmbedding π) (Z : Set X) (hz : IsClosed Z) :
    ∃ l, ClosedCode α e Z l := by
  choose r hr using fun i => (e.patch i).exists_equations_code hc Z hz
  refine ⟨List.ofFn r,fun i F _ _ x hx hu => ?_⟩
  simpa using hr i x hx hu

def Exceptional (α : K) (e : ProjectiveEmbedding π) (l : List (List Poly)) : Prop :=
  ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
    (∀ y : Sp K ⟶ X, y ≫ π = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z) ∧ ClosedCode α e Z l

/-- Intermediate specification before the separate normalized-vector consequence. -/
def Single (α : K) (e : ProjectiveEmbedding π) (p : Poly) : Prop :=
  (∃ D : ℕ, ∀ t ∈ p, t.1.length = D) ∧
  ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
    (∀ y : Sp K ⟶ X, y ≫ π = 𝟙 _ →
      supp (spMap (algebraMap K (AlgebraicClosure K)) ≫ y) ∈ Z) ∧
    ∀ {F : Type} [Field F] (x : X.pt F) (u : Fin e.n → F), e.HasCoordinates x u →
      (x.support ∈ Z ↔ p.eval ((π.pt x).toRingHom α) (List.ofFn u) = 0)

private theorem lengths (p : Poly) (i : ℕ) :
    ∀ t ∈ p.homogenizeAndExtend i, t.1.length = p.maxLength + 1 := by
  intro t ht
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  simp only [List.length_append,List.length_replicate,List.length_singleton]
  have := Poly.le_maxLength ha
  omega

def candidates (c : Coeff) (q : EqProjective) (l : List (List Poly)) : List Poly :=
  l[patchIndex c q]?.getD []

def viable (α : K) (c : Coeff) (q : EqProjective) (p : Poly) : Prop :=
  p.val α q.1 ∉ selectedIdeal α c q

variable [NumberField K] [IsIntegral X] {l : List (List Poly)}

private theorem gen_test {ps : List Poly} (hc : c.Represents α)
    (hq : EqProjective.Encodes (e.n,ps) α e) (i : Fin e.n)
    (hi : patchIndex c (e.n,ps) = i.val) [Nonempty (e.patch i).U] (p : Poly) :
    viable α c (e.n,ps) p ↔ p.eval (π.spFn α) ((e.patch i).coord X.ptFn) ≠ 0 := by
  let := π.spFn.toAlgebra
  unfold viable
  rw [selectedIdeal_eq hc hq i hi,generic_kernel]
  change _ ↔ p.eval (algebraMap K X.Fn α) (List.ofFn ((e.patch i).ev X.ptFn)) ≠ 0
  rw [Poly.eval_ofFn]; rfl

/-- A proper closed set misses the generic point of the chosen dense chart. -/
theorem Exceptional.choose (h : Exceptional α e l) (hc : c.Represents α) (hq : q.Encodes α e) :
    ∃ p ∈ candidates c q l, viable α c q p := by
  obtain ⟨n,ps⟩ := q
  have he : n = e.n := hq.1
  subst n
  let := π.spFn.toAlgebra
  obtain ⟨i,hi,hu⟩ := patchIndex_correct hc hq
  have : Nonempty (e.patch i).U := by simpa using hu
  have hη : X.ptFn.support ∈ (e.patch i).U := by
    rw [X.support_ptFn]; exact ((genericPoint_spec X).mem_open_set_iff (e.patch i).U.isOpen).mpr (by simpa using hu)
  obtain ⟨Z,hz,hn,_,hl⟩ := h
  by_contra! h0
  apply hn
  have hz' : X.ptFn.support ∈ Z := (hl i X.ptFn π.pt_ptFn_sp hη).mpr fun p hp => by
    apply of_not_not
    exact fun he => h0 p (by unfold candidates; rwa [hi]) ((gen_test hc hq i hi p).mpr he)
  rw [X.support_ptFn] at hz'
  exact Set.eq_univ_of_forall fun x => (genericPoint_specializes x).mem_closed hz hz'

/-- Enlarge the output, not the hypothesis: retain just one nonvanishing
polynomial and add the boundary of its chart by homogenizing and multiplying. -/
theorem Exceptional.single (h : Exceptional α e l) (hc : c.Represents α) (hq : q.Encodes α e)
    {p : Poly} (hp : p ∈ candidates c q l) (hv : viable α c q p) :
    Single α e (p.homogenizeAndExtend (patchIndex c q)) := by
  obtain ⟨n,ps⟩ := q
  have he : n = e.n := hq.1
  subst n
  obtain ⟨i,hi,hu⟩ := patchIndex_correct hc hq
  have : Nonempty (e.patch i).U := by simpa using hu
  unfold candidates at hp
  rw [hi] at hp ⊢
  let P := e.patch i
  refine ⟨⟨_,lengths p i.val⟩,((P.outside α p : Set X)ᶜ),
    (P.outside α p).isOpen.isClosed_compl,?_,?_,?_⟩
  · let := π.spFn.toAlgebra
    have hη : X.ptFn.support ∈ P.U := by
      rw [X.support_ptFn]; exact ((genericPoint_spec X).mem_open_set_iff P.U.isOpen).mpr (by simpa using hu)
    have hout := (P.mem_outside α p π.pt_ptFn_sp).mpr ⟨hη,(gen_test hc hq i hi p).mp hv⟩
    intro hZ
    exact (show X.ptFn.support ∈ ((P.outside α p : Set X)ᶜ) by rw [hZ]; trivial) hout
  · obtain ⟨Z,_,_,hr,hl⟩ := h
    intro y hy
    let x : X.pt K := ⟨y⟩
    have hx : π.pt x = Sp.pt (algebraMap K K) := by
      apply Scheme.pt.ext
      change y ≫ π = Sp.map (RingHom.id K)
      rw [hy,Sp.map_id]
    change (x.map (algebraMap K (AlgebraicClosure K))).support ∈ _
    rw [Scheme.pt.support_map]
    intro hout
    obtain ⟨hu',hne⟩ := (P.mem_outside α p hx).mp hout
    exact hne ((hl i x hx hu').mp (hr y hy) p hp)
  · intro F _ x u hx
    have hcut := (e.cuts_homogenizeAndExtend α i p).2 x u (standard_coordinates_iff.mp hx)
    rw [List.forall_mem_singleton] at hcut
    rw [Poly.eval_ofFn']
    exact hcut

def oneWord : Poly := [([],[(1,1)])]

omit [NumberField K] in
theorem single_of_not_geometric [Smooth π] [QuasiCompact π] (α : K)
    (e : ProjectiveEmbedding π) (h : ¬ GeometricallyIntegral π) : Single α e oneWord := by
  refine ⟨⟨0,by simp [oneWord]⟩,∅,isClosed_empty,Set.empty_ne_univ,
    fun x hx => (h (geometric_of_rational x hx)).elim,?_⟩
  intro F _ x u _
  simp [oneWord,Poly.eval,Coeff.eval]

omit [NumberField K] [IsIntegral X] in
/-- Necessity, not a limitation of the search algorithm. Over the base point
there cannot be any proper closed output containing all rational points. -/
theorem Single.positive [Smooth π] [GeometricallyIntegral π] {p : Poly}
    (h : Single α e p) : 0 < topologicalKrullDim X := by
  have := isProper_of_projective e.projective
  by_contra! hd
  have := isIso_of_dim_le_zero (π := π) hd
  obtain ⟨_,Z,_,hne,rat,_⟩ := h
  apply hne
  apply Set.eq_univ_of_forall
  intro x
  have : Function.Injective π := π.homeomorph.injective
  exact this.subsingleton.elim _ x ▸ rat (inv π) (IsIso.inv_hom_id π)
end Output

/-! ## Effective coefficient field

Choose any root of the input minimal polynomial. Only the two ideal tests
are transported; there is no need to compute a scheme, or an isomorphism
between embeddings of schemes, from the code. -/
section Transport
open MvPolynomial
variable {K L : Type} [Field K] [Field L] {σ : Type} {α : K} {β : L}

private theorem map_val (f : K →+* L) (α : K) (n : ℕ) (p : Poly) :
    map f (p.val α n) = p.val (f α) n := by
  simp only [Poly.val,decodePoly,map_list_sum,List.map_map,Function.comp_def,map_mul,
    map_C,Coeff.map_eval,map_list_prod,apply_dite (map f),map_X,map_zero]

private theorem map_selected (f : K →+* L) (α : K) (c : Coeff) (q : EqProjective) :
    (selectedIdeal α c q).map (map f) = selectedIdeal (f α) c q := by
  unfold selectedIdeal
  rw [Ideal.map_span]
  congr 1
  ext p
  simp only [Set.mem_image,Set.mem_ofPred_eq,List.mem_map]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(map_val ..).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,map_val ..⟩

private theorem mapped_mem (f : K →+* L) (hf : Function.Surjective f)
    (I : Ideal (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    map f p ∈ I.map (map f) ↔ p ∈ I := by
  rw [Ideal.mem_map_iff_of_surjective _ (map_surjective f hf)]
  exact ⟨fun ⟨x,hx,he⟩ => map_injective f f.injective he ▸ hx,fun h => ⟨_,h,rfl⟩⟩

private theorem mapped_rad (f : K →+* L) (hf : Function.Surjective f)
    (I : Ideal (MvPolynomial σ K)) (i : σ) (p : MvPolynomial (Option σ) K) :
    map f p ∈ ((I.map (map f)).map (rename some) + Ideal.span {X (some i) * X none - 1}).radical ↔
    p ∈ (I.map (rename some) + Ideal.span {X (some i) * X none - 1}).radical := by
  have comm : (I.map (rename some)).map (map f) = (I.map (map f)).map (rename some) := by
    change (I.map (rename (@some σ)).toRingHom).map (map f) =
      (I.map (map f)).map (rename (@some σ)).toRingHom
    rw [Ideal.map_map,Ideal.map_map]
    exact congrArg (fun g => I.map g) (RingHom.ext fun p => map_rename f some p)
  let J : Ideal (MvPolynomial (Option σ) K) :=
    I.map (rename some) + Ideal.span {X (some i) * X none - 1}
  have he : J.map (map f) = (I.map (map f)).map (rename some) +
      Ideal.span {X (some i) * X none - 1} := by
    unfold J
    rw [Ideal.add_eq_sup,Ideal.add_eq_sup,Ideal.map_sup,comm,Ideal.map_span,Set.image_singleton]
    simp
  rw [← he]
  change (∃ n : ℕ, map f p ^ n ∈ J.map (map f)) ↔ ∃ n : ℕ, p ^ n ∈ J
  exact exists_congr fun n => by rw [← map_pow,mapped_mem f hf]

private theorem mapped_glue (f : K →+* L) (hf : Function.Surjective f)
    (I : Ideal (MvPolynomial σ K)) {r : ℕ} (m d : ℕ) (B a : Fin r → MvPolynomial σ K)
    (b : σ → Fin r → MvPolynomial σ K) :
    GlueTest (I.map (map f)) m d (fun j => map f (B j)) (fun j => map f (a j))
      (fun i j => map f (b i j)) ↔ GlueTest I m d B a b := by
  have eq (i : σ) : map f (gluePolynomial i m d B a (b i)) =
      gluePolynomial i m d (fun j => map f (B j)) (fun j => map f (a j))
        (fun j => map f (b i j)) := by
    simp only [gluePolynomial,map_sub,map_sum,map_mul,map_pow,map_rename,map_bind₁,map_X]
  unfold GlueTest
  refine and_congr (not_congr ?_) (forall_congr' fun i => ?_)
  · simpa only [map_sum,map_mul,map_pow] using mapped_mem f hf I (∑ j, a j * B j ^ m)
  · rw [← eq]; exact mapped_rad f hf I i _

theorem checks_map (f : K →+* L) (hf : Function.Surjective f) (α : K)
    (c : Coeff) (q : EqProjective) (w : SectionWord) :
    checks (f α) c q w ↔ checks α c q w := by
  unfold checks
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have h := mapped_glue f hf (selectedIdeal α c q) w.1
    ((equationFixed (c,q)).2.2.1 * w.1 + 1)
    (fun j : Fin w.2.1.length => (w.2.1.get j).val α q.1)
    (row α q.1 w.2.1.length (w.2.2[patchIndex c q]?.getD []))
    (fun i => row α q.1 w.2.1.length (w.2.2[i.val]?.getD []))
  simp only [row,map_selected,map_val] at h
  exact h

theorem viable_map (f : K →+* L) (hf : Function.Surjective f) (α : K)
    (c : Coeff) (q : EqProjective) (p : Poly) : viable (f α) c q p ↔ viable α c q p := by
  unfold viable
  rw [← map_selected,← map_val,mapped_mem f hf]

private theorem model [NumberField K] {c : Coeff} (hc : c.Represents α) {z : qbar}
    (hz : c.eval z = 0) {a : genField [z]} (ha : inclQbar (genField [z]) a = z) :
    ∃ f : K →+* genField [z], Function.Surjective f ∧ f α = a := by
  have hr : c.eval a = 0 := by
    apply (inclQbar (genField [z])).injective
    rw [Coeff.map_eval c (inclQbar (genField [z])).toRingHom, map_zero]
    exact (congrArg c.eval ha).trans hz
  obtain ⟨f,hf⟩ := hc.lift a hr
  refine ⟨f,?_,hf⟩
  let g := (genField [z]).val.comp f.toRatAlgHom
  have hle : genField [z] ≤ g.fieldRange := by
    apply (genField_le _ _).mpr
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    refine ⟨α,?_⟩
    change ((f α : genField [b]) : ℂ) = (b : ℂ)
    rw [hf]
    exact congrArg Subtype.val ha
  intro b
  obtain ⟨x,hx⟩ := hle b.property
  exact ⟨x,Subtype.ext hx⟩
end Transport

section EffectiveTests
open scoped Relations
set_option maxHeartbeats 2400000

private theorem can_check :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT a : M, INPUT c : Coeff, INPUT q : EqProjective, INPUT w : SectionWord,
      getE (checks a c q w)) := by
  let := enum_algebraic
  let := orbit_algebraic
  have he := eff_iff_computable.mpr equationFixed_computable
  have hi := eff_iff_computable.mpr (patchIndex_computable.comp
    (Computable.fst : Computable (Prod.fst : Coeff × EqProjective → Coeff)) Computable.snd)
  eff_intro M _ hM a c q w
  eff_have hfix : getE (equationFixed (c,q))
  · eff
  eff_have hB : getE (fun j : Fin w.2.1.length => (w.2.1.get j).val a q.1)
  · unfold Poly.val Coeff.eval
    eff
  eff_have hn : getE (patchIndex c q)
  · eff_change getE ((fun t : Coeff × EqProjective => patchIndex t.1 t.2) (c,q))
    eff
  eff_have hA : getE (row a q.1 w.2.1.length (w.2.2[patchIndex c q]?.getD []))
  · unfold row Poly.val Coeff.eval
    eff
  eff_have hb : getE (fun i : Fin q.1 => row a q.1 w.2.1.length (w.2.2[i.val]?.getD []))
  · unfold row Poly.val Coeff.eval
    eff
  unfold checks
  eff

private theorem can_viable :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT a : M, INPUT c : Coeff, INPUT q : EqProjective, INPUT p : Poly,
      getE (viable a c q p)) := by
  let := enum_algebraic
  let := orbit_algebraic
  let : MvIdealDec.{0,0} := MvIdealDec.assemblyStep
  eff_intro M _ hM a c q p
  eff_have hp : getE (p.val a q.1)
  · unfold Poly.val Coeff.eval
    eff
  unfold viable
  eff

private theorem can_root :
    Can (INPUT c : Coeff, ALL (_ : ∃ z : qbar, c.eval z = 0), FIND z : qbar, c.eval z = 0) := by
  let := enum_algebraic
  eff_intro c hc
  eff_search
  · exact hc
  · eff
  · eff_intro z
    unfold Coeff.eval
    eff

private theorem can_element :
    Can (INPUT z : qbar, FIND a : genField [z], inclQbar (genField [z]) a = z) := by
  let := enum_algebraic
  let := orbit_algebraic
  eff_intro z
  eff_have hM : nfData (genField [z])
  · eff
  eff_search
  · exact ⟨⟨z,mem_genField [z] (List.mem_singleton_self z)⟩,rfl⟩
  · eff
  · eff

def connected (z : qbar) (c : Coeff) (q : EqProjective) : Prop :=
  _root_.IsPreconnected (PatchLocus (z : ℂ) (q.chart (patchIndex c q)))

private theorem can_connected :
    Can (INPUT z : qbar, INPUT c : Coeff, INPUT q : EqProjective, getE (connected z c q)) := by
  have hc := eff_iff_computable.mpr (EqProjective.primrec_chart.to_comp.comp
    (Computable.fst : Computable (Prod.fst : EqProjective × ℕ → EqProjective)) Computable.snd)
  have hi := eff_iff_computable.mpr (patchIndex_computable.comp
    (Computable.fst : Computable (Prod.fst : Coeff × EqProjective → Coeff)) Computable.snd)
  eff_intro z c q
  eff_have hn : getE (patchIndex c q)
  · eff_change getE ((fun t : Coeff × EqProjective => patchIndex t.1 t.2) (c,q))
    eff
  unfold connected
  eff_apply can_patch_preconnected z (q.chart (patchIndex c q))
  all_goals eff

private theorem can_finish :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT a : M, INPUT c : Coeff, INPUT q : EqProjective, INPUT l : List (List Poly),
      ALL (_ : ∃ p ∈ candidates c q l, viable a c q p), FIND p : Poly,
      p ∈ candidates c q l ∧ viable a c q p) := by
  have hi := eff_iff_computable.mpr (patchIndex_computable.comp
    (Computable.fst : Computable (Prod.fst : Coeff × EqProjective → Coeff)) Computable.snd)
  eff_intro M _ hM a c q l h
  eff_have hn : getE (patchIndex c q)
  · eff_change getE ((fun t : Coeff × EqProjective => patchIndex t.1 t.2) (c,q))
    eff
  eff_apply can_find_in_list Poly (candidates c q l) (viable a c q) h
  · unfold candidates
    eff
  eff_intro p hp
  eff_apply can_viable M a c q p <;> eff

private theorem can_homogeneous :
    Can (INPUT c : Coeff, INPUT q : EqProjective, INPUT p : Poly,
      getE (p.homogenizeAndExtend (patchIndex c q))) := by
  have hh := eff_iff_computable.mpr (Poly.primrec_homogenizeAndExtend.to_comp.comp
    (Computable.snd : Computable (Prod.snd : (Coeff × EqProjective) × Poly → Poly))
    (patchIndex_computable.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst)))
  eff_intro c q p
  eff_change getE ((fun t : (Coeff × EqProjective) × Poly =>
    t.2.homogenizeAndExtend (patchIndex t.1.1 t.1.2)) ((c,q),p))
  eff
end EffectiveTests

/-! ## The two promises

The field, variety, embedding and witnesses in the specifications are *not*
input oracles. The only input of the §2.1 machine is a finite tuple. The
embedding specifies its hyperplane; the last component presents a section.
No bound on the output or agreement across distinct field words is required.
-/

abbrev PaperInput := (Coeff × EqProjective) × SectionWord

def Solves (f : PaperInput →. List (List Poly)) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) (π : X ⟶ Sp K)
    [Smooth π] [GeometricallyIntegral π],
    letI : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
    0 < topologicalKrullDim X → ∀ (e : ProjectiveEmbedding π) (α : K) (c : Coeff)
      (q : EqProjective), c.Represents α → q.Encodes α e → ∀ w : SectionWord,
      0 < w.1 → ∀ s : Γ(Bridge.sheaf (canonical π ^ w.1 / pullLine e), ⊤), s ≠ 0 →
      Describes α c q e w (sectionValue (L := canonical π ^ w.1 / pullLine e) s) →
        ∃ l ∈ f ((c,q),w), Exceptional α e l

/-- Hypothesis 2.1 with an explicit encoding of sections and closed subsets. -/
def Hypothesis21 : Prop := ∃ f, Partrec f ∧ Solves f

section Reduction
set_option maxHeartbeats 3100000
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ Sp K} [IsProper π] [Smooth π] {e : ProjectiveEmbedding π}
    {α : K} {c : Coeff} {q : EqProjective}

private theorem connected_iff (hc : c.Represents α) (hq : q.Encodes α e)
    {z : qbar} (hz : c.eval z = 0) : connected z c q ↔ GeometricallyIntegral π := by
  obtain ⟨n,ps⟩ := q
  have he : n = e.n := hq.1
  subst n
  obtain ⟨i,hi,hu⟩ := patchIndex_correct hc hq
  obtain ⟨f,hf⟩ := hc.lift z hz
  unfold connected
  rw [hi,← hf]
  exact chart_test_iff ((algebraMap qbar ℂ).comp f) hq i hu

private theorem root_exists (hc : c.Represents α) : ∃ z : qbar, c.eval z = 0 :=
  ⟨_,hc.eval_map (IsAlgClosed.lift (R := ℚ) (S := K) (M := qbar)).toRingHom⟩

private theorem can_word :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT a : M, INPUT c : Coeff, INPUT q : EqProjective,
      ALL (_ : ∃ w, checks a c q w), FIND w, checks a c q w) := by
  eff_intro M _ hM a c q h
  eff_search
  · exact h
  · eff
  eff_intro w
  eff_apply can_semi_of_decide
  eff_apply can_check M a c q w <;> eff

/-- Hidden parameters record a mathematical interpretation of the same
input words. In particular no representative of a number field, choice of
complex embedding, section or ample line is supplied to the program. -/
private inductive Valid (c : Coeff) (q : EqProjective) : (Poly → Prop) → Prop where
  | mk (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) (π : X ⟶ Sp K)
      [IsProper π] [Smooth π] [IsIntegral X] (e : ProjectiveEmbedding π) (α : K)
      (hc : c.Represents α) (hq : q.Encodes α e)
      (ok : GeometricallyIntegral π → 0 < topologicalKrullDim X ∧ ∃ w, checks α c q w) :
      Valid c q (Single α e)

private theorem can_single (f : PaperInput →. List (List Poly)) (hf : Partrec f) (hs : Solves f) :
    Can (INPUT t : Coeff × EqProjective, ALL (R : Poly → Prop) (_ : Valid t.1 t.2 R),
      FIND p : Poly, R p) := by
  have run : Can (INPUT t, ALL (_ : (f t).Dom), FIND l, l ∈ f t) :=
    (can_param_iff_partrec (fun t => (f t).Dom) (fun t _ l => l ∈ f t)).mpr
      ⟨f,hf,fun t ht => ⟨(f t).get ht,Part.get_mem ht,Part.get_mem ht⟩⟩
  eff_intro t R hR
  cases hR with
  | mk K X π e α hc hq ok =>
    eff_obtain z hz := can_root t.1 (root_exists hc)
    · eff
    have geom := connected_iff hc hq hz
    eff_cases h : connected z t.1 t.2
    · eff_apply can_connected z t.1 t.2 <;> eff
    · obtain ⟨hd,hw⟩ := ok (geom.mp h)
      eff_obtain a ha := can_element z
      · eff
      eff_have hM : nfData (genField [z])
      · eff
      obtain ⟨g,hg,hag⟩ := model hc hz ha
      have eq (w) : checks a t.1 t.2 w ↔ checks α t.1 t.2 w := by
        rw [← hag]; exact checks_map g hg _ _ _ _
      eff_obtain w htest := can_word (genField [z]) a t.1 t.2 ((exists_congr eq).mpr hw)
      all_goals try eff
      have hp := presents_of_checks hc hq ((eq w).mp htest)
      have : GeometricallyIntegral π := geom.mp h
      obtain ⟨hm,s,hn,hdesc⟩ := hp.section
      obtain ⟨l,hl,hZ⟩ := hs K X π hd e α t.1 t.2 hc hq w hm s hn hdesc
      eff_obtain L hL := run (t,w) (Part.dom_iff_mem.mpr ⟨l,hl⟩)
      · eff
      have hLZ : Exceptional α e L := Part.mem_unique hl hL ▸ hZ
      have ev (p) : viable a t.1 t.2 p ↔ viable α t.1 t.2 p := by
        rw [← hag]; exact viable_map g hg _ _ _ _
      have hex : ∃ p ∈ candidates t.1 t.2 L, viable a t.1 t.2 p := by
        obtain ⟨p,hp,hv⟩ := hLZ.choose hc hq
        exact ⟨p,hp,(ev p).mpr hv⟩
      eff_obtain p hres := can_finish (genField [z]) a t.1 t.2 L hex
      all_goals try eff
      eff_use (p.homogenizeAndExtend (patchIndex t.1 t.2))
      · eff_apply can_homogeneous t.1 t.2 p <;> eff
      exact hLZ.single hc hq hres.1 ((ev p).mp hres.2)
    · eff_use oneWord
      · unfold oneWord; eff
      exact single_of_not_geometric α e (mt geom.mpr h)

/-- One machine for all equations. A non-geometrically integral input needs
neither a section nor positive dimension. On the geometric branch bigness
suffices and the dimension restriction is necessary for *any* valid cut. -/
theorem compile_exact (f : PaperInput →. List (List Poly)) (hf : Partrec f) (hs : Solves f) :
    ∃ g, Partrec g ∧ CutsTarget g ∧
      ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) (π : X ⟶ Sp K)
        [Smooth π] [IsIntegral X] (e : ProjectiveEmbedding π) (α : K)
        (c : Coeff) (q : EqProjective), c.Represents α → q.Encodes α e →
        (GeometricallyIntegral π → Big (canonical π)) →
        ((∃ p ∈ g (c,q), Single α e p) ↔ (GeometricallyIntegral π → 0 < topologicalKrullDim X)) := by
  let P := fun t : Coeff × EqProjective => {R : Poly → Prop // Valid t.1 t.2 R}
  have step := can_single f hf hs
  have run : Can (INPUT t, ALL h : P t, FIND p : Poly, h.val p) := by
    eff_intro t h
    eff_apply step t h.val h.property
    eff
  obtain ⟨g,hg,good⟩ := (can_param_iff_partrec P (fun _ h p => h.val p)).mp run
  refine ⟨g,hg,?_,?_⟩
  · intro K _ _ X π _ _ _ H ha m hm s hn e α c q hc hq hd
    have h : Valid c q (Single α e) := .mk K X π e α hc hq
      (fun _ => ⟨hd,exists_checks hc hq ha hm s hn⟩)
    obtain ⟨p,hp,hd',Z,hZ,hne,hr,he⟩ := good (c,q) ⟨_,h⟩
    exact ⟨p,hp,hd',Z,hZ,hne,hr,he,fun u hu i hi hz => positive_vector_cut hq hr he u hu i hi hz⟩
  · intro K _ _ X π _ _ e α c q hc hq big
    constructor
    · rintro ⟨p,_,hp⟩ hgi
      exact hp.positive
    · intro hd
      have := isProper_of_projective e.projective
      have h : Valid c q (Single α e) := .mk K X π e α hc hq
        (fun hgi => ⟨hd hgi,(exists_checks_iff_big hc hq).mpr (big hgi)⟩)
      exact good (c,q) ⟨_,h⟩

/-- The exact equation-only interface, including arbitrary field-valued
coordinates and normalized rational vectors. -/
theorem compile (f : PaperInput →. List (List Poly)) (hf : Partrec f) (hs : Solves f) :
    ∃ g, Partrec g ∧ CutsTarget g := by
  obtain ⟨g,hg,h,_⟩ := compile_exact f hf hs
  exact ⟨g,hg,h⟩
end Reduction

theorem Hypothesis21.cutsTarget (h : Hypothesis21) : ∃ g, Partrec g ∧ CutsTarget g := by
  obtain ⟨f,hf,hs⟩ := h
  exact compile f hf hs

/-! ## Converse and application -/

/-- The original machine may ignore its section. Restrict a homogeneous
output to normalized coordinates, without changing its exceptional set. -/
def onCharts (t : PaperInput) (p : Poly) : List (List Poly) :=
  (List.range t.1.2.1).map (fun _ => [p])

private theorem onCharts_computable : Computable₂ onCharts := by
  open Primrec in
    exact (show Primrec₂ onCharts from .mk
      ((list_range.comp (fst.comp (snd.comp (fst.comp fst)))).list_map
        (.mk (list_cons.comp (snd.comp fst) (const []))))).to_comp

theorem solves_of_cutsTarget {g : Coeff × EqProjective →. Poly} (hg : CutsTarget g) :
    Solves (fun t => (g t.1).map (onCharts t)) := by
  intro K _ _ X π _ _
  let : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  intro hd e α c q hc hq w hm s hs _
  have : IsProper π := isProper_of_projective e.projective
  obtain ⟨p,hp,_,Z,hZ,hne,hr,he,_⟩ :=
    hg K X π (pullLine e) (pullLine_ample e) w.1 hm s hs e α c q hc hq hd
  refine ⟨_,(Part.mem_map_iff _).mpr ⟨p,hp,rfl⟩,Z,hZ,hne,?_,?_⟩
  · intro y hy
    let x : X.pt K := ⟨y⟩
    have hx := hr y hy
    change (x.map (algebraMap K (AlgebraicClosure K))).support ∈ Z at hx
    rwa [Scheme.pt.support_map] at hx
  · intro i F _ _ x hx hu
    have ht := he x ((e.patch i).ev x) (standard_coordinates_iff.mpr
      (ProjectiveEmbedding.rep_patch hu))
    rw [hx,Sp.toRingHom_pt] at ht
    have hi : i.val < q.1 := hq.1.symm ▸ i.isLt
    simpa [onCharts,List.map_const',List.getElem?_replicate,hi,Patch.coord] using ht

/-- Exact equivalence for the stated finite encodings, not merely two
consequences of a common stronger arithmetic solver. -/
theorem hypothesis21_iff_cutsTarget : Hypothesis21 ↔ ∃ g, Partrec g ∧ CutsTarget g := by
  refine ⟨Hypothesis21.cutsTarget,?_⟩
  rintro ⟨g,hg,h⟩
  exact ⟨_,(hg.comp Computable.fst).map onCharts_computable,solves_of_cutsTarget h⟩

/-- Instantiate only the reverse implication with the stronger, independently
proved arithmetic theorem. The forward compiler does not use this instance. -/
theorem checked_hypothesis21 : Hypothesis21 := by
  obtain ⟨g,hg,cut,_,_⟩ := equation_cut_hyperplane
  exact hypothesis21_iff_cutsTarget.mpr ⟨g,hg,cut⟩

open Positive.Output PlaceRaw PlaceDecodeSearch PlaceCount
universe u v i

/-- The determinant route keeps its geometric promise; only the arithmetic
machine is supplied by the section-reading hypothesis. -/
theorem Hypothesis21.node_det_enumeration (h : Hypothesis21) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithNodeKernels.{u,v,i} g ∧
      EnumeratesWithNodeDeterminants.{u,v,i} g := by
  obtain ⟨cut,hrec,hcut⟩ := h.cutsTarget
  exact node_det_enumeration_of_cut cut hrec hcut

section SheetSections
open Filter Bridge434.Cech Positive.Active Positive.PathGeneration Positive.TransportAdapter
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry.Volume Q478.Hodge Q478.Twelve.PeriodFrames
open OrderComparison Resolved PathGeneration.LocalSystem
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.sm
  WindowCompletion.integral WindowCompletion.proj WindowCompletion.inc FinitePatch.irr
  FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et FinitePatch.sm
  FinitePatch.qp FinitePatch.fin FinitePatch.aff FinitePatch.smT FinitePatch.affT

section Frame
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {Q : FinitePatch J}
  {F : SelectedFrame G H L f Q}

/-- A single logarithmic model on the base supplies actual sections on every
realized twisted sheet. The auxiliary line need not be ample. The exponent is
chosen before the restriction, quotient, depth or resolution. -/
theorem uniform_twisted_sections (h : F.SingleModel) (W : WindowCompletion Q.O)
    (D : W.T.X.Line) : ∀ᶠ k : ℕ in atTop, 0 < k ∧
      ∀ (r : F.Restriction) (n : ℕ) (T : r.Twisted W D n),
        ∃ s : Γ(Bridge.sheaf (canonical T.B.Z.π ^ k / T.B.twist D k), ⊤), s ≠ 0 := by
  obtain ⟨Y,hsm,hi,hp,j,ho,C,hd,hC,off,test,big⟩ := h
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    test.eventually_onModels hd hC off big W.snc.nc D] with k hk hall
  refine ⟨hk,?_⟩
  intro r n T
  have := T.B.integral
  have := T.B.smooth
  have := T.B.proj
  have := T.B.rel
  have := T.B.irr
  have := T.B.fin
  have := T.B.et
  have := T.B.inc
  have := dominant_of_etale_point T.B.point
  have he := hall T.B.C (T.B.v ≫ T.π) T.B.Z T.B.w T.B.μ T.B.dense
    (SFT.Hom.ext T.B.square.w.symm) T.B.square (Higgs.dim_of_etale_point _ T.B.point) T.B.boundary
  have := IsProjective.isProper T.B.Z.π
  apply nonzero_section_of_eff T.B.Z.π
  rw [SheetModel.twist, div_div_eq_mul_div, ← mul_pow, ← T.B.μ.over]
  exact he

/-- Keep the original quotient as a prescribed lower bound on the cover.
For every sufficiently deep refinement the same exponent works against
the big twist, hence every embedding of that sheet admits a hyperplane cut
(possibly of a different degree). -/
theorem refined_sections (h : F.SingleModel) {l : ℕ} (X : F.SectionModel l) :
    ∃ (D : X.W.T.X.Line) (k : ℕ), Big D ∧ 0 < k ∧ ∀ n ≥ k,
      ∃ T : X.r.Twisted X.W D n, T.q.map.ker ≤ X.T.q.map.ker ∧
        Big (T.B.twist D k) ∧
        (∃ s : Γ(Bridge.sheaf (canonical T.B.Z.π ^ k / T.B.twist D k), ⊤), s ≠ 0) ∧
        ∀ j : ProjectiveEmbedding T.B.Z.π, CanonicalCut T.B.Z (pullLine j) := by
  obtain ⟨D,hD⟩ := IsProjective.exists_isAmple X.W.T.π
  obtain ⟨k,hk,all⟩ := (uniform_twisted_sections h X.W D).exists
  refine ⟨D,k,hD.big,hk,?_⟩
  intro n hn
  obtain ⟨T,hT⟩ := X.r.twisted X.W D hD.big n X.T.q
  have bound := hn.trans (Nat.le_succ n)
  exact ⟨T,hT,T.big k bound,all X.r n T,
    fun j => (T.twist_iff j k bound).mp ⟨k,hk,all X.r n T⟩⟩

/-- One completion of the base, not necessarily the completion used for
reduction. The extra log positivity is not a consequence asserted here of
having a real local lift. No extension or determinant data on a cover are
arguments of this result. -/
theorem hasSheet_of_boundary {l : ℕ} (X : F.SectionModel l) (V : WindowCompletion Q.O)
    (h : Big (logCanonical V.T.π (F.maxBoundary V.tori))) : X.r.HasSheet := by
  have hs := F.singleModel_of_maxBoundary V.tori V.dense h
  obtain ⟨D,k,_,_,all⟩ := refined_sections hs X
  obtain ⟨T,_,_,_,cut⟩ := all k le_rfl
  obtain ⟨ι,hι,g,hg⟩ := T.B.proj.embedding
  let _ := Fintype.ofFinite ι
  let j : ProjectiveEmbedding T.B.Z.π := ⟨ι,_,(Fintype.equivFin ι).symm,g,hg⟩
  exact T.hasSheet_of_section j (cut j)
end Frame

open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
open PlaceDecode PlaceInput PlaceCodes PlacePresentation PlaceNormalize PlaceSyntax PlaceDeep
open Descent AtlasComparison AtlasYoneda StackTransport
attribute [local instance] NormalModification.qc PlaceSheet.affine PlaceSheet.ft PlaceSheet.closed
  PolarizedCover.addW PolarizedCover.modW PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
  PolarizedCover.count PolarizedCover.flagAction
local instance finiteReal {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R}
    (P : PolarizedCover J) : FiniteDimensional ℝ P.W := FlagIsometry.finiteDimensional_real P.b

/-! ## Dominant targets instead of birational models

Definition 3.1 only requires a dominant map. The source may be disconnected
and the open need not be dense in it. In particular, there is no condition
on the dimension or canonical class of the fibres of the dominant map.
-/
open Q478.Cover OAI.NumberTheory.Vojta.Geometry.Numerical

def OpenTarget (X : SchFT ℂ) : Prop :=
  ∃ (Y : SchFT ℂ) (_ : Smooth Y.π) (_ : IsIntegral Y.X) (_ : IsProjective Y.π),
    0 < topologicalKrullDim Y.X ∧ Big (canonical Y.π) ∧
    ∃ (U : X.X.Opens) (g : U.toScheme ⟶ Y.X), IsDominant g ∧ g ≫ Y.π = U.ι ≫ X.π

namespace OpenTarget
variable {X Y Z : SchFT ℂ}

/-- A parametrized open can have a dominant map of any relative dimension. -/
theorem of_pair [Smooth Y.π] [IsIntegral Y.X] [IsProjective Y.π]
    (hd : 0 < topologicalKrullDim Y.X) (hb : Big (canonical Y.π))
    {V : Scheme.{0}} (v : V ⟶ X.X) [IsOpenImmersion v] (g : V ⟶ Y.X) [IsDominant g]
    (ho : g ≫ Y.π = v ≫ X.π) : OpenTarget X := by
  refine ⟨Y,inferInstance,inferInstance,inferInstance,hd,hb,v.opensRange,
    v.isoOpensRange.inv ≫ g,(IsDominant.comp_iff _ _).mpr inferInstance,?_⟩
  rw [Category.assoc,ho,← Category.assoc,v.isoOpensRange_inv_comp]

theorem along_open (v : X ⟶ Z) [IsOpenImmersion v.hom] (h : OpenTarget X) :
    OpenTarget Z := by
  obtain ⟨Y,sm,hi,hp,hd,hb,U,g,hg,ho⟩ := h
  apply of_pair (X := Z) (Y := Y) hd hb (U.ι ≫ v.hom) g
  rw [Category.assoc,v.over,ho]

theorem pull (v : Z ⟶ X) [IsDominant v.hom] (h : OpenTarget X) : OpenTarget Z := by
  obtain ⟨Y,sm,hi,hp,hd,hb,U,g,hg,ho⟩ := h
  have : IsDominant (v.hom ∣_ U) :=
    IsZariskiLocalAtTarget.restrict (P := @IsDominant) inferInstance U
  refine ⟨Y,sm,hi,hp,hd,hb,_,(v.hom ∣_ U) ≫ g,inferInstance,?_⟩
  rw [Category.assoc,ho,morphismRestrict_ι_assoc,v.over]

/-- In dimension at most one the closure of an irreducible image is
minimal or maximal. Two different image points rule out the former. -/
theorem dominant_curve {V W : Scheme.{0}} [IrreducibleSpace V] [IrreducibleSpace W]
    (hd : topologicalKrullDim W ≤ 1) (g : V ⟶ W) {x y : V} (hne : g x ≠ g y) :
    IsDominant g := by
  have hi : IsIrreducible (Set.range g) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ V).image g g.continuous.continuousOn
  let A : TopologicalSpace.IrreducibleCloseds W := ⟨_,hi.closure,isClosed_closure⟩
  rcases Order.krullDim_le_one_iff.mp hd A with hm | hm
  · have eq (z : V) : closure {g z} = closure (Set.range g) := by
      let B : TopologicalSpace.IrreducibleCloseds W :=
        ⟨closure {g z},isIrreducible_singleton.closure,isClosed_closure⟩
      have h : B ≤ A := closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self z))
      exact Set.Subset.antisymm h (hm h)
    exact (hne (inseparable_iff_closure_eq.mpr ((eq x).trans (eq y).symm)).eq).elim
  · let B : TopologicalSpace.IrreducibleCloseds W :=
      ⟨_,IrreducibleSpace.isIrreducible_univ W,isClosed_univ⟩
    have h : B ≤ A := hm (show A ≤ B from Set.subset_univ _)
    exact ⟨fun z => h (show z ∈ (Set.univ : Set W) from trivial)⟩

/-- On an irreducible open, two values on a curve of positive canonical
degree suffice. No dominance, bigness or section is supplied. -/
theorem of_curve [Smooth Y.π] [IsIntegral Y.X] [IsProjective Y.π]
    (hd : topologicalKrullDim Y.X = 1) (hk : 0 < degree (canonical Y.π))
    (v : Z ⟶ X) [IsOpenImmersion v.hom] [IrreducibleSpace Z.X]
    (g : Z ⟶ Y) {x y : Z.X} (hne : g.hom x ≠ g.hom y) : OpenTarget X := by
  have := dominant_curve hd.le g.hom hne
  exact of_pair (X := X) (Y := Y) (by rw [hd]; exact zero_lt_one)
    (CurvePeriod.big_of_degree Y.π hd hk) v.hom g.hom (g.over.trans v.over.symm)

end OpenTarget

section Quotients
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {Q : FinitePatch J}
  {F : SelectedFrame G H L f Q}
attribute [local instance] SelectedFrame.Restriction.top

/-- One quotient of the whole group, with no common-open or dimension
comparison between its realization and the projective target. -/
def QuotientTarget (r : F.Restriction) : Prop :=
  ∃ (q : FiniteImage (F.C.loopGroup r.b)) (X : SchFT ℂ) (τ : X ⟶ Q.O),
    Realizes r.monodromy q τ ∧ OpenTarget X

theorem quotient_of_sheet {r : F.Restriction} (h : r.HasSheet) : QuotientTarget r := by
  obtain ⟨q,X,τ,real,C,Y,hC,sm,hi,hp,v,w,hv,hw,hd,hb⟩ := h
  have := Smooth.isReduced Q.O.π
  have := isIntegral_of_irreducibleSpace_of_isReduced Q.O.X
  have := real.2.1
  have : Etale (v ≫ τ).hom := inferInstanceAs (Etale (v.hom ≫ τ.hom))
  have hdim := (Q.pos.trans_eq (Resolved.etale_dim (v ≫ τ)).symm).trans_eq (Resolved.etale_dim w)
  have : IsDominant w.hom := ⟨hd⟩
  exact ⟨q,X,τ,real,OpenTarget.of_pair (X := X) (Y := Y) hdim hb v.hom w.hom
    (w.over.trans v.over.symm)⟩

/-- On the compactification of the chosen sheet it suffices to dominate
such a target. Pull back across the dense interior, then include that
interior in the (potentially disconnected) finite realization. -/
theorem quotient_of_model {l : ℕ} (X : F.SectionModel l) (h : OpenTarget X.T.B.Z) :
    QuotientTarget X.r := by
  have := X.T.B.op
  have : IsDominant X.T.B.w.hom := ⟨X.T.B.dense⟩
  exact ⟨X.T.q,X.T.A,X.T.π,X.T.real,(h.pull X.T.B.w).along_open X.T.B.v⟩

/-- If the base already has a target, no information about monodromy
is needed. Any starting quotient works, at any depth. -/
theorem quotient_of_base {l : ℕ} (X : F.SectionModel l) (h : OpenTarget Q.O) :
    QuotientTarget X.r := by
  have := X.T.real.2.2.1
  exact ⟨X.T.q,X.T.A,X.T.π,X.T.real,h.pull X.T.π⟩
end Quotients

section Patches
open AtlasAction
variable {S Z : Scheme.{0}} {D : Atlas S} {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ}
  {b : Sp ℂ ⟶ S} {A : AtlasAction D a π} {M : NormalModification A}
  [IsAffine Z] [GroupoidLaws D] {e : π ≫ b = a ≫ D.p} [LocallyOfFiniteType π]
  {C : Positive.Active.Part (M.complex e)}
  {E G : Type} [TopologicalSpace E] [Group G]
  {f : E → C.complex.obj.ratPt} {d : G → E → E} {l : C.complex.arr.ratPt → E → E}
  {z : E} {H : Subgroup G} {c : FiniteImage H} {W : C.complex.ActionModel f d l z c}

/-- Pull back only the domain of the dominant map, not the finite cover.
Keeping all of the latter is essential to the application over the integers. -/
theorem window_of_target {X : SchFT ℂ} (h : M.PartPatch e C W X) (target : OpenTarget X) :
    ComplexWindow M.action (M.O.ι.fromNormalization ⁻¹ᵁ M.O) := by
  obtain ⟨K,_,_,hf,het,hs,B,he,_,_,L,hl,_,_,hr,g,hg,eg,hi⟩ := h
  obtain ⟨Y,sm,hY,pr,hd,hb,U,j,hj,ej⟩ := target
  have := isDominant_restrictTarget L g U
  let r := restrictTarget L g U
  have hdom : IsDominant (r ≫ j) := by unfold r; infer_instance
  obtain ⟨u⟩ := (r ≫ j).denseRange.nonempty
  refine ⟨_,_,hf,het,hs,B,he,targetOpen L g U,⟨u.val,u.property⟩,
    B.saturated_targetOpen L hl g hi U,?_,Y,sm,pr,hY,hd,hb,r ≫ j,hdom,?_,?_⟩
  · intro x hx
    exact hr ⟨⟨x,targetOpen_le L g U hx⟩,rfl⟩
  · intro T t x y hc
    have eq := B.invariant_restrictTarget L g hi U hc
    simpa only [r,Category.assoc] using congrArg (· ≫ j) eq
  · simp only [r,Category.assoc,ej,restrictTarget_ι_assoc,eg,Scheme.homOfLE_ι_assoc]
end Patches

section Realization
open OAI.NumberTheory.Transcendence.Analytic
attribute [local instance] SelectedFrame.Restriction.top
variable {S Z : Scheme.{0}} {D : Atlas S} {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ}
  {b : Sp ℂ ⟶ S} {A : AtlasAction D a π} (M : NormalModification A)
  [IsAffine Z] [GroupoidLaws D] (e : π ≫ b = a ≫ D.p) [LocallyOfFiniteType π]
  (C : Positive.Active.Part (M.complex e)) (P : FinitePatch C.complex)
  {S₀ : Scheme.{0}} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {f : C.complex.obj ⟶ J₀.obj} {F : SelectedFrame G H L f P}

/-- Algebraize the very quotient giving the target. In particular the map
on the window does not have to be étale or generically finite. -/
theorem window_of_quotient (r : F.Restriction) (h : QuotientTarget r) :
    ComplexWindow M.action (M.O.ι.fromNormalization ⁻¹ᵁ M.O) := by
  obtain ⟨ι,X,τ,real,target⟩ := h
  obtain ⟨_,ha,hn,_,hs⟩ := M.part_geometry e C
  let : TopologicalSpace ι.carrier := ⊥
  let : DiscreteTopology ι.carrier := ⟨rfl⟩
  have hc : Continuous (fun z : {z : C.complex.arr.ratPt × F.C.Z.TotalSpace //
      F.C.Z.proj z.2 = C.complex.source z.1} => F.C.act z.val.1 z.val.2) :=
    F.C.laws.continuous.comp (continuous_subtype_val.subtype_mk (fun z => z.property.symm))
  obtain ⟨W⟩ := C.complex.action_of_ret F.C.laws (F.C.deck.ret_model_of_image
    (src := C.complex.src) (tgt := C.complex.tgt) F.C.equivariant hn F.C.covering F.C.surj
    (fun t x h => F.C.laws.target t x h.symm) hc hs r.b ι)
  have := ret_ratPt_connected P.O
  have := ret_ratPt_locallyPathConnected P.O
  have := F.B.locallyPathConnectedSpace
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := P.O.ratPt)
  obtain ⟨hfin,het,_,hp,⟨bF⟩⟩ := real
  let Δ := r.comparison.finiteComparison F.C.deck F.C.equivariant F.C.covering F.C.laws
    r.hv r.chains W.frame W.covering W.laws r.x bF
  exact window_of_target (M.part_patch_of_comparison e C W P F.obj F.base τ Δ) target
end Realization

section Components
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]

/-- Unlike `ComplexWindow.push`, this does not require surjectivity of `j`.
Complete the composite cover by the identity on its missing components.
The transferred open is the image of the original open, so still lies above
the prescribed locus `T`; merely completing the cover would not show this. -/
theorem window_of_finite_etale {X Y : Scheme.{0}} {a : X ⟶ D.U} {b : Y ⟶ D.U}
    {π : X ⟶ Sp ℂ} {ρ : Y ⟶ Sp ℂ} {C : AtlasAction D a π} {E : AtlasAction D b ρ}
    {R : X.Opens} {T : Y.Opens} {j : X ⟶ Y} [IsFinite j] [Etale j]
    (hj : C.Equivariant E j) (hπ : j ≫ ρ = π) (hr : R ≤ j ⁻¹ᵁ T)
    (h : ComplexWindow C R) : ComplexWindow E T := by
  obtain ⟨V,q,hf,het,_,A,hq,U,hn,hu,hle,W,hsm,hpr,hi,hd,hbig,g,hg,hinv,eg⟩ := h
  have he : A.Equivariant E (q ≫ j) := by
    intro P r x y hc
    simpa only [Category.assoc] using hj (hq hc)
  have ho : (q ≫ j) ≫ ρ = q ≫ π := by rw [Category.assoc,hπ]
  obtain ⟨K,_,_,hf',het',hs',B,hB,hm,_⟩ := he.complete ho
  let t := coprod.desc (q ≫ j) K.ι
  let m : V ⟶ V ⨿ K.toScheme := coprod.inl
  have mt : m ≫ t = q ≫ j := coprod.inl_desc ..
  have em : m ≫ t ≫ ρ = q ≫ π := by rw [← Category.assoc,mt,ho]
  obtain ⟨hsat,hdom,hI,hov⟩ := hm.open_image em hu hinv eg
  refine ⟨_,t,hf',het',hs',B,hB,m ''ᵁ U,hn.image m,hsat,?_,W,hsm,hpr,hi,hd,hbig,_,hdom,hI,hov⟩
  rintro _ ⟨x,hx,rfl⟩
  change (m ≫ t) x ∈ T
  rw [mt]
  exact hr (hle hx)

variable {K : IntermediateField ℚ ℂ} [NumberField K] {Z Z' : Scheme.{0}}
  {a : Z ⟶ D.U} {a' : Z' ⟶ D.U} {z : Z ⟶ Sp K} {z' : Z' ⟶ Sp K}
  {A : AtlasAction D a z} {A' : AtlasAction D a' z'}
  (M : NormalModification A) (N : NormalModification A')
local notation "p" => M.O.ι.fromNormalization
local notation "p'" => N.O.ι.fromNormalization

/-- A finite étale comparison of the normalizations over K suffices, even
when it misses whole components. Choose a cartesian complex model of the
smaller normalization over the larger one, not an independent embedding. -/
theorem complex_of_normalization_piece {v : N.O.ι.normalization ⟶ M.O.ι.normalization}
    [IsFinite v] [Etale v] (hv : N.action.Equivariant M.action v)
    (ev : v ≫ p ≫ z = p' ≫ z') (hR : p' ⁻¹ᵁ N.O ≤ v ⁻¹ᵁ (p ⁻¹ᵁ M.O))
    (h : N.Complex) : M.Complex := by
  let c := Sp.map (algebraMap K ℂ)
  let u := pullback.fst (p ≫ z) c
  let y := pullback.snd (p ≫ z) c
  let w := pullback.fst v u
  let k := pullback.snd v u
  have s : IsPullback u y (p ≫ z) c := IsPullback.of_hasPullback _ _
  have t : IsPullback w k v u := IsPullback.of_hasPullback _ _
  have s' : IsPullback w (k ≫ y) (p' ≫ z') c := by rw [← ev]; exact t.paste_vert s
  have hk : (N.action.baseChange s').Equivariant (M.action.baseChange s) k := by
    intro P r x₁ x₂ hx
    apply (M.action.carries_baseChange_iff s).mpr
    obtain ⟨ha,he⟩ := (N.action.carries_baseChange_iff s').mp hx
    rw [Category.assoc,Category.assoc,← t.w,← Category.assoc,← Category.assoc x₂]
    exact ⟨hv ha,by simpa only [Category.assoc] using he⟩
  apply (M.complex_iff_cartesian _ s (M.action.baseChange_equivariant s)).mpr
  apply window_of_finite_etale hk rfl _
    ((N.complex_iff_cartesian _ s' (N.action.baseChange_equivariant s')).mp h)
  rw [← Scheme.Hom.comp_preimage k u,t.w.symm,Scheme.Hom.comp_preimage]
  exact w.preimage_mono hR

/-- On a clopen subnode the smooth open is the actual inverse image and
relative normalization commutes with this open immersion. No comparison,
equivariance of the normalized map, or covering on the complement is input. -/
theorem complex_of_clopen [LocallyOfFiniteType z] [LocallyOfFiniteType z']
    {j : Z' ⟶ Z} [IsOpenImmersion j] [IsClosedImmersion j]
    (hj : A'.Equivariant A j) (ej : j ≫ z = z') (hm : M.O = z.smoothLocus)
    (hn : N.O = z'.smoothLocus) (h : N.Complex) : M.Complex := by
  have ho : j ⁻¹ᵁ M.O = N.O := by
    subst z'
    rw [hm,hn,Scheme.Hom.preimage_smoothLocus_eq]
  have sq : ∃ w : N.O.toScheme ⟶ M.O.toScheme, IsPullback w N.O.ι M.O.ι j := by
    rw [← ho]
    exact ⟨_,isPullback_morphismRestrict j M.O⟩
  obtain ⟨w,sw⟩ := sq
  obtain ⟨v,sv⟩ : ∃ v : N.O.ι.normalization ⟶ M.O.ι.normalization,
      IsPullback v p' p j := ⟨_,normalization_isPullback sw⟩
  have : IsFinite v := MorphismProperty.of_isPullback (P := @IsFinite) sv.flip inferInstance
  have : Etale v := MorphismProperty.of_isPullback (P := @Etale) sv.flip inferInstance
  have hv : N.action.Equivariant M.action v :=
    M.comparison_equivariant N (t := 𝟙 _) hj sv.w ho.ge
  apply complex_of_normalization_piece M N hv _ _ h
  · rw [← Category.assoc,sv.w,Category.assoc,ej]
  · rw [← Scheme.Hom.comp_preimage,sv.w,Scheme.Hom.comp_preimage,ho]

/-- The component selection is over K, *before* passing to any complex
fibre. In particular one does not have to know that the chosen component
stays connected after changing fields. -/
theorem patches_of_connected {b : Sp K ⟶ S}
    (h : ∀ (Y : Scheme.{0}) (y : Y ⟶ Sp K) (a : Y ⟶ D.U) (e : y ≫ b = a ≫ D.p)
      [IsClosedImmersion (pullback.lift y a e)] [AlgebraicGeometry.IsReduced Y]
      [IsAffine Y] [LocallyOfFiniteType y], 0 < topologicalKrullDim Y →
      ∀ (B : AtlasAction D a y), B.SaturatedConnected →
      ∀ (L : NormalModification B), L.O = y.smoothLocus → L.Complex) : ComplexPatches D b := by
  intro X x a e hc hr hd _ ha hft B L hl _
  have := LocallyOfFiniteType.isLocallyNoetherian x
  have : AlgebraicGeometry.IsNoetherian X := {}
  obtain ⟨V,hV,hpos⟩ := B.exists_positive_component hd
  have := hV.closed
  have : IsAffine V.toScheme := isAffine_of_isAffineHom V.ι
  have ev : (V.ι ≫ x) ≫ b = (V.ι ≫ a) ≫ D.p := by rw [Category.assoc,e,Category.assoc]
  have : IsClosedImmersion (pullback.lift (V.ι ≫ x) (V.ι ≫ a) ev) := by
    have eq : pullback.lift (V.ι ≫ x) (V.ι ≫ a) ev = V.ι ≫ pullback.lift x a e := by
      apply pullback.hom_ext <;> simp
    rw [eq]
    infer_instance
  have := mono_prod_lift_of_relative_closed ev
  obtain ⟨L',hl'⟩ := hV.action.normal_modification
  exact complex_of_clopen L L' hV.equivariant rfl hl hl'
    (h _ _ _ ev hpos hV.action hV.connected L' hl')
end Components

section Nodes
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-- Only the §4.3 conclusion on one sheet of one realized finite quotient
per positive K-node. The depth and model in `P` are just a starting choice
(`exists_place_sheet`); `HasSheet` need not use that quotient or model.
Even the place and the lift may vary with the node. -/
def NodeSheets : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    0 < topologicalKrullDim Z → NodeSaturated D α z →
    ∃ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
      ∃ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) (l : ℕ)
        (P : PlaceSheet ρ L z α l), P.X.r.HasSheet

omit [NumberField K] in
theorem sheets_of_det_lift (h : DetLift.{i} T b) : NodeSheets.{i} T b := by
  obtain ⟨ρ,L,det⟩ := h
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  intro Z z α e hc hr hd hs
  obtain ⟨l,P,hP⟩ := det Z z α e hd hs
  exact ⟨ρ,L,l+1,P,P.X.T.hasSheet_of_section P.X.j hP.cut⟩

omit [NumberField K] in
/-- Only one base boundary per K-node. The choice of completion need not
be the one in the starting `PlaceSheet`. -/
theorem sheets_of_boundary (ρ : K →+* ℂ)
    (h : letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
      ∃ L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)),
      ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
        [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
        0 < topologicalKrullDim Z → NodeSaturated D α z →
        ∃ (l : ℕ) (P : PlaceSheet ρ L z α l) (V : WindowCompletion P.Q.O),
          Big (logCanonical V.T.π ((P.N.frameOn P.ec P.C P.Q P.hQ L.cover).maxBoundary V.tori))) :
    NodeSheets.{i} T b := by
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  obtain ⟨L,ok⟩ := h
  intro Z z α e hc hr hd hs
  obtain ⟨l,P,V,hV⟩ := ok Z z α e hd hs
  exact ⟨ρ,L,l,P,hasSheet_of_boundary P.X V hV⟩

omit [NumberField K] in
/-- No period or sheet promise is necessary for a zero-dimensional generic atlas. -/
theorem sheets_of_dim_le_zero (hd : topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 0) :
    NodeSheets.{i} T b := by
  intro Z z α e hc hr hz _
  exact (not_lt_of_ge ((pullback.lift z α e).isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hd) hz).elim

omit [NumberField K] in
private theorem placeSheet_nonempty (ρ : K →+* ℂ)
    [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    {Z : Scheme.{0}} {z : Z ⟶ Sp K} {α : Z ⟶ D.U} (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    (hd : 0 < topologicalKrullDim Z) (hs : NodeSaturated D α z) (l : ℕ) :
    Nonempty (PlaceSheet ρ L z α l) := by
  have sq := IsPullback.of_hasPullback z (Sp.map ρ)
  exact ⟨(exists_place_sheet (D := D) (b := b) (z := z) (α := α) ρ L e hd hs sq l).choose⟩

omit [NumberField K] in
/-- Exact obstruction for this route (not a necessary condition for arbitrary
enumeration algorithms). Failure gives *one* K-node defeating every available
place/lift. At each depth models actually exist, yet none has a general-type
sheet, a canonical hyperplane cut or a big retained log boundary on the base. -/
theorem not_node_sheets_iff : ¬ NodeSheets.{i} T b ↔
    ∃ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
      (_ : IsClosedImmersion (pullback.lift z α e)) (_ : AlgebraicGeometry.IsReduced Z),
      0 < topologicalKrullDim Z ∧ NodeSaturated D α z ∧
      ∀ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
        ∀ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) (l : ℕ),
          Nonempty (PlaceSheet ρ L z α l) ∧ ∀ P : PlaceSheet ρ L z α l,
            ¬ P.X.r.HasSheet ∧ ¬ CanonicalCut P.X.T.B.Z (pullLine P.X.j) ∧
            ∀ V : WindowCompletion P.Q.O,
              ¬ Big (logCanonical V.T.π ((P.N.frameOn P.ec P.C P.Q P.hQ L.cover).maxBoundary V.tori)) := by
  constructor
  · intro hn
    obtain ⟨ha,hft⟩ := node_projection_of_chart T
    unfold NodeSheets at hn
    simp only [not_forall] at hn
    obtain ⟨Z,z,α,e,hc,hr,hd,hs,fail⟩ := hn
    refine ⟨Z,z,α,e,hc,hr,hd,hs,?_⟩
    intro ρ
    let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
    intro L l
    refine ⟨placeSheet_nonempty (D := D) b ρ L (z := z) (α := α) e hd hs l, ?_⟩
    intro R
    have no : ¬ R.X.r.HasSheet := fun h => fail ⟨ρ,L,l,R,h⟩
    exact ⟨no,fun cut => no (R.X.T.hasSheet_of_section R.X.j cut),
      fun V big => no (hasSheet_of_boundary R.X V big)⟩
  · rintro ⟨Z,z,α,e,hc,hr,hd,hs,fail⟩ good
    obtain ⟨ρ,L,l,P,ok⟩ := good Z z α e hd hs
    exact ((fail ρ L l).2 P).1 ok

/-- One open of one finite realization per positive K-node. Neither its
compactification nor its base has to be of general type. -/
def NodeTargets : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    0 < topologicalKrullDim Z → NodeSaturated D α z →
    ∃ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
      ∃ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) (l : ℕ)
        (P : PlaceSheet ρ L z α l), QuotientTarget P.X.r

omit [NumberField K] in
theorem targets_of_sheets (h : NodeSheets.{i} T b) : NodeTargets.{i} T b := by
  intro Z z α e hc hr hd hs
  obtain ⟨ρ,L,l,P,hP⟩ := h Z z α e hd hs
  exact ⟨ρ,L,l,P,quotient_of_sheet hP⟩

/-- Only action-connected, positive-dimensional closed nodes over K are
tested. The given action already implies saturation on all test schemes.
No assertion is made about geometric connectedness or irreducibility. -/
def ConnectedTargets : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    0 < topologicalKrullDim Z → ∀ C : AtlasAction D α z, C.SaturatedConnected →
    ∃ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
      ∃ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) (l : ℕ)
        (P : PlaceSheet ρ L z α l), QuotientTarget P.X.r

omit [NumberField K] in
theorem connected_targets_of_targets (h : NodeTargets.{i} T b) : ConnectedTargets.{i} T b := by
  intro Z z α e hc hr hd C _
  exact h Z z α e hd ((nodeSaturated_iff D α z).mpr ⟨C.act,C.over,C.source⟩)

theorem condition_of_connected_targets (h : ConnectedTargets.{i} T b) : CertificateCondition D b := by
  apply chart_condition_of_complex T
  apply patches_of_connected
  intro Z z α e hc hr ha ht hd C hC M hm
  obtain ⟨ρ,L,l,P,hP⟩ := h Z z α e hd C hC
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  exact P.complex_of_window M hm (window_of_quotient P.N P.ec P.C P.Q P.X.r hP)

theorem condition_of_targets (h : NodeTargets.{i} T b) : CertificateCondition D b :=
  condition_of_connected_targets T b (connected_targets_of_targets T b h)

/-- Failure of the certificate condition produces an action-connected K-node failing
at every depth and for every available place/lift. In particular *every*
map from an irreducible open of any of these models to a smooth projective
curve of positive canonical degree is constant on points (`OpenTarget.of_curve`). -/
theorem connected_obstruction_of_no_certificate (h : ¬ CertificateCondition D b) :
    ∃ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
      (_ : IsClosedImmersion (pullback.lift z α e)) (_ : AlgebraicGeometry.IsReduced Z)
      (C : AtlasAction D α z),
      0 < topologicalKrullDim Z ∧ NodeSaturated D α z ∧ C.SaturatedConnected ∧
      ∀ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
        ∀ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) (l : ℕ),
          Nonempty (PlaceSheet ρ L z α l) ∧ ∀ P : PlaceSheet ρ L z α l,
            ¬ QuotientTarget P.X.r ∧ ¬ OpenTarget P.Q.O ∧ ¬ OpenTarget P.X.T.B.Z := by
  have hn : ¬ ConnectedTargets.{i} T b := mt (condition_of_connected_targets T b) h
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  unfold ConnectedTargets at hn
  simp only [not_forall] at hn
  obtain ⟨Z,z,α,e,hc,hr,hd,C,hC,fail⟩ := hn
  have hs : NodeSaturated D α z := (nodeSaturated_iff D α z).mpr ⟨C.act,C.over,C.source⟩
  refine ⟨Z,z,α,e,hc,hr,C,hd,hs,hC,?_⟩
  intro ρ
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  intro L l
  refine ⟨placeSheet_nonempty (D := D) b ρ L (z := z) (α := α) e hd hs l, ?_⟩
  intro P
  have bad : ¬ QuotientTarget P.X.r := fun hP => fail ⟨ρ,L,l,P,hP⟩
  exact ⟨bad,mt (quotient_of_base P.X) bad,mt (quotient_of_model P.X) bad⟩

theorem obstruction_of_no_certificate (h : ¬ CertificateCondition D b) :
    ∃ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
      (_ : IsClosedImmersion (pullback.lift z α e)) (_ : AlgebraicGeometry.IsReduced Z),
      0 < topologicalKrullDim Z ∧ NodeSaturated D α z ∧
      ∀ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
        ∀ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) (l : ℕ),
          Nonempty (PlaceSheet ρ L z α l) ∧ ∀ P : PlaceSheet ρ L z α l,
            ¬ QuotientTarget P.X.r ∧ ¬ OpenTarget P.Q.O ∧ ¬ OpenTarget P.X.T.B.Z := by
  obtain ⟨Z,z,α,e,hc,hr,_,hd,hs,_,bad⟩ := connected_obstruction_of_no_certificate.{i} T b h
  exact ⟨Z,z,α,e,hc,hr,hd,hs,bad⟩

theorem condition_of_sheets (h : NodeSheets.{i} T b) : CertificateCondition D b :=
  condition_of_targets T b (targets_of_sheets T b h)
end Nodes

/-- Same arithmetic presentation and unique answer as in Theorem 3.2.
The sheet promise is semantic and does not enter the input alphabet. -/
def EnumeratesWithNodeSheets (g : PlaceRaw.Input →. Reply) : Prop :=
  ∀ (c : PlaceRaw.Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
      (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
      (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
      (_ : PlaceRaw.Represents c K rows v p q E unitCode invCode)
      (S : Finset (FinPlace K)) (h : PlaceInput.Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme)
      (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
      [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
      [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
      (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (T : Chart D U A B d w k),
      letI := coefficients T
      ∀ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
      NodeSheets.{i} T h.generic → ∃! l, PlaceBoundary.Answer g c T t.present h.generic l

theorem enumerates_of_node_sheets {g : PlaceRaw.Input →. Reply}
    (hg : EnumeratesWithCertificates.{u,v} g) : EnumeratesWithNodeSheets.{u,v,i} g := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE hn
  exact hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
    (condition_of_sheets T h.generic hn)

/-- Conditional §5.1 using only the §2.1 machine for arithmetic. The missing
geometric implication is from the local period condition to `NodeSheets`. -/
theorem Hypothesis21.node_sheet_enumeration (h : Hypothesis21) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithNodeSheets.{u,v,i} g := by
  obtain ⟨cut,hrec,hcut⟩ := h.cutsTarget
  obtain ⟨g,hg,hc,he⟩ := certificate_enumeration_of_cut.{u,v} cut hrec hcut
  exact ⟨g,hg,hc,he,enumerates_of_node_sheets he⟩

/-- No arithmetic premise remains when using the checked §2 result. The
semantic promise in `EnumeratesWithNodeSheets` remains indispensable to this
proof; in particular this is not a proof of Theorem 5.1 from lifts alone. -/
theorem node_sheet_enumeration :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithNodeSheets.{u,v,i} g :=
  checked_hypothesis21.node_sheet_enumeration

/-- Conditional reduction to the exact lift-only specification. The argument
`step` is the remaining geometry, not a field of `RealLocalLift`. It concerns
only the presented charts and the generic map of their given place inputs.
The same program works before any place, lift or target is chosen. -/
theorem enumeration_of_connected_targets_for_lifts
    (step : ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
      (rows : List (List (𝓞 K))) (S : Finset (FinPlace K)) (h : PlaceInput.Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
      {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      {d w k : ℕ} (T : Chart D U A B d w k) (ρ : K →+* ℂ),
      letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
      RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
        ConnectedTargets.{i} T h.generic) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithLift.{u,v,i} g (fun _ => True) := by
  obtain ⟨g,hg,hc,he,_⟩ := node_sheet_enumeration.{u,v,i}
  refine ⟨g,hg,hc,he,?_⟩
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE lift
  obtain ⟨ρ,L,_⟩ := lift
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  exact he c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
    (condition_of_connected_targets T h.generic (step K rows S h D T ρ L))

/-- Compatibility with the previous reduction testing all nodes. -/
theorem enumeration_of_targets_for_lifts
    (step : ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
      (rows : List (List (𝓞 K))) (S : Finset (FinPlace K)) (h : PlaceInput.Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
      {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      {d w k : ℕ} (T : Chart D U A B d w k) (ρ : K →+* ℂ),
      letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
      RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
        NodeTargets.{i} T h.generic) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithLift.{u,v,i} g (fun _ => True) := by
  apply enumeration_of_connected_targets_for_lifts.{u,v,i}
  intro K _ rows S h D _ U A B _ _ _ _ d w k T ρ
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  intro L
  exact connected_targets_of_targets T h.generic (step K rows S h D T ρ L)

#print axioms OpenTarget.of_curve
#print axioms quotient_of_base
#print axioms quotient_of_model
#print axioms quotient_of_sheet
#print axioms window_of_target
#print axioms window_of_quotient
#print axioms window_of_finite_etale
#print axioms complex_of_normalization_piece
#print axioms complex_of_clopen
#print axioms patches_of_connected
#print axioms connected_targets_of_targets
#print axioms condition_of_connected_targets
#print axioms connected_obstruction_of_no_certificate
#print axioms enumeration_of_connected_targets_for_lifts
#print axioms targets_of_sheets
#print axioms condition_of_targets
#print axioms obstruction_of_no_certificate
#print axioms enumeration_of_targets_for_lifts
#print axioms checked_hypothesis21
#print axioms not_node_sheets_iff
#print axioms node_sheet_enumeration
#print axioms hasSheet_of_boundary
#print axioms sheets_of_det_lift
#print axioms sheets_of_boundary
#print axioms sheets_of_dim_le_zero
#print axioms condition_of_sheets
#print axioms enumerates_of_node_sheets
#print axioms Hypothesis21.node_sheet_enumeration
#print axioms uniform_twisted_sections
#print axioms refined_sections
end SheetSections

#print axioms isIso_of_dim_le_zero
#print axioms Single.positive
#print axioms exists_input
#print axioms exists_checks_iff_big
#print axioms compile_exact
#print axioms geometric_of_rational
#print axioms chart_test_iff
#print axioms presents_of_checks
#print axioms checks_iff_presents
#print axioms encode_section
#print axioms Presents.section
#print axioms exists_checks
#print axioms closedCode_exists
#print axioms Exceptional.single
#print axioms compile
#print axioms Hypothesis21.cutsTarget
#print axioms hypothesis21_iff_cutsTarget
#print axioms Hypothesis21.node_det_enumeration
end Positive.Whole.HypothesisCut
end
