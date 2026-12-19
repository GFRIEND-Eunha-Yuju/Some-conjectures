import ConeGlue
import ConeSmooth
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Birational.Birational
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense

/-!
# Geometry of the glued resolution of the quotient cone in §7

The valuative criterion is applied to the actual pushout of invariant charts.
On the overlap the two invariant slopes are reciprocal. Once one slope is
integral, so is every function on its chart, by the two quadratic equations.
-/

noncomputable section
namespace Q478.Cone.QuotientModel.Resolution.ComplexCharts.Glue
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Scheme.IdealSheafData ComplexFibre Q478.Branch
open scoped nonZeroDivisors

set_option synthInstance.maxSize 4800
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

local instance upstairs (i : Axis) : CommRing (Resolution.Chart i) := (chart i).toCommRing
local instance downstairs (i : Axis) : CommRing (Downstairs i) := (fixed i).toCommRing

private def flipAxis : Axis → Axis | .a => .b | .b => .a

section Points
variable {R S : Type} [CommRing R] [CommRing S] {i : Axis}

private def coordHom (x : (YSpec i).pt R) := ((chartMap i).pt x).toRingHom
private def baseHom (x : (Sp D).pt R) := (base.pt x).toRingHom
private def slopeVal (x : (YSpec i).pt R) := coordHom x (ratio i (flipAxis i))

private lemma chart_sq (i : Axis) : IsPullback (chartMap i) (contraction i) (resolutionMap i) base :=
  IsPullback.of_hasPullback _ _

private lemma coord_map (x : (YSpec i).pt R) (f : R →+* S) :
    coordHom (x.map f) = f.comp (coordHom x) := by
  rw [coordHom,Scheme.pt.pt_map,Sp.toRingHom_map]; rfl

private lemma slope_map (x : (YSpec i).pt R) (f : R →+* S) : slopeVal (x.map f) = f (slopeVal x) := by
  rw [slopeVal,coord_map]; rfl

private lemma base_map (x : (Sp D).pt R) (f : R →+* S) :
    baseHom (x.map f) = f.comp (baseHom x) := by
  rw [baseHom,Scheme.pt.pt_map,Sp.toRingHom_map]; rfl

private lemma coord_base (x : (YSpec i).pt R) :
    (coordHom x).comp (resolve i) = baseHom ((contraction i).pt x) := by
  have e := (chart_sq i).pt_comm x
  change (Sp.map (resolve i)).pt _ = _ at e
  rw [Sp.map_pt] at e
  exact (Sp.toRingHom_pt _).symm.trans (congrArg Scheme.pt.toRingHom e)

private lemma pt_mk (i : Axis) (x : (Sp D).pt R) (f : Downstairs i →+* R)
    (h : f.comp (resolve i) = baseHom x) :
    ∃ y : (YSpec i).pt R, coordHom y = f ∧ (contraction i).pt y = x := by
  have he : (resolutionMap i).pt (Sp.pt f) = base.pt x := by
    change (Sp.map (resolve i)).pt _ = _
    rw [Sp.map_pt,Sp.toRingHom_pt,h,baseHom,Sp.pt_toRingHom]
  refine ⟨(chart_sq i).ptLift _ _ he,?_,(chart_sq i).ptLift_snd ..⟩
  rw [coordHom,(chart_sq i).ptLift_fst,Sp.toRingHom_pt]

private lemma charts_pt [IsLocalRing R] (z : Resolved.pt R) :
    ∃ i, ∃ x : (YSpec i).pt R, (attachChart i).pt x = z := by
  obtain ⟨i,y,hy⟩ := chart_cover z.support
  exact ⟨i, (Scheme.pt.mem_range_pt_iff _ _).mpr ⟨y,hy⟩⟩

private lemma attach_pt (x : (YSpec i).pt R) :
    blowdown.pt ((attachChart i).pt x) = (contraction i).pt x := by
  rw [← Scheme.pt.pt_comp,attach_comm]

private lemma leg_exists (x : (YSpec i).pt R) (h : IsUnit (slopeVal x)) :
    ∃ w : Overlap.pt R, (leg i).pt w = x := by
  let f : Joint i (flipAxis i) →+* R :=
    IsLocalization.Away.lift (ratio i (flipAxis i)) (g := coordHom x) h
  have hf : (Sp.map (inclusion i (flipAxis i))).pt (Sp.pt f) = (chartMap i).pt x := by
    rw [Sp.map_pt,Sp.toRingHom_pt]
    have h' : f.comp (inclusion i (flipAxis i)) = coordHom x := RingHom.ext fun a =>
      IsLocalization.Away.lift_eq _ (g := coordHom x) h a
    rw [h',coordHom,Sp.pt_toRingHom]
  suffices ∃ p : (Sp (Joint .a .b)).pt R, (arm i).pt p = (chartMap i).pt x by
    obtain ⟨p,hp⟩ := this
    exact ⟨(leg_cartesian i).ptLift _ _ hp, (leg_cartesian i).ptLift_snd ..⟩
  cases i with
  | a => exact ⟨_,hf⟩
  | b =>
    have := transition_iso .a .b
    obtain ⟨p,hp⟩ := (Sp.map (transition .a .b)).pt_bijective.surjective (Sp.pt f)
    refine ⟨p,?_⟩
    rw [arm,Scheme.pt.pt_comp,hp]
    exact hf

private lemma slopes_overlap (w : Overlap.pt R) :
    slopeVal ((leg .b).pt w) * slopeVal ((leg .a).pt w) = 1 := by
  let p := overlapMap.pt w
  unfold slopeVal coordHom
  rw [← (leg_cartesian .b).pt_comm,← (leg_cartesian .a).pt_comm,arm,arm,
    Scheme.pt.pt_comp,Sp.map_pt,Sp.map_pt,Sp.map_pt,Sp.toRingHom_pt,Sp.toRingHom_pt,
    Sp.toRingHom_pt]
  exact (map_mul p.toRingHom _ _).symm.trans
    ((congrArg p.toRingHom (transition_ratio .a .b)).trans (map_one _))

private lemma switch_chart (x : (YSpec i).pt R) (h : IsUnit (slopeVal x)) :
    ∃ y : (YSpec (flipAxis i)).pt R, (attachChart (flipAxis i)).pt y = (attachChart i).pt x ∧
      slopeVal y * slopeVal x = 1 := by
  obtain ⟨w,rfl⟩ := leg_exists x h
  refine ⟨(leg (flipAxis i)).pt w,?_,?_⟩
  · rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp]
    cases i <;> simp only [flipAxis,glued_overlap]
  · cases i
    · exact slopes_overlap w
    · rw [mul_comm]; exact slopes_overlap w

private lemma meet {x : YSpec .a} {y : YSpec .b} (e : attachChart .a x = attachChart .b y) :
    x ∈ Set.range (leg .a) := by
  obtain ⟨k,f,g,z,hx,_⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span (leg .a) (leg .b))
    (i := WalkingSpan.left) (j := WalkingSpan.right) (xi := x) (xj := y)).mp e
  change WidePushoutShape.Hom k (some WalkingPair.left) at f
  change WidePushoutShape.Hom k (some WalkingPair.right) at g
  cases f <;> cases g
  exact ⟨z,hx⟩

private lemma cross {x : (YSpec .a).pt R} {y : (YSpec .b).pt R} [IsLocalRing R]
    (h : (attachChart .a).pt x = (attachChart .b).pt y) : slopeVal y * slopeVal x = 1 := by
  obtain ⟨w,rfl⟩ := (Scheme.pt.mem_range_pt_iff (leg .a) x).mpr (meet
    (show attachChart .a x.support = attachChart .b y.support from congrArg Scheme.pt.support h))
  rw [← Scheme.pt.pt_comp,glued_overlap,Scheme.pt.pt_comp] at h
  rw [← (attachChart .b).pt_injective h]
  exact slopes_overlap w

end Points

/-! ## Integrality in the chart selected by the valuation -/
section Valuations
variable {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K] {i : Axis}

omit [IsDomain V] [ValuationRing V] in
private lemma upstairs_integral {F : Type} [Field F] [Algebra V F]
    (u : QuotientRing →+* V) (g : Resolution.Chart i →+* F)
    (hu : ∀ r, g (Resolution.pullback i r.val) = algebraMap V F (u r))
    (hs : _root_.IsIntegral V (g (ratio i (flipAxis i)).val))
    (z : Resolution.Chart i) : _root_.IsIntegral V (g z) := by
  have ht : _root_.IsIntegral V (g (direction i .a)) ∧
      _root_.IsIntegral V (g (direction i .b)) := by
    cases i
    · rw [direction_a, map_one]; exact ⟨isIntegral_one, hs⟩
    · rw [direction_b, map_one]; exact ⟨hs, isIntegral_one⟩
  have hd (j : Ray) : _root_.IsIntegral V (g (direction i j)) := by
    cases j with
    | a => exact ht.1
    | b => exact ht.2
    | c =>
      apply _root_.IsIntegral.of_pow (by decide : 0 < 2)
      rw [← map_pow, (directions_sq i).1, map_add, map_pow, map_pow]
      exact (ht.1.pow _).add (ht.2.pow _)
    | d =>
      apply _root_.IsIntegral.of_pow (by decide : 0 < 2)
      rw [← map_pow, (directions_sq i).2, map_add, map_mul, map_pow, map_pow,
        map_ofNat, ← one_add_one_eq_two (R := F)]
      exact (ht.1.pow _).add ((isIntegral_one.add isIntegral_one).mul (ht.2.pow _))
  have hb (r : Cover parameter) : _root_.IsIntegral V (g (Resolution.pullback i r)) :=
    _root_.IsIntegral.map_of_comp_eq u (g.comp (Resolution.pullback i))
      (RingHom.ext fun a => (hu a).symm) ((cover_integral parameter).1 r)
  obtain ⟨z,hz⟩ := z
  change z ∈ Algebra.adjoin (Cover parameter) (Set.range (fraction i)) at hz
  induction hz using Algebra.adjoin_induction with
  | mem z h => obtain ⟨j,rfl⟩ := h; exact hd j
  | algebraMap r => exact hb r
  | add a b ha hb ha' hb' =>
    change _root_.IsIntegral V (g (⟨a,ha⟩ + ⟨b,hb⟩))
    rw [map_add]; exact ha'.add hb'
  | mul a b ha hb ha' hb' =>
    change _root_.IsIntegral V (g (⟨a,ha⟩ * ⟨b,hb⟩))
    rw [map_mul]; exact ha'.mul hb'

private lemma coord_integer (x : (Sp D).pt V) (y : (YSpec i).pt K)
    (h : (contraction i).pt y = x.map (algebraMap V K))
    (hs : IsLocalization.IsInteger V (slopeVal y)) (a : Downstairs i) :
    ∃ v, algebraMap V K v = coordHom y a := by
  let F := AlgebraicClosure K
  let l := algebraMap K F
  have : IsFinite (projection i) := (projection_finite_etale i).1
  have := projection_surjective i
  obtain ⟨p,hp⟩ := (projection i).ac_surjective (Sp.pt (l.comp (coordHom y)))
  let g : Resolution.Chart i →+* F := p.toRingHom
  have hg (b : Downstairs i) : g b.val = l (coordHom y b) := by
    change (Sp.map (algebraMap (Downstairs i) (Resolution.Chart i))).pt _ = _ at hp
    rw [Sp.map_pt] at hp
    exact DFunLike.congr_fun (Sp.ptEquiv.symm.injective hp) b
  have hu (r : QuotientRing) : g (Resolution.pullback i r.val) =
      algebraMap V F (baseHom x r) := by
    rw [← resolve_val, hg, ← RingHom.comp_apply (coordHom y) (resolve i), coord_base, h, base_map]
    rfl
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  apply (isIntegral_algebraMap_iff (B := F)).mp
  change _root_.IsIntegral V (l (coordHom y a))
  rw [← hg]
  apply upstairs_integral (baseHom x) g hu
  obtain ⟨s,hs⟩ := hs
  rw [hg, ← slopeVal, ← hs]
  exact isIntegral_algebraMap (x := s) (A := F)

private lemma extend_chart (x : (Sp D).pt V) (y : (YSpec i).pt K)
    (h : (contraction i).pt y = x.map (algebraMap V K))
    (hs : IsLocalization.IsInteger V (slopeVal y)) :
    ∃ z : Resolved.pt V, z.map (algebraMap V K) = (attachChart i).pt y ∧ blowdown.pt z = x := by
  let e := algebraMap V K
  have hi : Function.Injective e := IsFractionRing.injective V K
  choose f hf using coord_integer x y h hs
  let g : Downstairs i →+* V :=
    { toFun := f
      map_zero' := hi (by rw [hf, map_zero, map_zero])
      map_one' := hi (by rw [hf, map_one, map_one])
      map_add' := fun a b => hi (by rw [hf, map_add, map_add, hf, hf])
      map_mul' := fun a b => hi (by rw [hf, map_mul, map_mul, hf, hf]) }
  have hg : e.comp g = coordHom y := RingHom.ext hf
  have he : g.comp (resolve i) = baseHom x := by
    have hh : e.comp (g.comp (resolve i)) = e.comp (baseHom x) := by
      rw [← RingHom.comp_assoc,hg,coord_base,h,base_map]
    exact RingHom.ext fun a => hi (DFunLike.congr_fun hh a)
  obtain ⟨t,ht,ht'⟩ := pt_mk i x g he
  refine ⟨(attachChart i).pt t,?_,(attach_pt t).trans ht'⟩
  rw [← Scheme.pt.pt_map]
  apply congrArg (attachChart i).pt
  apply (chart_sq i).pt_ext
  · apply Sp.ptEquiv.injective
    change coordHom (t.map e) = coordHom y
    rw [coord_map,ht,hg]
  · rw [Scheme.pt.pt_map,ht',h]

private lemma extend_val (x : (Sp D).pt V) (y : Resolved.pt K)
    (h : blowdown.pt y = x.map (algebraMap V K)) :
    ∃ z : Resolved.pt V, z.map (algebraMap V K) = y ∧ blowdown.pt z = x := by
  obtain ⟨i,t,rfl⟩ := charts_pt y
  by_cases hs : IsLocalization.IsInteger V (slopeVal t)
  · exact extend_chart x t ((attach_pt t).symm.trans h) hs
  have hn : slopeVal t ≠ 0 := by
    intro e
    exact hs ⟨0,(map_zero _).trans e.symm⟩
  obtain ⟨u,hu,he⟩ := switch_chart t (isUnit_iff_ne_zero.mpr hn)
  rw [← hu] at h ⊢
  apply extend_chart x u ((attach_pt u).symm.trans h)
  rw [eq_inv_of_mul_eq_one_left he]
  exact (ValuationRing.isInteger_or_isInteger V (slopeVal t)).resolve_left hs

omit [IsDomain V] [ValuationRing V] [Algebra V K] [IsFractionRing V K] in
private lemma unique_same (e : V →+* K) (he : Function.Injective e)
    (x y : (YSpec i).pt V) (h : ((attachChart i).pt x).map e = ((attachChart i).pt y).map e) :
    (attachChart i).pt x = (attachChart i).pt y := by
  rw [← Scheme.pt.pt_map,← Scheme.pt.pt_map] at h
  have hx := (attachChart i).pt_injective h
  apply congrArg (attachChart i).pt
  apply (chart_sq i).pt_ext
  · have hh := congrArg coordHom hx
    rw [coord_map,coord_map] at hh
    exact Sp.ptEquiv.injective (RingHom.ext fun a => he (DFunLike.congr_fun hh a))
  · have hh := congrArg (fun z => ((contraction i).pt z).toRingHom) hx
    simp only [Scheme.pt.pt_map,Sp.toRingHom_map] at hh
    exact Sp.ptEquiv.injective (RingHom.ext fun a => he (DFunLike.congr_fun hh a))

omit [IsDomain V] [ValuationRing V] [Algebra V K] [IsFractionRing V K] in
private lemma unique_cross (e : V →+* K) (he : Function.Injective e)
    (x : (YSpec .a).pt V) (y : (YSpec .b).pt V)
    (h : ((attachChart .a).pt x).map e = ((attachChart .b).pt y).map e) :
    (attachChart .a).pt x = (attachChart .b).pt y := by
  have hs : slopeVal y * slopeVal x = 1 := by
    apply he
    rw [map_mul,map_one,← slope_map,← slope_map]
    rw [← Scheme.pt.pt_map,← Scheme.pt.pt_map] at h
    exact cross h
  obtain ⟨t,ht,_⟩ := switch_chart x (isUnit_of_mul_isUnit_right (hs ▸ isUnit_one))
  rw [← ht] at h ⊢
  exact unique_same e he t y h

omit [Algebra V K] [IsFractionRing V K] in
private lemma unique_val (e : V →+* K) (he : Function.Injective e) :
    Function.Injective (fun z : Resolved.pt V => z.map e) := by
  intro x y h
  obtain ⟨i,t,rfl⟩ := charts_pt x
  obtain ⟨j,u,rfl⟩ := charts_pt y
  cases i <;> cases j
  · exact unique_same e he t u h
  · exact unique_cross e he t u h
  · exact (unique_cross e he u t h.symm).symm
  · exact unique_same e he t u h
end Valuations

/-- The extension and uniqueness assertions include valuations centred on the vertex. -/
theorem valuative_blowdown : ValuativeCriterion blowdown := by
  intro s
  let x : (Sp D).pt s.R := ⟨s.i₂⟩
  let z : Resolved.pt s.K := ⟨s.i₁⟩
  have h : blowdown.pt z = x.map (algebraMap s.R s.K) := Scheme.pt.ext s.commSq.w
  obtain ⟨y,hy,hx⟩ := extend_val x z h
  refine ⟨⟨⟨y.hom,congrArg Scheme.pt.hom hy,congrArg Scheme.pt.hom hx⟩,fun l => ?_⟩⟩
  apply CommSq.LiftStruct.ext
  exact congrArg Scheme.pt.hom (unique_val _ (IsFractionRing.injective s.R s.K)
    (a₁ := (⟨l.l⟩ : Resolved.pt s.R)) (a₂ := y) ((Scheme.pt.ext l.fac_left).trans hy.symm))

private theorem compact_resolved : CompactSpace Resolved := by
  have hc (i : Axis) : IsCompact (Set.range (attachChart i)) := by
    have : CompactSpace (YSpec i) := by unfold YSpec; infer_instance
    exact isCompact_range (attachChart i).continuous
  refine ⟨((hc .a).union (hc .b)).of_isClosed_subset isClosed_univ ?_⟩
  intro z _
  obtain ⟨i,x,hx⟩ := chart_cover z
  cases i
  · exact Or.inl ⟨x,hx⟩
  · exact Or.inr ⟨x,hx⟩

/-- Properness of the glued cone contraction, over the actual complex quotient. -/
theorem proper_blowdown : IsProper blowdown := by
  have := compact_resolved
  have := (smooth_glued smoothN_πY).smooth
  have := LocallyOfFiniteType.isLocallyNoetherian (blowdown ≫ πX)
  have := locallyOfFiniteType_of_comp blowdown πX
  exact IsProper.of_valuativeCriterion blowdown valuative_blowdown

/-! ## The inverse away from the vertex -/

/-- The ideal of the vertex on the complex base change. -/
def vertexIdealX : (Sp D).IdealSheafData := (Sp.ideal center).comap base

/-- The complement of the vertex, i.e. the union of the two radial principal opens. -/
def away : (Sp D).Opens := vertexIdealX.support.compl

theorem exc_eq_comap : exc blowdown = vertexIdealX.comap blowdown :=
  comap_comp _ _ _

theorem mem_exc_iff (z : Resolved) : z ∈ (exc blowdown).support ↔ blowdown z ∉ away := by
  rw [exc_eq_comap,support_comap]
  exact not_not.symm

theorem dense_preimage_away : Dense ((blowdown ⁻¹ᵁ away) : Set Resolved) := by
  have h := exceptional_cartier.dense_compl
  rw [exc_eq_comap,support_comap] at h
  exact h

section Inverse
variable {R : Type} [CommRing R] {i : Axis}

private lemma coord_over {x : (Sp D).pt R} {y : (YSpec i).pt R}
    (h : (contraction i).pt y = x) (r : QuotientRing) :
    coordHom y (resolve i r) = baseHom x r :=
  DFunLike.congr_fun ((coord_base y).trans (congrArg baseHom h)) r

private lemma chart_inverse (x : (Sp D).pt R) (h : IsUnit (baseHom x (axis i))) :
    ∃! y : (YSpec i).pt R, (contraction i).pt y = x := by
  let l := Localization.awayLift (baseHom x) (axis i) h
  let e := resolveAway i
  let f := (l.comp e.symm.toRingHom).comp
    (algebraMap (Downstairs i) (Localization.Away (resolve i (axis i))))
  have hf : f.comp (resolve i) = baseHom x := by
    apply RingHom.ext
    intro r
    have he : e (algebraMap _ (Localization.Away (axis i)) r) =
        algebraMap _ (Localization.Away (resolve i (axis i))) (resolve i r) := by
      change Localization.awayMap (resolve i) (axis i) _ = _
      simp [Localization.awayMap, IsLocalization.Away.map]
    change l (e.symm (algebraMap _ _ (resolve i r))) = _
    rw [← he, e.symm_apply_apply]
    exact IsLocalization.Away.lift_eq _ (g := baseHom x) h r
  obtain ⟨y,_,hy⟩ := pt_mk i x f hf
  refine ⟨y,hy,fun z hz => (chart_sq i).pt_ext ?_ (hz.trans hy.symm)⟩
  apply Sp.ptEquiv.injective
  change coordHom z = coordHom y
  apply RingHom.ext
  intro a
  obtain ⟨r,n,hr⟩ := Localization.awayMap_surjective_iff.mp (resolve_away_bijective i).2 a
  apply (h.pow n).mul_left_cancel
  have ev (t : (YSpec i).pt R) (ht : (contraction i).pt t = x) :
      baseHom x (axis i) ^ n * coordHom t a = baseHom x r := by
    rw [← coord_over ht (axis i), ← map_pow, ← map_mul, ← hr, coord_over ht]
  exact (ev z hz).trans (ev y hy).symm

variable [IsLocalRing R]

theorem mem_away_iff (x : (Sp D).pt R) : x.support ∈ away ↔
    ∃ j, IsUnit (baseHom x (axis j)) := by
  change x.support ∉ vertexIdealX.support ↔ _
  rw [vertexIdealX,support_comap]
  change (base.pt x).support ∉ (Sp.ideal center).support ↔ _
  rw [Sp.mem_support_ideal]
  refine (off_center_iff (base.pt x).support).trans ?_
  apply exists_congr
  intro j
  unfold baseHom
  suffices ∀ q : (Sp QuotientRing).pt R, q.support ∈ PrimeSpectrum.basicOpen (axis j) ↔
      IsUnit (q.toRingHom (axis j)) by exact this _
  intro q
  rw [← Sp.pt_toRingHom q,Sp.toRingHom_pt]
  exact IsLocalRing.notMem_maximalIdeal

private lemma in_chart (x : (Sp D).pt R) (h : IsUnit (baseHom x (axis i)))
    (z : Resolved.pt R) (hz : blowdown.pt z = x) :
    ∃ y : (YSpec i).pt R, (attachChart i).pt y = z := by
  obtain ⟨j,y,rfl⟩ := charts_pt z
  by_cases he : i = j
  · subst i; exact ⟨y,rfl⟩
  have e : i = flipAxis j := by cases i <;> cases j <;> first | rfl | exact (he rfl).elim
  subst i
  have hc := (attach_pt y).symm.trans hz
  rw [← coord_over hc, ← ratio_eq j (flipAxis j),map_mul] at h
  obtain ⟨w,hw,_⟩ := switch_chart y (isUnit_of_mul_isUnit_right h)
  exact ⟨w,hw⟩

private lemma unique_away (x : (Sp D).pt R) (hx : x.support ∈ away) :
    ∃! z : Resolved.pt R, blowdown.pt z = x := by
  obtain ⟨i,h⟩ := (mem_away_iff x).mp hx
  obtain ⟨y,hy,hu⟩ := chart_inverse x h
  refine ⟨(attachChart i).pt y,(attach_pt y).trans hy,fun z hz => ?_⟩
  obtain ⟨t,rfl⟩ := in_chart x h z hz
  exact congrArg (attachChart i).pt (hu t ((attach_pt t).symm.trans hz))
end Inverse

/-- The two localized ring inverses give a scheme isomorphism on every open
avoiding the vertex. The point test here runs over all local rings. -/
theorem isIso_restrict_of_le (U : (Sp D).Opens) (hU : U ≤ away) :
    IsIso (blowdown ∣_ U) := by
  have := proper_blowdown
  apply Scheme.Hom.isIso_of_localPt
  intro R _ _
  have sq := isPullback_morphismRestrict blowdown U
  have ha (x : U.toScheme.pt R) : (U.ι.pt x).support ∈ away := hU x.support.property
  constructor
  · intro x y he
    apply sq.pt_ext he
    exact (unique_away _ (ha _)).unique (sq.pt_comm x).symm
      ((sq.pt_comm y).symm.trans (congrArg U.ι.pt he.symm))
  · intro x
    obtain ⟨z,hz,_⟩ := unique_away _ (ha x)
    exact ⟨sq.ptLift x z hz.symm,sq.ptLift_fst ..⟩

theorem isIso_away : IsIso (blowdown ∣_ away) := isIso_restrict_of_le away le_rfl

/-! ## Surjectivity and birationality over the quotient -/

private lemma ft_sp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (h : f.FiniteType) : LocallyOfFiniteType (Sp.map f) := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom f))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact h

private lemma ft_X : LocallyOfFiniteType πX := by
  have := quotient_finiteType
  apply ft_sp (A := ℂ) (B := D)
  exact RingHom.finiteType_algebraMap.mpr (inferInstanceAs (Algebra.FiniteType ℂ D))

private lemma complex_point {T : Set (Sp D)} (hne : T.Nonempty) (hc : IsLocallyClosed T) :
    ∃ x : XAn, x.val.support ∈ T := by
  have := ft_X
  have := LocallyOfFiniteType.jacobsonSpace πX
  obtain ⟨z,hz,hc'⟩ := nonempty_inter_closedPoints hne hc
  refine ⟨⟨⟨pointOfClosedPoint πX z hc'⟩,?_⟩,?_⟩
  · apply Scheme.pt.ext
    change pointOfClosedPoint πX z hc' ≫ πX = Sp.map (RingHom.id ℂ)
    exact (pointOfClosedPoint_comp πX z hc').trans Sp.map_id.symm
  · change pointOfClosedPoint πX z hc' (IsLocalRing.closedPoint ℂ) ∈ T
    exact (pointOfClosedPoint_apply πX z hc' _).symm ▸ hz

/-- Every scheme point has a lift. The image is closed by properness and
contains every complex point by the explicit directions at the vertex. -/
theorem surjective_blowdown : Surjective blowdown := by
  have := proper_blowdown
  have hc : IsClosed (Set.range blowdown) := blowdown.isClosedMap.isClosed_range
  constructor
  intro z
  by_contra hn
  obtain ⟨x,hx⟩ := complex_point ⟨z,hn⟩ hc.isOpen_compl.isLocallyClosed
  obtain ⟨j,y,hy⟩ := charts_cover x
  have h : blowdown.pt ((attachChart j).pt y.val) = x.val :=
    (attach_pt _).trans (congrArg Subtype.val hy)
  exact hx ⟨_,congrArg Scheme.pt.support h⟩

theorem dense_away : Dense (away : Set (Sp D)) :=
  surjective_blowdown.1.denseRange.dense_of_mapsTo blowdown.continuous
    dense_preimage_away (fun _ hz => hz)

/-- The open isomorphism is the restriction of this very morphism. -/
def blowdownPartialIso : Scheme.PartialIso Resolved (Sp D) where
  source := blowdown ⁻¹ᵁ away
  target := away
  dense_source := dense_preimage_away
  dense_target := dense_away
  iso := by have := isIso_away; exact asIso (blowdown ∣_ away)

theorem birational_blowdown : Scheme.BirationalOver blowdown (𝟙 (Sp D)) := by
  refine ⟨blowdownPartialIso,?_⟩
  change (blowdown ∣_ away) ≫ away.ι ≫ 𝟙 _ = _
  rw [Category.comp_id,morphismRestrict_ι]
  rfl

/-! ## Exact non-isomorphism loci -/

open scoped TensorProduct

private lemma vertex_axes (x : XAn) (hx : x.val.support ∉ away) :
    (coordEquiv x).val.1.2 = (0,0) := by
  have ha (i : Axis) : baseHom x.val (axis i) = 0 := by
    by_contra hn
    exact hx ((mem_away_iff x.val).mpr ⟨i,isUnit_iff_ne_zero.mpr hn⟩)
  have hb (i : Axis) : pointEquiv x (1 ⊗ₜ[sixthRing] axis i) = 0 := by
    have h := ha i
    rw [baseHom,base,Sp.map_pt,Sp.toRingHom_pt] at h
    exact h
  exact Prod.ext (hb .a) (hb .b)

/-- The fibre in the glued scheme already contains infinitely many distinct
complex points from the first chart. -/
theorem infinite_vertex_fibre (x : XAn) (hx : x.val.support ∈ vertexIdealX.support) :
    {z : Resolved.pt ℂ | blowdown.pt z = x.val}.Infinite := by
  have h := infinite_exceptional x (vertex_axes x (fun h => h hx))
  let f : YAn .a → Resolved.pt ℂ := fun y => (attachChart .a).pt y.val
  have hf : Function.Injective f := fun _ _ e => Subtype.ext ((attachChart .a).pt_injective e)
  refine (h.image hf.injOn).mono ?_
  rintro _ ⟨y,hy,rfl⟩
  exact (attach_pt y.val).trans (congrArg Subtype.val hy)

/-- An open of the quotient admits an isomorphic inverse image exactly when
it misses the entire vertex, including its non-closed points. -/
theorem isIso_restrict_iff (U : (Sp D).Opens) : IsIso (blowdown ∣_ U) ↔ U ≤ away := by
  refine ⟨fun hi => ?_,isIso_restrict_of_le U⟩
  intro p hp
  change p ∉ vertexIdealX.support
  intro hv
  obtain ⟨x,hx,hv'⟩ := complex_point (T := (U : Set _) ∩ vertexIdealX.support)
    ⟨p,hp,hv⟩ (U.isOpen.isLocallyClosed.inter vertexIdealX.support.isClosed.isLocallyClosed)
  apply infinite_vertex_fibre x hv'
  apply Set.Subsingleton.finite
  intro z hz w hw
  have sq := isPullback_morphismRestrict blowdown U
  let t := x.val.restrict U hx
  have ht : U.ι.pt t = x.val := x.val.pt_restrict U hx
  have ez : U.ι.pt t = blowdown.pt z := ht.trans (Eq.symm hz)
  have ew : U.ι.pt t = blowdown.pt w := ht.trans (Eq.symm hw)
  have he : sq.ptLift t z ez = sq.ptLift t w ew := (blowdown ∣_ U).pt_injective
    ((sq.ptLift_fst ..).trans (sq.ptLift_fst ..).symm)
  exact (sq.ptLift_snd t z ez).symm.trans ((congrArg (blowdown ⁻¹ᵁ U).ι.pt he).trans
    (sq.ptLift_snd ..))

theorem vertex_eq_nonIso : (vertexIdealX.support : Set (Sp D)) =
    {x | ¬ ∃ U : (Sp D).Opens, x ∈ U ∧ IsIso (blowdown ∣_ U)} := by
  ext x
  constructor
  · rintro hx ⟨U,hU,hi⟩
    exact ((isIso_restrict_iff U).mp hi hU) hx
  · intro hx
    by_contra hn
    exact hx ⟨away,hn,isIso_away⟩

private lemma inj_away {z w : Resolved} (hz : blowdown z ∈ away)
    (h : blowdown z = blowdown w) : z = w := by
  have := isIso_away
  have hi : IsOpenImmersion ((blowdown ⁻¹ᵁ away).ι ≫ blowdown) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have hw : blowdown w ∈ away := h ▸ hz
  have e : (⟨z,hz⟩ : (blowdown ⁻¹ᵁ away).toScheme) = ⟨w,hw⟩ :=
    ((blowdown ⁻¹ᵁ away).ι ≫ blowdown).isOpenEmbedding.injective h
  exact congrArg Subtype.val e

/-- Every section on an open is an inverse there. Indeed the section of the
restricted separated map is closed, and its image contains the dense open
where the blowdown is an isomorphism. The inverse image is smooth, hence reduced. -/
theorem isIso_restrict_of_section (U : (Sp D).Opens) (s : U.toScheme ⟶ Resolved)
    (hs : s ≫ blowdown = U.ι) : IsIso (blowdown ∣_ U) := by
  have := proper_blowdown
  let g := blowdown ∣_ U
  let j := (blowdown ⁻¹ᵁ U).ι
  have sq := isPullback_morphismRestrict blowdown U
  let t := sq.lift (𝟙 _) s ((Category.id_comp _).trans hs.symm)
  have ht : t ≫ g = 𝟙 _ := sq.lift_fst ..
  have hcomp : IsClosedImmersion (t ≫ g) := by rw [ht]; infer_instance
  have hc := IsClosedImmersion.of_comp t g
  have hd : Dense (Set.range t) := by
    refine (dense_preimage_away.preimage j.isOpenEmbedding.isOpenMap).mono ?_
    intro v hv
    refine ⟨g v,j.isOpenEmbedding.injective (Eq.symm (inj_away (z := j v) hv ?_))⟩
    change (j ≫ blowdown) v = (t ≫ j ≫ blowdown) (g v)
    have hw : j ≫ blowdown = g ≫ U.ι := sq.w.symm
    rw [hw,← Category.assoc,ht,Category.id_comp]
    rfl
  have ht' : Surjective t :=
    ⟨Set.range_eq_univ.mp (t.isClosedEmbedding.isClosed_range.closure_eq.symm.trans hd.closure_eq)⟩
  have := (smooth_glued smoothN_πY).smooth
  have := Smooth.isReduced (j ≫ blowdown ≫ πX)
  have := isIso_of_isClosedImmersion_of_surjective t
  change IsIso g
  rw [IsIso.eq_inv_of_hom_inv_id ht]
  infer_instance

/-- Source-side maximality. No smaller neighbourhood of a point of the
exceptional divisor can map by an open immersion to the quotient. -/
theorem openImmersion_iff (W : Resolved.Opens) :
    IsOpenImmersion (W.ι ≫ blowdown) ↔ W ≤ blowdown ⁻¹ᵁ away := by
  constructor
  · intro ho
    let r := W.ι ≫ blowdown
    have hs : (r.isoOpensRange.inv ≫ W.ι) ≫ blowdown = r.opensRange.ι := by
      rw [Category.assoc]; exact r.isoOpensRange_inv_comp
    have h := (isIso_restrict_iff _).mp (isIso_restrict_of_section _ _ hs)
    intro z hz
    exact h (show blowdown z ∈ r.opensRange from ⟨⟨z,hz⟩,rfl⟩)
  · intro h
    have := isIso_away
    rw [← Resolved.homOfLE_ι h,Category.assoc,← morphismRestrict_ι]
    infer_instance

/-- Equality with the **source** non-isomorphism locus, without taking a
closure or just testing the closed complex points. -/
theorem exceptional_eq_nonIso : ((exc blowdown).support : Set Resolved) =
    {z | ¬ ∃ W : Resolved.Opens, z ∈ W ∧ IsOpenImmersion (W.ι ≫ blowdown)} := by
  ext z
  change z ∈ (exc blowdown).support ↔
    ¬ ∃ W : Resolved.Opens, z ∈ W ∧ IsOpenImmersion (W.ι ≫ blowdown)
  rw [mem_exc_iff]
  constructor
  · rintro hz ⟨W,hW,ho⟩
    exact hz ((openImmersion_iff W).mp ho hW)
  · intro hz h
    exact hz ⟨_,h,(openImmersion_iff (blowdown ⁻¹ᵁ away)).mpr le_rfl⟩

/-- The actual resolution of the complex quotient in §7, with both maximal
isomorphism loci and the scheme-theoretic inverse image of the vertex. -/
theorem cone_proper_resolution :
    SmoothN (blowdown ≫ πX) 3 ∧ IsProper blowdown ∧ Surjective blowdown ∧
    Scheme.BirationalOver blowdown (𝟙 (Sp D)) ∧
    Dense (away : Set (Sp D)) ∧ Dense ((blowdown ⁻¹ᵁ away) : Set Resolved) ∧
    IsIso (blowdown ∣_ away) ∧
    exc blowdown = vertexIdealX.comap blowdown ∧ (exc blowdown).IsCartier ∧
    (vertexIdealX.support : Set (Sp D)) =
      {x | ¬ ∃ U : (Sp D).Opens, x ∈ U ∧ IsIso (blowdown ∣_ U)} ∧
    ((exc blowdown).support : Set Resolved) =
      {z | ¬ ∃ W : Resolved.Opens, z ∈ W ∧ IsOpenImmersion (W.ι ≫ blowdown)} :=
  ⟨smooth_glued smoothN_πY, proper_blowdown, surjective_blowdown, birational_blowdown,
    dense_away, dense_preimage_away, isIso_away, exc_eq_comap, exceptional_cartier,
    vertex_eq_nonIso, exceptional_eq_nonIso⟩

end Q478.Cone.QuotientModel.Resolution.ComplexCharts.Glue
