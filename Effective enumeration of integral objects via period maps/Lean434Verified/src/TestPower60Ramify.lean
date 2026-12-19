import OAI.NumberTheory.Transcendence.Geo.Smooth.A1
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Smooth.Difference
import Mathlib.Basic.Complex.Basic

/-! Taking a root of one SNC equation, including the other labelled divisors.
At the branch divisor the equation itself is a relative coordinate; off it,
the power map has invertible differential. No smoothness of the cover is assumed. -/
noncomputable section
namespace Q478.Power60.Ramify
open AlgebraicGeometry CategoryTheory Limits Scheme AffineSpace Scheme.IdealSheafData
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X Y S : Scheme.{0}} {ι : Type*} {m : ℕ}

/-- The tangent map is diagonal with invertible entries on the torus. -/
lemma coord_pow {f : X ⟶ S} {x : X} {z : ι → X.Os x} (hc : f.Coord x z)
    (hu : ∀ i, IsUnit (z i)) (hm : IsUnit (m : X.Os x)) :
    f.Coord x (fun i ↦ z i ^ m) := by
  refine ⟨hc.fpAt, (RingHom.formalCoord_iff_surjective_evalPi hc.smoothAt.formal
    hc.fpAt.essFiniteType (RingHom.id (X.Os x))).mpr ?_⟩
  intro b
  have hd (i) : IsUnit ((m : X.Os x) * z i ^ (m-1)) := hm.mul ((hu i).pow _)
  choose d hd' using fun i ↦ (hd i).exists_right_inv
  obtain ⟨v,hv⟩ := hc.formal.surjective_evalPi (RingHom.id (X.Os x)) (fun i ↦ d i * b i)
  refine ⟨v, funext fun i ↦ ?_⟩
  have hv' : v (z i) = d i * b i := congrFun hv i
  rw [RingHom.Tangent.evalPi_apply, RingHom.Tangent.apply_pow, RingHom.id_apply,
    hv', ← mul_assoc, hd', one_mul]

abbrev base := Sp ℂ
abbrev line := 𝔸(Unit; base)
abbrev proj : line ⟶ base := line ↘ base

def power (m : ℕ) : line ⟶ line := homOfVector proj (fun i : Unit ↦ coord base i ^ m)

lemma power_smoothAt (hm : 0 < m) (x : line) (hu : IsUnit (raw base () x)) :
    (power m).SmoothAt x := by
  have h : IsUnit (m : line.Os x) := by
    have hn : IsUnit (m : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')
    simpa only [map_natCast] using hn.map (proj.pt (line.ptOs x)).toRingHom
  apply (AffineSpace.coord_iff_homOfVector proj x _).mp
  simp only [map_pow, ← AffineSpace.raw_apply]
  exact coord_pow (AffineSpace.chart x).coord (fun _ ↦ hu) h

/-- Along a labelled component, pass to relative coordinates over its equation. -/
lemma relative_at_branch {a : X ⟶ line} {x : X} {D : ι → X.IdealSheafData}
    (h : (a ≫ proj).SNCAt x (Sum.elim (fun i : Unit ↦ (coordIdeal base i).comap a) D))
    (hx : x ∈ ((coordIdeal base ()).comap a).support) : a.SNCAt x D := by
  have hD : (a ≫ proj).SNCAt x D := h.restrict Sum.inr_injective
  obtain ⟨z, -, ez⟩ := hD.coord
  refine ⟨hD.finite, hD.fgAt, z, ?_, ez⟩
  let e : Unit ⊕ Scheme.Hom.active x D → Unit ⊕ ι :=
    Sum.elim Sum.inl (Sum.inr ∘ Subtype.val)
  have he : Function.Injective e := Sum.elim_injective.mpr
    ⟨Sum.inl_injective, Sum.inr_injective.comp Subtype.val_injective, fun _ _ ↦ by simp⟩
  apply Scheme.Hom.Coord.of_comp (g := proj) _ (AffineSpace.chart (a x))
  apply h.coord_of_span he
  · simp only [support_iSup, TopologicalSpace.Closeds.mem_iInf]
    rintro (j|k)
    · exact hx
    · exact k.property
  · rw [stalk_iSup, Ideal.span_range_eq_iSup]
    apply iSup_congr
    rintro (j|k)
    · exact stalk_comap_coordIdeal base j a x
    · exact ez k

lemma root_eq {a : X ⟶ line} {p : Y ⟶ X} {q : Y ⟶ line}
    (sq : IsPullback p q a (power m)) :
    p.appTop (a.appTop (coord base ())) = q.appTop (coord base ()) ^ m := by
  have e := congrArg (fun b : Y ⟶ line ↦ b.appTop (coord base ())) sq.w
  simpa only [Scheme.Hom.comp_appTop_apply, power, homOfVector_appTop_coord, map_pow] using e

/-- The actual cartesian power square, with arbitrary remaining SNC boundary. -/
theorem snc_one {a : X ⟶ line} {p : Y ⟶ X} {q : Y ⟶ line}
    {D : ι → X.IdealSheafData} (hm : 0 < m) (sq : IsPullback p q a (power m))
    (h : (a ≫ proj).SNC (Sum.elim (fun i : Unit ↦ (coordIdeal base i).comap a) D)) :
    (p ≫ a ≫ proj).SNC (Sum.elim (fun i : Unit ↦ (coordIdeal base i).comap q)
      (fun k ↦ (D k).comap p)) := by
  have := h.finite
  apply Scheme.Hom.snc_iff.mpr
  intro y
  by_cases hx : p y ∈ ((coordIdeal base ()).comap a).support
  · have hq := Scheme.Hom.SNCAt.baseChange sq (relative_at_branch (h.sncAt (p y)) hx)
    have eq : p ≫ a ≫ proj = q ≫ proj := by
      rw [← Category.assoc, sq.w, Category.assoc, power, homOfVector_over]
    rw [eq]
    exact hq.comp ((AffineSpace.snc_coordIdeal Unit base).sncAt (q y))
  · have hu : IsUnit (raw base () (q y)) := by
      have hn : y ∉ (((coordIdeal base ()).comap a).comap p).support := by
        rw [support_comap]; exact hx
      rw [mem_support_iff_stalk_ne_top, not_ne_iff,
        ((hasGenerator_coordIdeal base ()).comap a |>.comap p) y,
        Ideal.span_singleton_eq_top, root_eq sq, map_pow] at hn
      have hy : IsUnit (q.mapOs y (raw base () (q y))) := by
        rw [← Scheme.Hom.rawMap_apply, AffineSpace.rawMap_apply]
        exact (isUnit_pow_iff hm.ne').mp hn
      exact isUnit_of_map_unit (q.mapOs y) _ hy
    have hp : p.SmoothAt y := Scheme.Hom.SmoothAt.baseChange sq.flip (power_smoothAt hm _ hu)
    apply ((h.sncAt (p y)).precomp hp).of_eventually_eq (e := Subtype.val) Subtype.val_injective
    rintro ⟨j|k, hj⟩
    · change y ∈ ((coordIdeal base j).comap q).support at hj
      rw [support_comap] at hj
      change q y ∈ (coordIdeal base j).support at hj
      rw [mem_support_iff_stalk_ne_top, stalk_coordIdeal, Ne, Ideal.span_singleton_eq_top] at hj
      exact (hj hu).elim
    · exact Filter.Eventually.of_forall fun _ ↦ rfl

/-- An equation determines its ideal without a choice of presentation. -/
lemma ideal_of_section {α : Type} (f : X ⟶ base) (t : α → Γ(X, ⊤))
    (i : α) {I : X.IdealSheafData} (ht : I.HasGenerator (t i)) :
    (coordIdeal base i).comap (homOfVector f t) = I := by
  have h := (hasGenerator_coordIdeal base i).comap (homOfVector f t)
  rw [homOfVector_appTop_coord] at h
  exact ext_stalk fun x ↦ (h x).trans (ht x).symm

/-- A single global equation. The new generator is the coordinate itself, not its power. -/
theorem single {f : X ⟶ base} {t : Γ(X, ⊤)} {I : X.IdealSheafData}
    {D : ι → X.IdealSheafData} {p : Y ⟶ X} {q : Y ⟶ line}
    (hm : 0 < m) (ht : I.HasGenerator t)
    (h : f.SNC (Sum.elim (fun _ : Unit ↦ I) D))
    (sq : IsPullback p q (homOfVector f (fun _ : Unit ↦ t)) (power m)) :
    p.appTop t = q.appTop (coord base ()) ^ m ∧
    ((coordIdeal base ()).comap q).HasGenerator (q.appTop (coord base ())) ∧
    Smooth (p ≫ f) ∧ (p ≫ f).SNC (Sum.elim (fun j : Unit ↦ (coordIdeal base j).comap q)
      (fun k ↦ (D k).comap p)) := by
  have e := root_eq sq
  rw [homOfVector_appTop_coord] at e
  have hs := snc_one (D := D) hm sq (by
    simp only [proj, homOfVector_over, ideal_of_section f (fun _ : Unit ↦ t) _ ht]
    exact h)
  rw [proj, homOfVector_over] at hs
  exact ⟨e, (hasGenerator_coordIdeal base ()).comap q, hs.smooth, hs⟩

/-- Canonical pullback, not just an existential local model. -/
theorem single_pullback {f : X ⟶ base} {t : Γ(X, ⊤)} {I : X.IdealSheafData}
    {D : ι → X.IdealSheafData} (hm : 0 < m) (ht : I.HasGenerator t)
    (h : f.SNC (Sum.elim (fun _ : Unit ↦ I) D)) :
    let a := homOfVector f (fun _ : Unit ↦ t)
    let p := pullback.fst a (power m)
    let q := pullback.snd a (power m)
    p.appTop t = q.appTop (coord base ()) ^ m ∧
    ((coordIdeal base ()).comap q).HasGenerator (q.appTop (coord base ())) ∧
    Smooth (p ≫ f) ∧ (p ≫ f).SNC (Sum.elim (fun j : Unit ↦ (coordIdeal base j).comap q)
      (fun k ↦ (D k).comap p)) :=
  single hm ht h (IsPullback.of_hasPullback _ _)

#print axioms coord_pow
#print axioms power_smoothAt
#print axioms relative_at_branch
#print axioms root_eq
#print axioms snc_one
#print axioms single
#print axioms single_pullback
end Q478.Power60.Ramify
