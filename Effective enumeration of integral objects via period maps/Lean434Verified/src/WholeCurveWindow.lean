import WholeMinimalWindow
import DengCurvePeriod
import CurveModification
import HiggsPluckerFrame
import HiggsGrowth
import ArcSheetTest
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
import OAI.NumberTheory.Transcendence.Geo.Ideal.AffineSpace

/-! # §4.3: punctures of the actual RET curve

On a rational compactification we count points where the *period* does not
admit a horizontal representative even locally across the puncture. We impose
no discreteness at a filled puncture. Independently, by continuing marked
filtrations on the complement of the actual monodromy divisor we prove a
three-point bound for this divisor itself. No equality between these two
supports, or with the full boundary of the affine window, is assumed.

On the same curve, counting stalk lengths in the pulled-back boundary and
using logarithmic discrepancy gives a lower bound for the ordinary canonical
degree. On a rational model we compute the canonical degree using the
coordinate Wronskian and the stalk at the origin. This proves log general
type both for the active divisor on a rational RET component and for the
nonextension locus on a rational base, without identifying these divisors.
In nonnegative base canonical degree a single infinite meridian at
positive depth suffices for RET and the full equivariant window. In degree
at least -2 on the base we give a three-fibre test, allowing arbitrary
other punctures. In particular on a rational base failure of the window
then forces a finite-monodromy arc over a nonextendible base puncture.
-/
noncomputable section
open Filter Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.Active Positive.PathGeneration Positive.TheoremSix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe i

namespace Positive.Active.CurvePeriod

/-! The punctures are not required to be the coordinate points. -/
private abbrev s₀ := Sp.pt (.id ℂ)
private def coord (i : Fin 2) (z : ℂ) : projectiveLine.ratPt :=
  ⟨ProjectiveLine.mkPt i s₀ z, ProjectiveLine.π_pt_mkPt ..⟩

private theorem coord_hol (i : Fin 2) (z : ℂ) : HolAt (coord i) z := by
  let p (w : ℂ) := Sp.pt (Polynomial.eval₂RingHom (algebraMap ℂ ℂ) w)
  have hp : HolAt p z := Sp.regAt_pt_iff.mpr (regAt_pi'.mpr <| Eventually.of_forall
    fun _ f ↦ holAt_of_analyticAt (analyticAt_id.aeval_polynomial f))
  apply regAt_subtype.mpr
  refine ((ProjectiveLine.ofPoly ℂ i).regAt_pt _ |>.comp hp).congr ?_
  exact Eventually.of_forall fun w ↦ by
    change (ProjectiveLine.ofPoly ℂ i).pt (p w) = ProjectiveLine.mkPt i s₀ w
    rw [ProjectiveLine.ofPoly_pt]
    have hs : (Sp.map Polynomial.C).pt (p w) = s₀ := by
      unfold p s₀
      rw [Sp.map_pt, Sp.toRingHom_pt]
      ext
      simp
    rw [hs]; simp [p]

private theorem coord_inj (i) : Function.Injective (coord i) := fun _ _ h ↦
  ((ProjectiveLine.mkPt_inj i s₀ s₀ _ _).mp (congrArg Subtype.val h)).2

private theorem coord_cross (x y : ℂ) : coord 0 x = coord 1 y ↔ x * y = 1 := by
  rw [Subtype.ext_iff]
  exact (ProjectiveLine.mkPt_eq_iff (show (0 : Fin 2) ≠ 1 by decide) s₀ s₀ x y).trans
    (and_iff_right rfl)

private theorem coord_cases (x : projectiveLine.ratPt) :
    (∃ z, x = coord 0 z) ∨ x = coord 1 0 := by
  obtain ⟨i,s,z,h⟩ := ProjectiveLine.exists_mkPt x.val
  have hs : s = s₀ := by
    have e : (ProjectiveLine.π (Sp ℂ)).pt x.val = s₀ := x.property
    rwa [h,ProjectiveLine.π_pt_mkPt] at e
  subst s
  have he : x = coord i z := Subtype.ext h
  fin_cases i
  · exact Or.inl ⟨z,he⟩
  · by_cases hz : z = 0
    · exact Or.inr (hz ▸ he)
    exact Or.inl ⟨z⁻¹,he.trans ((coord_cross _ _).mpr (inv_mul_cancel₀ hz)).symm⟩

private def ratio (u v : ℂ) : projectiveLine.ratPt :=
  if v = 0 then coord 1 0 else coord 0 (u / v)

private theorem ratio_hol {u v : ℂ → ℂ} {z : ℂ}
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z) (hn : v z = 0 → u z ≠ 0) :
    HolAt (fun w ↦ ratio (u w) (v w)) z := by
  by_cases h : v z = 0
  · refine ((coord_hol 1 _).comp (holAt_of_analyticAt (hv.div hu (hn h)))).congr ?_
    filter_upwards [hu.continuousAt.eventually_ne (hn h)] with w hw
    change coord 1 (v w / u w) = ratio _ _
    unfold ratio
    split_ifs with he
    · rw [he,zero_div]
    · exact ((coord_cross _ _).mpr (by field_simp)).symm
  · refine ((coord_hol 0 _).comp (holAt_of_analyticAt (hu.div hv h))).congr ?_
    filter_upwards [hv.continuousAt.eventually_ne h] with w hw
    exact (ite_eq_right hw).symm

private def avoids (a b : projectiveLine.ratPt) : Prop :=
  ∃ p : ℂ → projectiveLine.ratPt, (∀ z, HolAt p z) ∧ (∀ z, p z ≠ a ∧ p z ≠ b) ∧
    p 0 ≠ p (Complex.log (-1)) ∧
    (a ≠ b → ∀ x, x ≠ a → x ≠ b → x ∈ range p)

private theorem avoids_infty (a : ℂ) : avoids (coord 0 a) (coord 1 0) := by
  refine ⟨fun z ↦ coord 0 (a + Complex.exp z),fun _ ↦
    (coord_hol _ _).comp (holAt_of_analyticAt (analyticAt_const.add analyticAt_cexp)),?_,?_,?_⟩
  · intro z
    simp only [ne_eq,(coord_inj 0).eq_iff,coord_cross,mul_zero,zero_ne_one,not_false_eq_true,
      and_true,add_eq_left,Complex.exp_ne_zero]
  · intro h
    have he := add_left_cancel (coord_inj 0 h)
    rw [Complex.exp_zero,Complex.exp_log (by norm_num)] at he
    norm_num at he
  · intro _ x hx hx'
    obtain ⟨c,rfl⟩ := (coord_cases x).resolve_right hx'
    have hn : c - a ≠ 0 := sub_ne_zero.mpr fun e ↦ hx (e ▸ rfl)
    exact ⟨Complex.log (c - a),congrArg (coord 0) (by rw [Complex.exp_log hn]; ring)⟩

private theorem avoids_finite (a b : ℂ) : avoids (coord 0 a) (coord 0 b) := by
  by_cases h : a = b
  · subst b
    obtain ⟨p,hp,ho,hn,_⟩ := avoids_infty a
    exact ⟨p,hp,fun z ↦ ⟨(ho z).1,(ho z).1⟩,hn,fun h ↦ (h rfl).elim⟩
  let u (z : ℂ) := a + b * Complex.exp z
  let v (z : ℂ) := 1 + Complex.exp z
  have hn (z) (hz : v z = 0) : u z ≠ 0 := by
    have he : Complex.exp z = -1 := by unfold v at hz; linear_combination hz
    simpa [u,he,sub_eq_add_neg] using sub_ne_zero.mpr h
  refine ⟨fun z ↦ ratio (u z) (v z),fun z ↦ ratio_hol
    (analyticAt_const.add (analyticAt_const.mul analyticAt_cexp))
    (analyticAt_const.add analyticAt_cexp) (hn z),?_,?_,?_⟩
  · intro z
    simp only [ratio]
    split_ifs with hv
    · exact ⟨fun e ↦ by simpa using (coord_cross _ _).mp e.symm,
        fun e ↦ by simpa using (coord_cross _ _).mp e.symm⟩
    · refine ⟨fun e ↦ h ?_,fun e ↦ h ?_⟩
      · have eq := (div_eq_iff hv).mp (coord_inj 0 e)
        apply mul_right_cancel₀ (Complex.exp_ne_zero z)
        unfold u v at eq
        linear_combination -eq
      · have eq := (div_eq_iff hv).mp (coord_inj 0 e)
        unfold u v at eq
        linear_combination eq
  · have he : v (Complex.log (-1)) = 0 := by simp [v,Complex.exp_log]
    have h0 : v 0 ≠ 0 := by norm_num [v]
    simp only [ratio,ite_eq_left he,ite_eq_right h0,ne_eq,coord_cross,mul_zero,zero_ne_one,not_false_eq_true]

  · intro _ x hx ha
    rcases coord_cases x with ⟨c,rfl⟩ | rfl
    · have hca : c ≠ a := fun e ↦ hx (congrArg _ e)
      have hcb : c ≠ b := fun e ↦ ha (congrArg _ e)
      let t := (a - c) / (c - b)
      have ht : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr hca.symm) (sub_ne_zero.mpr hcb)
      have ht' : t * (c - b) = a - c := div_mul_cancel₀ _ (sub_ne_zero.mpr hcb)
      have hv : v (Complex.log t) ≠ 0 := by
        unfold v; rw [Complex.exp_log ht]
        intro e; apply h; linear_combination ht' * (-1) + (c - b) * e
      refine ⟨Complex.log t,?_⟩
      simp only [ratio,ite_eq_right hv]
      apply congrArg (coord 0)
      apply (div_eq_iff hv).mpr
      unfold u v; rw [Complex.exp_log ht]; linear_combination -ht'
    · exact ⟨Complex.log (-1), by simp [ratio,v,Complex.exp_log]⟩

private theorem pair (a b : projectiveLine.ratPt) : avoids a b := by
  rcases coord_cases a with ⟨a,rfl⟩ | rfl <;> rcases coord_cases b with ⟨b,rfl⟩ | rfl
  · exact avoids_finite a b
  · exact avoids_infty a
  · obtain ⟨p,hp,ho,hn,hr⟩ := avoids_infty b
    exact ⟨p,hp,fun z ↦ (ho z).symm,hn,fun ne x hu hv ↦ hr ne.symm x hv hu⟩
  · obtain ⟨p,hp,ho,hn,_⟩ := avoids_infty 0
    exact ⟨p,hp,fun z ↦ ⟨(ho z).2,(ho z).2⟩,hn,fun h ↦ (h rfl).elim⟩

/-- An entire curve omitting two arbitrary points, including the case when
both lie in the first affine chart. The expression at a pole is holomorphic
by the second polynomial chart. -/
theorem entire_avoiding_two (a b : projectiveLine.ratPt) :
    ∃ p : ℂ → projectiveLine.ratPt, (∀ z, HolAt p z) ∧ (∀ z, p z ≠ a ∧ p z ≠ b) ∧
      p 0 ≠ p (Complex.log (-1)) := by
  obtain ⟨p,hp,ho,hn,_⟩ := pair a b
  exact ⟨p,hp,ho,hn⟩

/-- For a finite scheme-theoretic support, it suffices to obstruct entire
curves through *one* specified point of its complement. Use parametrizations
surjective onto the twice punctured line to retain that point. -/
theorem pointed_three {Y : SchFT ℂ} (D : Set Y.X) (fin : D.Finite) (x : Y.ratPt)
    (hx : x.val.support ∉ D)
    (rigid : ∀ p : ℂ → Y.ratPt, (∀ z, HolAt p z) → x ∈ range p →
      (∀ z, (p z).val.support ∉ D) → ∀ i j, p i = p j)
    (e : Y ≅ projectiveLine) : 2 < D.ncard := by
  let k := e.hom.pt x
  let f (a : projectiveLine.ratPt) := (e.inv.pt a).val.support
  have inv (a : projectiveLine.ratPt) : e.hom.pt (e.inv.pt a) = a := by
    rw [← SFT.pt_comp,e.inv_hom_id,SFT.pt_id]
  have ix : e.inv.pt k = x := by unfold k; rw [← SFT.pt_comp,e.hom_inv_id,SFT.pt_id]
  have inj : Function.Injective f := fun a b he ↦ (inv a).symm.trans
    ((congrArg e.hom.pt (Y.support_injective he)).trans (inv b))
  have away (a : projectiveLine.ratPt) (ha : f a ∈ D) : k ≠ a := by
    rintro rfl
    unfold f at ha
    exact hx (ix ▸ ha)
  have find (a b : projectiveLine.ratPt) (ne : a ≠ b) (ha : k ≠ a) (hb : k ≠ b) :
      ∃ c, f c ∈ D ∧ c ≠ a ∧ c ≠ b := by
    obtain ⟨p,hp,ho,hn,hr⟩ := pair a b
    obtain ⟨s,hs⟩ := hr ne k ha hb
    have hit : ∃ z, f (p z) ∈ D := by
      by_contra! off
      have he := rigid (e.inv.pt ∘ p) (fun z ↦ (e.inv.regAt_pt _).comp (hp z))
        ⟨s,(congrArg e.inv.pt hs).trans ix⟩ off 0 (Complex.log (-1))
      exact hn ((inv _).symm.trans ((congrArg e.hom.pt he).trans (inv _)))
    obtain ⟨z,hz⟩ := hit
    exact ⟨p z,hz,ho z⟩
  have fresh (a b : projectiveLine.ratPt) : ∃ c, c ≠ a ∧ c ≠ b := by
    let : Infinite projectiveLine.ratPt := Infinite.of_injective _ (coord_inj 0)
    simpa only [mem_insert_iff,mem_singleton_iff,not_or] using
      (((finite_singleton b).insert a).exists_notMem)
  obtain ⟨u,hu,-⟩ := fresh k k
  obtain ⟨v,hv,hvu⟩ := fresh k u
  obtain ⟨a,ha,-⟩ := find u v hvu.symm hu.symm hv.symm
  obtain ⟨t,ht,hta⟩ := fresh k a
  obtain ⟨b,hb,hba,-⟩ := find a t hta.symm (away a ha) ht.symm
  obtain ⟨c,hc,hca,hcb⟩ := find a b hba.symm (away a ha) (away b hb)
  exact (two_lt_ncard_iff fin).mpr ⟨f a,f b,f c,ha,hb,hc,
    inj.ne hba.symm,inj.ne hca.symm,inj.ne hcb.symm⟩

end Positive.Active.CurvePeriod

namespace Positive.Active.CurvePeriod
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {G : Type} [Group G] [Countable G] [MulAction G (Flag M)]
  {C Y : SchFT ℂ} (w : C ⟶ Y) (φ : C.ratPt → Quotient (MulAction.orbitRel G (Flag M)))

/-- Agreement is required only on the actual open sheet. There is no choice
of marking at a point of the boundary. -/
def Represents (U : Set Y.ratPt) (q : Y.ratPt → Flag M) : Prop :=
  IsOpen U ∧ HolOn q U ∧ ChartHorizontal U q ∧
    ∀ x : C.ratPt, w.pt x ∈ U → Quotient.mk _ (q (w.pt x)) = φ x

/-- The punctures at which there is no single-valued horizontal extension
on a whole neighbourhood. In particular no maximal-extension axiom is used. -/
def obstructions : Set Y.ratPt :=
  {y | y ∉ range w.pt ∧ ¬ ∃ U q, y ∈ U ∧ Represents w φ U q}

private theorem finite_punctures (h : (range w.hom)ᶜ.Finite) :
    (range (w.pt : C.ratPt → Y.ratPt))ᶜ.Finite := by
  refine (h.preimage Y.support_injective.injOn).subset fun y hy ↦ ?_
  exact fun he ↦ hy ((w.ratPt_mem_range y).mpr he)

/-- Pull back the local extensions to the parameter space. Different choices
of extensions need not agree a priori at a missing point. Delete the other
punctures from each chart and use the *same* representative whenever the
centre repeats. A single interior fibre suffices for the clopen argument. -/
private theorem filled_eq (hm : Prescribed.Translates G M) (fin : (range w.hom)ᶜ.Finite)
    (inside : ∀ x : C.ratPt, ∃ U q, w.pt x ∈ U ∧ Represents w φ U q ∧
      ∀ᶠ y in 𝓝 (w.pt x), q y = q (w.pt x) → y = w.pt x)
    (p : Cn 1 → Y.ratPt) (hp : ∀ z, HolAt p z)
    (avoid : ∀ z, p z ∉ obstructions w φ) (x y : Cn 1) : p x = p y := by
  classical
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun z ↦ (hp z).continuousAt
  have hf := finite_punctures w fin
  have loc (a : range p) : ∃ U q, a.val ∈ U ∧ Represents w φ U q ∧
      (a.val ∈ range w.pt → ∀ᶠ b in 𝓝 a.val, q b = q a.val → b = a.val) := by
    by_cases ha : a.val ∈ range w.pt
    · obtain ⟨t,ht⟩ := ha
      rw [← ht]
      obtain ⟨U,q,hu,hr,he⟩ := inside t
      exact ⟨U,q,hu,hr,fun _ ↦ he⟩
    · have hn : a.val ∉ obstructions w φ := by obtain ⟨i,hi⟩ := a.property; rw [← hi]; exact avoid i
      obtain ⟨U,q,hu,hr⟩ := not_not.mp fun h ↦ hn ⟨ha,h⟩
      exact ⟨U,q,hu,hr,fun h ↦ (ha h).elim⟩
  choose U q hu rep iso using loc
  let a (i) : range p := ⟨p i,mem_range_self i⟩
  obtain ⟨k,hk⟩ : ∃ k, p k ∈ range w.pt ∨ ∀ t, p t ∉ range w.pt := by
    by_cases h : ∃ t, p t ∈ range w.pt
    · obtain ⟨t,ht⟩ := h
      exact ⟨t,Or.inl ht⟩
    · exact ⟨0,Or.inr (not_exists.mp h)⟩
  let E : Set Y.ratPt := insert (p k) (range w.pt)ᶜ
  have finE := hf.insert (p k)
  let W (i) := p ⁻¹' (U (a i) \ (E \ {p i}))
  have ho (i) : IsOpen (W i) := ((rep (a i)).1.sdiff (finE.sdiff.isClosed)).preimage cp
  have hi (i) : i ∈ W i := ⟨hu (a i), fun h ↦ h.2 rfl⟩
  have centre {i z} (h : z ∈ W i) (hz : p z ∈ E) : p z = p i :=
    Classical.byContradiction fun hn ↦ h.2 ⟨hz,hn⟩
  let B (i) := q (a i) ∘ p
  have hor (i z) (hz : z ∈ W i) : HAt (B i) z := by
    obtain ⟨op,hol,hh,-⟩ := rep (a i)
    have h : ChartHorizontal (W i) (B i) := ChartHorizontal.comp hh op hol (p := p)
      (D := W i) (fun z _ ↦ hp z) (fun _ h ↦ h.1)
    exact h (RegChart.refl .hol (Cn 1)) z (mem_univ _) hz
  obtain ⟨F,hF,he⟩ := continue_entire hm W B ho hi hor (by
    intro i j z hzi hzj
    by_cases hz : p z ∈ range w.pt
    · obtain ⟨t,ht⟩ := hz
      have eq (k) (hk : z ∈ W k) : Quotient.mk (MulAction.orbitRel G (Flag M)) (B k z) = φ t := by
        change Quotient.mk _ (q (a k) (p z)) = _
        rw [← ht]
        exact (rep (a k)).2.2.2 t (ht.symm ▸ hk.1)
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
        (Quotient.exact ((eq i hzi).trans (eq j hzj).symm)))
      exact ⟨g,hg.symm⟩
    · have h : p z ∈ E := Or.inr hz
      have e : a i = a j := Subtype.ext ((centre hzi h).symm.trans (centre hzj h))
      exact ⟨1,by simp only [B,e,one_smul]⟩)
  have oc : IsOpen (p ⁻¹' {p k}) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change p z = p k at hz
    obtain ⟨i,g,hzi,eg⟩ := he z
    have e := centre hzi (by rw [hz]; exact mem_insert _ _)
    by_cases hz' : p z ∈ range w.pt
    · have ih := iso (a i) (by change p i ∈ range w.pt; rwa [← e])
      have eh : ∀ᶠ b in 𝓝 (p z), q (a i) b = q (a i) (p z) → b = p z := by rw [e]; exact ih
      filter_upwards [eg,cp.continuousAt.eventually eh] with w ew hw
      exact (hw (smul_left_cancel g (ew.symm.trans
        ((horizontal_entire_eq hF w z).trans eg.self_of_nhds)))).trans hz
    · have miss := hk.resolve_left (by rwa [hz] at hz')
      filter_upwards [(ho i).mem_nhds hzi] with t ht
      exact (centre ht (Or.inr (miss t))).trans (e.symm.trans hz)
  have c : IsClopen (p ⁻¹' {p k}) := ⟨isClosed_singleton.preimage cp,oc⟩
  have heq (z) : p z = p k := by
    change z ∈ p ⁻¹' {p k}
    rw [c.eq_univ ⟨k,rfl⟩]; trivial
  exact (heq x).trans (heq y).symm

/-- In any cofinite open with isolated period fibres, a nonconstant entire
curve on the completion must meet a nonextendible puncture. -/
theorem entire_hits (hm : Prescribed.Translates G M) (fin : (range w.hom)ᶜ.Finite)
    (inside : ∀ x : C.ratPt, ∃ U q, w.pt x ∈ U ∧ Represents w φ U q ∧
      ∀ᶠ y in 𝓝 (w.pt x), q y = q (w.pt x) → y = w.pt x)
    (p : ℂ → Y.ratPt) (hp : ∀ z, HolAt p z) {x y : ℂ} (ne : p x ≠ p y) :
    ∃ z, p z ∈ obstructions w φ := by
  by_contra! hn
  exact ne (filled_eq w φ hm fin inside (fun z : Cn 1 ↦ p (z 0))
    (fun z ↦ (hp _).comp (regAt_apply 0)) (fun z ↦ hn (z 0)) (fun _ ↦ x) (fun _ ↦ y))

/-- These are scheme points, not flags, charts or meridian indices. -/
def badSupport : Set Y.X := (fun y : Y.ratPt ↦ y.val.support) '' obstructions w φ

omit [Countable G] in
theorem badSupport_subset : badSupport w φ ⊆ (range w.hom)ᶜ := by
  rintro _ ⟨y,hy,rfl⟩ he
  exact hy.1 ((w.ratPt_mem_range y).mpr he)

theorem rational_three (hm : Prescribed.Translates G M) (fin : (range w.hom)ᶜ.Finite)
    (inside : ∀ x : C.ratPt, ∃ U q, w.pt x ∈ U ∧ Represents w φ U q ∧
      ∀ᶠ y in 𝓝 (w.pt x), q y = q (w.pt x) → y = w.pt x)
    (e : Y ≅ projectiveLine) : 2 < (badSupport w φ).ncard := by
  have inv (t : projectiveLine.ratPt) : e.hom.pt (e.inv.pt t) = t := by
    rw [← SFT.pt_comp,e.inv_hom_id,SFT.pt_id]
  have find (a b : Y.ratPt) : ∃ c ∈ obstructions w φ, c ≠ a ∧ c ≠ b := by
    obtain ⟨p,hp,ho,hne⟩ := entire_avoiding_two (e.hom.pt a) (e.hom.pt b)
    obtain ⟨z,hz⟩ := entire_hits w φ hm fin inside (e.inv.pt ∘ p)
      (fun z ↦ (e.inv.regAt_pt _).comp (hp z))
      (x := 0) (y := Complex.log (-1)) (by
        intro h
        exact hne ((inv _).symm.trans ((congrArg e.hom.pt h).trans (inv _))))
    exact ⟨_,hz,fun h ↦ (ho z).1 ((inv _).symm.trans (congrArg e.hom.pt h)),
      fun h ↦ (ho z).2 ((inv _).symm.trans (congrArg e.hom.pt h))⟩
  let t := e.inv.pt (coord 0 0)
  obtain ⟨a,ha,-⟩ := find t t
  obtain ⟨b,hb,hba,-⟩ := find a a
  obtain ⟨c,hc,hca,hcb⟩ := find a b
  rw [badSupport,ncard_image_of_injective _ Y.support_injective]
  exact (two_lt_ncard_iff ((finite_punctures w fin).subset (fun _ h ↦ h.1))).mpr
    ⟨a,b,c,ha,hb,hc,hba.symm,hca.symm,hcb.symm⟩

end Positive.Active.CurvePeriod

namespace Positive.Active
open CurvePeriod
attribute [local instance] FinitePatch.ne FinitePatch.onto FinitePatch.et FinitePatch.fin
  FinitePatch.irr FinitePatch.sm FinitePatch.inc WindowCompletion.inc WindowCompletion.sm
  WindowCompletion.integral WindowCompletion.proj

/-- The coarse quotient has the dimension of any one irreducible chart
component. The whole chart need not be irreducible. -/
theorem FinitePatch.curve_of_chart {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R}
    (P : FinitePatch J) (h : topologicalKrullDim P.T.X ≤ 1) :
    topologicalKrullDim P.O.X = 1 := by
  have := Smooth.isReduced P.O.π
  have := isIntegral_of_irreducibleSpace_of_isReduced P.O.X
  obtain ⟨C,v,hir,hi,-,-,he,-⟩ := SheetModel.component (π := P.g) (Classical.ofNonempty : P.T.X)
  refine le_antisymm ?_ ((WithBot.one_le_iff_pos _).mpr P.pos)
  rw [← Resolved.etale_dim (v ≫ P.g)]
  exact v.hom.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans h

private theorem finite_curve_boundary {C Y : SchFT ℂ} (w : C ⟶ Y)
    [IsOpenImmersion w.hom] (hd : DenseRange w.hom) (h : topologicalKrullDim Y.X = 1) :
    (range w.hom)ᶜ.Finite := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  exact Modification.finite_complement h.le w.hom.isOpenEmbedding.isOpen_range hd

namespace SelectedFrame
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  (F : SelectedFrame G H L f P)

/-- Transport the actual quotient representatives to a neighbourhood in
any compactified étale sheet. The local inverse at the given point and
isolation of the original flag fibre give isolation on the model itself. -/
theorem curve_interior {C Y : SchFT ℂ} (ρ : C ⟶ P.O) [Etale ρ.hom]
    (w : C ⟶ Y) [IsOpenImmersion w.hom] (x : C.ratPt) :
    ∃ U q, w.pt x ∈ U ∧ Represents w (F.period ∘ ρ.pt) U q ∧
      ∀ᶠ y in 𝓝 (w.pt x), q y = q (w.pt x) → y = w.pt x := by
  let K : P.Shrink := ⟨P,𝟙 _,𝟙 _,denseRange_id,denseRange_id,
    IsPullback.id_horiz P.g.hom,(Category.id_comp _).symm⟩
  obtain ⟨v,hv⟩ := K.patch.g.ac_surjective (ρ.pt x)
  obtain ⟨D,hs,-⟩ := F.sheet_through K v
  have hx : ρ.pt x ∈ D.c.target := by rw [← hv,← D.etale]; exact D.c.map_source hs
  let : Nonempty C.ratPt := ⟨x⟩
  let u : Y.ratPt → C.ratPt := Function.invFun w.pt
  have hw := w.isOpenEmbedding_pt (Sp.pt (.id ℂ))
  have hu : Function.LeftInverse u w.pt := Function.leftInverse_invFun hw.injective
  let t : Y.ratPt → P.O.ratPt := ρ.pt ∘ u
  have et (z : C.ratPt) : t (w.pt z) = ρ.pt z := congrArg ρ.pt (hu z)
  have ht (z : C.ratPt) : HolIsoAt t (w.pt z) := by
    apply HolIsoAt.comp _ ((w.holIsoAt_pt z).symm (r := u) (Eventually.of_forall hu))
    exact ρ.holIsoAt_pt _
  let U := w.pt '' ((ρ.pt : C.ratPt → P.O.ratPt) ⁻¹' D.c.target)
  have op : IsOpen U := hw.isOpenMap _ (D.c.open_target.preimage (ρ.continuous_pt _))
  have mt : MapsTo t U D.c.target := by rintro _ ⟨z,hz,rfl⟩; rwa [et]
  have ht' : HolOn t U := by rintro _ ⟨z,_,rfl⟩; exact (ht z).holAt
  have hol : HolOn D.period D.c.target := fun _ h ↦ D.hol h
  refine ⟨U,D.period ∘ t,⟨x,hx,rfl⟩,⟨op,fun _ h ↦ (D.hol (mt h)).comp (ht' h),
    ChartHorizontal.comp D.horizontal D.c.open_target hol ht' mt,?_⟩,?_⟩
  · intro z hz
    have h := D.lift (mt hz)
    rw [et] at h
    change Quotient.mk _ (D.period (t (w.pt z))) = F.period (ρ.pt z)
    rw [et]; exact h
  · obtain ⟨A,ha,inj⟩ := (ht x).holImmersionAt.injOn
    have hd := isolated_of_discrete_lift D.c.open_target D.period_discrete (mt ⟨x,hx,rfl⟩)
    filter_upwards [ha,(ht x).holAt.continuousAt.eventually hd] with y hy he
    exact fun h ↦ inj hy (mem_of_mem_nhds ha) (he h)

namespace SectionModel
variable {F} {l : ℕ} (X : F.SectionModel l)

/-- The finite quotient, its component and its resolution are exactly those
of the section test. The full boundary is finite in dimension one. -/
theorem curve_geometry (h : topologicalKrullDim P.O.X = 1) :
    topologicalKrullDim X.T.B.Z.X = 1 ∧ (range X.T.B.w.hom)ᶜ.Finite := by
  have := Smooth.isReduced P.O.π
  have := isIntegral_of_irreducibleSpace_of_isReduced P.O.X
  have := X.T.B.et
  have := X.T.B.irr
  have := X.T.B.inc
  have := X.T.B.smooth
  have := X.T.B.integral
  have dim := (Resolved.etale_dim X.T.B.w).symm.trans
    ((Resolved.etale_dim (X.T.B.v ≫ X.T.π)).trans h)
  exact ⟨dim,finite_curve_boundary X.T.B.w X.T.B.dense dim⟩

/-- Non-removable punctures of the period on this precise compactification. -/
def periodBoundary : Set X.T.B.Z.X :=
  badSupport X.T.B.w (F.period ∘ (X.T.B.v ≫ X.T.π).pt)

theorem periodBoundary_subset : X.periodBoundary ⊆ (range X.T.B.w.hom)ᶜ :=
  badSupport_subset _ _

theorem rational_periodBoundary (hm : Prescribed.Translates G M)
    (h : topologicalKrullDim P.O.X = 1) (e : X.T.B.Z ≅ projectiveLine) :
    2 < X.periodBoundary.ncard := by
  have := X.T.B.et
  have := X.T.B.inc
  exact rational_three _ _ hm (X.curve_geometry h).2
    (F.curve_interior (X.T.B.v ≫ X.T.π) X.T.B.w) e

theorem rational_boundary (hm : Prescribed.Translates G M)
    (h : topologicalKrullDim P.O.X = 1) (e : X.T.B.Z ≅ projectiveLine) :
    2 < (range X.T.B.w.hom)ᶜ.ncard :=
  (X.rational_periodBoundary hm h e).trans_le
    (ncard_le_ncard X.periodBoundary_subset (X.curve_geometry h).2)

/-- The period already on the base of the chosen quotient has the same
three-point obstruction. No assertion of rationality is made on either side. -/
theorem base_curve (hm : Prescribed.Translates G M) (h : topologicalKrullDim P.O.X = 1) :
    topologicalKrullDim X.W.T.X = 1 ∧ (range X.W.j.hom)ᶜ.Finite ∧
      ∀ _ : X.W.T ≅ projectiveLine, 2 < (badSupport X.W.j F.period).ncard := by
  have d := (Resolved.etale_dim X.W.j).symm.trans h
  have fin := finite_curve_boundary X.W.j X.W.dense d
  refine ⟨d,fin,rational_three _ _ hm fin ?_⟩
  have hi : Etale (𝟙 P.O : P.O ⟶ P.O).hom := by change Etale (𝟙 P.O.X); infer_instance
  have he : F.period ∘ (𝟙 P.O : P.O ⟶ P.O).pt = F.period := by
    funext x; rw [Function.comp_apply,SFT.pt_id]
  simpa only [he] using F.curve_interior (𝟙 P.O) X.W.j

end SectionModel
end SelectedFrame
end Positive.Active

open Positive.TransportAdapter Q478.Hodge Q478.Twelve.PeriodFrames
open Positive.Active.CurvePeriod

namespace Positive.Active.CurvePeriod
open Q478.Res.LiftGerm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Model E}

/-- Unlike the original period orbits, effective flags use *all* actual
markings with fixed polarization. No transitive group action on choices of
markings is required. Every initial germ continues, hence is constant. -/
theorem branch_constant (W : Cn 1 → Set (Cn 1)) (A : Cn 1 → Set (Cn 1 → Flag N))
    (ho : ∀ i, IsOpen (W i)) (hi : ∀ i, i ∈ W i) (hn : ∀ i, (A i).Nonempty)
    (hh : ∀ i q, q ∈ A i → ∀ z ∈ W i, HAt q z)
    (ht : ∀ i j q, q ∈ A i → ∀ z ∈ W i, z ∈ W j → ∃ t ∈ A j, q =ᶠ[𝓝 z] t)
    (x : Cn 1) {q : Cn 1 → Flag N} (hq : q ∈ A x) : ∀ᶠ z in 𝓝 x, q z = q x := by
  classical
  choose d hd using hn
  let : Nonempty (Cn 1 → Flag N) := ⟨q⟩
  let b (i) (f : Cn 1 → Flag N) := if f ∈ A i then f else d i
  have ok i f : b i f ∈ A i := by unfold b; split_ifs with e; exact e; exact hd i
  let R i := connectedComponentIn (W i) i
  have ro i : IsOpen (R i) := (ho i).connectedComponentIn
  have ri i : i ∈ R i := mem_connectedComponentIn (hi i)
  have sub i : R i ⊆ W i := connectedComponentIn_subset _ _
  have cov : IsCoveringMap (Point.base : Point R b → Cn 1) := by
    refine Q478.Res.LiftGerm.covering ro (fun i ↦ ⟨i,ri i⟩) ?_ ?_
    · intro i j f z hz hz'
      obtain ⟨t,hu,he⟩ := ht i j _ (ok i f) z (sub _ hz) (sub _ hz')
      exact ⟨t,by simpa only [b,ite_eq_left hu] using he⟩
    · intro i f g z hz he y hy
      apply Flag.P_injective
      funext k
      exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun t h ↦ Horizontal.analyticAt_P (hh i _ (ok i f) t (sub i h)) k)
        (fun t h ↦ Horizontal.analyticAt_P (hh i _ (ok i g) t (sub i h)) k)
        isPreconnected_connectedComponentIn hz (he.fun_comp (Flag.P · k)) hy
  let u := sectionAt R b x q ⟨x,ri x⟩
  obtain ⟨t,⟨hx,he⟩,_⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id (Cn 1)) x u rfl
  have base z : (t z).base = z := congrFun he z
  let F z := (t z).germ.value
  have eq (i f z) (hz : t z ∈ sheet R b i f) : F =ᶠ[𝓝 z] b i f := by
    filter_upwards [t.continuous.continuousAt.eventually
      ((sheet_open i f (ro i)).eventually_mem hz)] with w hw
    exact (congrArg Germ.value hw.2).trans (congrArg (b i f) (base w))
  have hol z : HAt F z := by
    obtain ⟨i,f,hz,hf⟩ := (t z).represented
    exact (hh _ _ (ok i f) _ (sub _ (base z ▸ hz))).congr
      ((eq i f z ⟨hz,hf⟩).symm.fun_comp Flag.fil)
  have eg := eq x q x (by rw [hx]; exact ⟨ri x,rfl⟩)
  rw [show b x q = q from ite_eq_left hq] at eg
  exact eg.mono fun z hz ↦ hz.symm.trans ((horizontal_entire_eq hol z x).trans eg.self_of_nhds)

end Positive.Active.CurvePeriod

namespace Positive.Active.SelectedFrame.SectionModel
open PathGeneration.LocalSystem Q478.Cover Q478.Cover.BoundaryInertia PureFrameTate
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec Restriction.top FinitePatch.irr
  FinitePatch.sm WindowCompletion.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel l)
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
local notation "α" => identify F.i₀ F.C b X.r.b
local notation "ρ" => X.T.B.v ≫ X.T.π
local notation "w" => X.T.B.w

private theorem model_ext {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N N' : Model E} (hh : N.h = N'.h) (hl : N.Λ = N'.Λ) (hu : N.lo = N'.lo)
    (hv : N.hi = N'.hi) : N = N' := by
  cases N; cases N'; congr

private theorem flag_ext {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : Model E} {x y : Flag N} (e : x.fil = y.fil) : x = y := by
  cases x; cases y; congr

include h in
/-- The polarization needed to transport a flag to a fixed model is available
above *every* interior point by path lifting on the original frame covering. -/
private theorem matching_frame (o : X.r.V) (x : P.O.ratPt) :
    ∃ y, X.r.v y = x ∧ X.r.markedPairing b o = X.r.markedPairing b y := by
  have := ret_ratPt_connected P.O
  have := ret_ratPt_locallyPathConnected P.O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := P.O.ratPt)
  let γ := PathConnectedSpace.somePath (X.r.v o) x
  let t := X.r.hv.liftPath γ.toContinuousMap o γ.source
  refine ⟨t 1,(congrFun (X.r.hv.liftPath_lifts γ.toContinuousMap o γ.source) 1).trans γ.target,?_⟩
  have e : t 0 = o := X.r.hv.liftPath_zero _ _ _
  exact (congrArg (X.r.markedPairing b) e.symm).trans
    (((X.r.markedPairing_flat h).comp_continuous t.continuous).apply_eq_of_preconnectedSpace 0 1)

/-- A local branch in the *same* effective flag space, still remembering
its genuine marking on the open part. -/
private def Readout (o : X.r.V) (U : Set X.T.B.Z.ratPt) (σ : X.T.B.C.ratPt → X.r.V)
    (q : X.T.B.Z.ratPt → Flag (X.r.markedModel h α o)) : Prop :=
  HolOn q U ∧ ChartHorizontal U q ∧ ContinuousOn σ ((w).pt ⁻¹' U) ∧
    ∀ x, (w).pt x ∈ U → X.r.v (σ x) = (ρ).pt x ∧
      X.r.markedPairing b o = X.r.markedPairing b (σ x) ∧
      (q ((w).pt x)).fil = X.r.markedFil h α (σ x)

private theorem readout_at {o y : X.r.V} {U : Set X.T.B.Z.ratPt}
    (hu : X.r.HasPatchPlucker h X.T.B U) {x : X.T.B.C.ratPt} (hx : (w).pt x ∈ U)
    (hy : X.r.v y = (ρ).pt x) (he : X.r.markedPairing b o = X.r.markedPairing b y) :
    ∃ σ q, X.Readout h o U σ q ∧ σ x = y := by
  obtain ⟨D,_⟩ := hu.2.2.2.2 x hx y hy
  have em : X.r.markedModel h α y = X.r.markedModel h α o := by
    refine model_ext ?_ rfl rfl rfl
    ext u v
    rw [X.r.markedModel_form,X.r.markedModel_form,he]
  have tr : ∃ q : X.T.B.Z.ratPt → Flag (X.r.markedModel h α o),
      HolOn q U ∧ ChartHorizontal U q ∧ ∀ t, (q t).fil = (D.flag t).fil := by
    generalize X.r.markedModel h α o = N at em ⊢
    subst N
    exact ⟨D.flag,D.hol,D.horizontal,fun _ ↦ rfl⟩
  obtain ⟨q,hq,hh,eq⟩ := tr
  refine ⟨D.frame,q,⟨hq,hh,D.cont,fun z hz ↦
    ⟨D.covers hz,?_,(eq _).trans (D.filtration z hz)⟩⟩,D.based⟩
  have hc : IsPathConnected ((w).pt ⁻¹' U) := hu.2.1
  let : PreconnectedSpace ((w).pt ⁻¹' U) := isPreconnected_iff_preconnectedSpace.mp hc.isConnected.isPreconnected
  refine he.trans ((congrArg (X.r.markedPairing b) D.based.symm).trans ?_)
  exact ((X.r.markedPairing_flat h).comp_continuous
    (continuousOn_iff_continuous_domRestrict.mp D.cont)).apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨z,hz⟩

private theorem transfer_readout (o : X.r.V) {U U' : Set X.T.B.Z.ratPt}
    (hu : IsOpen U) (hu' : X.r.HasPatchPlucker h X.T.B U') {x : X.T.B.C.ratPt}
    (hx : (w).pt x ∈ U) (hx' : (w).pt x ∈ U') {σ q} (hq : X.Readout h o U σ q) :
    ∃ τ t, X.Readout h o U' τ t ∧ q =ᶠ[𝓝 ((w).pt x)] t := by
  have := X.T.B.inc
  obtain ⟨hv,he,_⟩ := hq.2.2.2 x hx
  obtain ⟨τ,t,ht,hb⟩ := X.readout_at h hu' hx' hv he
  obtain ⟨A,ha,ha',inj⟩ := X.r.hv.isLocalHomeomorph.isLocallyInjective (σ x)
  have hu₀ := hu.preimage ((w).continuous_pt (Sp.pt (.id ℂ)))
  have hu₁ := hu'.1.preimage ((w).continuous_pt (Sp.pt (.id ℂ)))
  have e : ∀ᶠ z in 𝓝 x, q ((w).pt z) = t ((w).pt z) := by
    filter_upwards [hu₀.mem_nhds hx,hu₁.mem_nhds hx',
      (hu₀.continuousOn_iff.mp hq.2.2.1 hx).eventually (ha.eventually_mem ha'),
      (hu₁.continuousOn_iff.mp ht.2.2.1 hx').eventually (ha.eventually_mem (hb.symm ▸ ha'))]
      with z hz hz' hσ hτ
    obtain ⟨es,_,fs⟩ := hq.2.2.2 z hz
    obtain ⟨et,_,ft⟩ := ht.2.2.2 z hz'
    apply flag_ext
    rw [fs,ft,inj hσ hτ (es.trans et.symm)]
  refine ⟨τ,t,ht,?_⟩
  filter_upwards [((w).isOpenEmbedding_pt _).isOpenMap.image_mem_nhds e] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact hz

include h in
/-- On the complement of the *selected divisor* every initial effective
marking has locally constant filtration along an entire curve. At a missing
point no frame is compared: both germs use the same centered patch. -/
private theorem constant_readout (fin : (range (w).hom)ᶜ.Finite) (o : X.r.V)
    (p : Cn 1 → X.T.B.Z.ratPt) (hp : ∀ z, HolAt p z)
    (off : ∀ z, (p z).val.support ∉ X.T.B.boundary.divisor)
    (k : Cn 1) {x : X.T.B.C.ratPt} (hk : p k = (w).pt x) (hv : X.r.v o = (ρ).pt x) :
    ∃ U σ q, IsOpen U ∧ (w).pt x ∈ U ∧ X.Readout h o U σ q ∧ σ x = o ∧
      ∀ᶠ z in 𝓝 k, q (p z) = q (p k) := by
  classical
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun z ↦ (hp z).continuousAt
  have hf := CurvePeriod.finite_punctures (w) fin
  let a (i) : range p := ⟨p i,mem_range_self i⟩
  have patch (v : range p) : ∃ U, v.val ∈ U ∧ U ⊆ ((range (w).pt)ᶜ \ {v.val})ᶜ ∧
      X.r.HasPatchPlucker h X.T.B U := by
    obtain ⟨i,hi⟩ := v.property
    obtain ⟨U,hU,hsub,_,hP⟩ := X.r.exists_neighbourhood_plucker h X.T.B (p := v.val)
      (hi ▸ off i) ((hf.sdiff (t := {v.val})).isClosed.isOpen_compl.mem_nhds
        (show v.val ∉ (range (w).pt)ᶜ \ {v.val} from fun e ↦ e.2 rfl))
    exact ⟨U,mem_of_mem_nhds hU,hsub,hP⟩
  choose U hu hs hc using patch
  let W i := p ⁻¹' U (a i)
  let branches (v : range p) : Set (Cn 1 → Flag (X.r.markedModel h α o)) :=
    {f | ∃ σ q, X.Readout h o (U v) σ q ∧ f = q ∘ p}
  have ne (i) : (branches (a i)).Nonempty := by
    obtain ⟨t,ht,_⟩ := (hc (a i)).2.2.2.1
    obtain ⟨y,hy,he⟩ := X.matching_frame h o ((ρ).pt t)
    obtain ⟨σ,q,hq,_⟩ := X.readout_at h (hc (a i)) ht hy he
    exact ⟨_,σ,q,hq,rfl⟩
  have hor (i) (f) (h : f ∈ branches (a i)) (z) (hz : z ∈ W i) : HAt f z := by
    obtain ⟨σ,q,hq,rfl⟩ := h
    have ch : ChartHorizontal (W i) (q ∘ p) := ChartHorizontal.comp hq.2.1 (hc (a i)).1 hq.1
      (fun _ _ ↦ hp _) (fun _ h ↦ h)
    exact ch (RegChart.refl .hol (Cn 1)) z (mem_univ _) hz
  have tr (i j f) (he : f ∈ branches (a i)) (z) (hz : z ∈ W i) (hz' : z ∈ W j) :
      ∃ t ∈ branches (a j), f =ᶠ[𝓝 z] t := by
    by_cases hzi : p z ∈ range (w).pt
    · obtain ⟨x,hx⟩ := hzi
      obtain ⟨σ,q,hq,rfl⟩ := he
      obtain ⟨τ,t,ht,et⟩ := X.transfer_readout h o (hc (a i)).1 (hc (a j))
        (x := x) (hx.symm ▸ (show p z ∈ U (a i) from hz))
        (hx.symm ▸ (show p z ∈ U (a j) from hz')) hq
      rw [hx] at et
      exact ⟨_,⟨τ,t,ht,rfl⟩,et.comp_tendsto cp.continuousAt⟩
    · have centre (j) (hj : z ∈ W j) : a z = a j := Subtype.ext
        (Classical.byContradiction fun hn ↦ hs (a j) hj ⟨hzi,hn⟩)
      exact ⟨f,by rw [← centre j hz',centre i hz]; exact he,EventuallyEq.rfl⟩
  have hx : (w).pt x ∈ U (a k) := hk ▸ (show p k ∈ U (a k) from hu _)
  obtain ⟨σ,q,hq,hb⟩ := X.readout_at h (hc (a k)) hx hv rfl
  exact ⟨_,σ,q,(hc (a k)).1,hx,hq,hb,branch_constant W (branches ∘ a)
    (fun i ↦ (hc (a i)).1.preimage cp) (fun i ↦ hu (a i)) ne hor tr k (q := q ∘ p) ⟨σ,q,hq,rfl⟩⟩

/-- Equality of the marked filtrations implies equality in the immersive
chart. The two coordinates on the commutant need not be equal. -/
private theorem flags_eq {K : P.Shrink} (T : F.FlatSheet K X.r)
    (u z : T.D.c.target) (he : X.r.markedFil h α (T.σ u) = X.r.markedFil h α (T.σ z)) :
    T.D.flags h u.val = T.D.flags h z.val := by
  apply flag_ext
  funext i
  rw [(T.effective_at h z u).1 i,(T.effective_at h z z).1 i]
  have e := Submodule.comap_injective_of_surjective (f := (α).toLinearMap)
    (α).surjective (congrFun he i)
  rw [e]

/-- A point where a prescribed effective marking has isolated fibre, on
this actual RET component. Constructed using the flat sheet inside the image
of the étale projection, not by assuming that the component maps onto it. -/
private theorem isolated_marking :
    ∃ (x : X.T.B.C.ratPt) (o : X.r.V), X.r.v o = (ρ).pt x ∧
      ∀ U σ q, IsOpen U → (w).pt x ∈ U → X.Readout h o U σ q → σ x = o →
        ∀ᶠ z in 𝓝 ((w).pt x), q z = q ((w).pt x) → z = (w).pt x := by
  have := X.T.B.irr
  have := X.T.B.et
  have := X.T.B.inc
  let K : P.Shrink := ⟨P,𝟙 _,𝟙 _,denseRange_id,denseRange_id,
    IsPullback.id_horiz P.g.hom,(Category.id_comp _).symm⟩
  obtain ⟨u,_⟩ := SFT.exists_ratPt_mem (X := X.T.B.C)
    (Set.univ_nonempty : (Set.univ : Set X.T.B.C.X).Nonempty) isOpen_univ.isLocallyClosed
  have op : IsOpen (range ((ρ).pt : X.T.B.C.ratPt → P.O.ratPt)) :=
    (HolIsoAt.isLocalHomeomorph (ρ).holIsoAt_pt).isOpenMap.isOpen_range
  obtain ⟨T,ht⟩ := F.exists_flat_sheet K X.r op ⟨_,mem_range_self u⟩
  obtain ⟨z,hz,_,_,hi,_⟩ := T.exists_immersive h
  obtain ⟨x,hx⟩ := ht hz
  subst z
  let z : T.D.c.target := ⟨(ρ).pt x,hz⟩
  have sec (a : T.D.c.target) : X.r.v (T.σ a) = a.val := by
    rw [T.sec]
    change (𝟙 P.O : P.O ⟶ P.O).pt a.val = a.val
    rw [SFT.pt_id]
  refine ⟨x,T.σ z,sec z,?_⟩
  intro U σ q hu hx hq hσ
  obtain ⟨A,ha,ha',inj⟩ := X.r.hv.isLocalHomeomorph.isLocallyInjective (T.σ z)
  have hs := T.D.c.open_target.isOpenMap_subtype_val.image_mem_nhds
    (T.cont.continuousAt.preimage_mem_nhds (ha.mem_nhds ha'))
  obtain ⟨C,hC,hci⟩ := hi.injOn
  obtain ⟨B,hB,hbi⟩ := ((ρ).holIsoAt_pt x).holImmersionAt.injOn
  have hu₀ := hu.preimage ((w).continuous_pt (Sp.pt (.id ℂ)))
  have c := ((ρ).continuous_pt (Sp.pt (.id ℂ))).continuousAt (x := x)
  have ev : ∀ᶠ t in 𝓝 x, q ((w).pt t) = q ((w).pt x) → (w).pt t = (w).pt x := by
    filter_upwards [hu₀.mem_nhds hx,hB,c.preimage_mem_nhds hC,c.preimage_mem_nhds hs,
      (hu₀.continuousOn_iff.mp hq.2.2.1 hx).eventually (ha.eventually_mem (hσ.symm ▸ ha'))]
      with t ht hb hc ha' hs' eq
    obtain ⟨a,ha,he⟩ := ha'
    change a.val = (ρ).pt t at he
    obtain ⟨hv,_,hf⟩ := hq.2.2.2 t ht
    have es := inj hs' ha (hv.trans (he.symm.trans (sec a).symm))
    have eqf := (hf.symm.trans (congrArg Flag.fil eq)).trans (hq.2.2.2 x hx).2.2
    rw [es,hσ] at eqf
    have ee := X.flags_eq h T a z eqf
    rw [he] at ee
    exact congrArg (w).pt (hbi hb (mem_of_mem_nhds hB) (hci hc (mem_of_mem_nhds hC) ee))
  filter_upwards [((w).isOpenEmbedding_pt _).isOpenMap.image_mem_nhds ev] with y hy
  obtain ⟨t,ht,rfl⟩ := hy
  exact ht

include h in
/-- A Brody obstruction with the *actual* reduced active divisor: every
entire curve through the selected interior point avoiding it is constant. -/
theorem active_entire (hd : topologicalKrullDim P.O.X = 1) :
    ∃ x : X.T.B.C.ratPt, ∀ p : ℂ → X.T.B.Z.ratPt, (∀ z, HolAt p z) → (w).pt x ∈ range p →
      (∀ z, (p z).val.support ∉ X.T.B.boundary.divisor) → ∀ i j, p i = p j := by
  obtain ⟨x,o,hv,iso⟩ := X.isolated_marking h
  refine ⟨x,?_⟩
  rintro p hp ⟨s,hs⟩ off
  let u (t : Cn 1) := p (t 0)
  have hol (z) : HolAt u z := (hp _).comp (regAt_apply 0)
  have cu := continuous_iff_continuousAt.mpr (fun t ↦ (hol t).continuousAt)
  have op : IsOpen (u ⁻¹' {(w).pt x}) := by
    apply isOpen_iff_mem_nhds.mpr
    intro k hk
    change u k = (w).pt x at hk
    obtain ⟨U,σ,q,hu,hx,hq,hb,eq⟩ := X.constant_readout h (X.curve_geometry hd).2 o u hol
      (fun t ↦ off (t 0)) k hk hv
    have hh := iso U σ q hu hx hq hb
    rw [← hk] at hh
    filter_upwards [cu.continuousAt.eventually hh,eq] with z hz he
    exact (hz he).trans hk
  have cl : IsClopen (u ⁻¹' {(w).pt x}) := ⟨isClosed_singleton.preimage cu,op⟩
  have eq (i : ℂ) : p i = (w).pt x := by
    change (fun _ : Fin 1 ↦ i) ∈ u ⁻¹' {(w).pt x}
    rw [cl.eq_univ ⟨fun _ ↦ s,hs⟩]; trivial
  exact fun i j ↦ (eq i).trans (eq j).symm

theorem active_subset : X.T.B.boundary.divisor ⊆ (range (w).hom)ᶜ := by
  rw [← complement_of_square X.T.B.square]
  exact X.T.B.boundary.subset

include h in
/-- Even after discarding the inactive punctures, a rational RET model has
at least three distinct active scheme points. -/
theorem rational_active (hd : topologicalKrullDim P.O.X = 1) (e : X.T.B.Z ≅ projectiveLine) :
    2 < X.T.B.boundary.divisor.ncard := by
  obtain ⟨x,hx⟩ := X.active_entire h hd
  refine pointed_three _ ((X.curve_geometry hd).2.subset X.active_subset) ((w).pt x) ?_ hx e
  exact fun ha ↦ X.active_subset ha (((w).ratPt_mem_range _).mp (mem_range_self x))

end Positive.Active.SelectedFrame.SectionModel

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

namespace Positive.Active.CurvePeriod
open Scheme.IdealSheafData
variable {Y Z : Scheme.{0}} (π : Z ⟶ Sp ℂ) [IsIntegral Z] [IsProjective π]
  (hd : topologicalKrullDim Z = 1) {L : Z.Line}
include π hd

/-- The threshold is uniform in the line, not just in powers of one line. -/
theorem big_of_degree (hp : 0 < degree L) : Big L := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨T,hT⟩ := Higgs.curve_threshold π hd
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  let n := (degree T + degree A).toNat + 1
  apply (big_iff_exists_eff_div (ample_of_very ha).big).mpr
  refine ⟨n,Nat.succ_pos _,hT _ ?_⟩
  have he := degree_mul π hd (L ^ n / A) A
  rw [div_mul_cancel,Higgs.curve_degree_pow π hd] at he
  have hl := mul_le_mul_of_nonneg_left (show 1 ≤ degree L by omega) (Int.natCast_nonneg n)
  have : degree T + degree A < (n : ℤ) := by unfold n; omega
  omega

private theorem eff_nonnegative (he : Eff L) : 0 ≤ degree L := by
  obtain ⟨s,hs,x,hx⟩ := he
  rw [degree_eq_zeros π hd hs (fun e ↦ hx.ne_zero (congrFun e x))]
  exact Int.natCast_nonneg _

/-- No section of the line is needed, even in degree zero: use one
fixed auxiliary line for every power before pulling back. -/
theorem pull_nonnegative {β : Y ⟶ Sp ℂ} [IsIntegral Y] [IsProjective β]
    (hy : topologicalKrullDim Y = 1) (μ : Z ⟶ Y) [IsDominant μ] {K : Y.Line}
    (hk : 0 ≤ degree K) : 0 ≤ degree (μ.lineMap K) := by
  obtain ⟨T,hT⟩ := Higgs.curve_threshold β hy
  let n := (degree (μ.lineMap T)).toNat + 1
  have he : Eff (K ^ n * T) := by
    apply hT
    rw [degree_mul β hy,Higgs.curve_degree_pow β hy]
    exact le_add_of_nonneg_left (mul_nonneg (Int.natCast_nonneg n) hk)
  have hp := eff_nonnegative π hd (he.pull μ)
  rw [map_mul,map_pow,degree_mul π hd,Higgs.curve_degree_pow π hd] at hp
  by_contra! hn
  have h := mul_le_mul_of_nonneg_left (show degree (μ.lineMap K) ≤ -1 by omega)
    (Int.natCast_nonneg n)
  have : degree (μ.lineMap T) < (n : ℤ) := by unfold n; omega
  omega

/-- Compute the degree in the actual scheme stalks. In particular no
multiplicity is assigned to a complex point by an analytic convention. -/
private theorem cut_degree {I : Z.IdealSheafData} {s : Z.Raw} {E : Set Z}
    (hc : Cuts I L s) (hs : ∀ x, x ∈ I.support ↔ x ∈ E) (fo : ∃ x, x ∉ E)
    (fin : E.Finite) :
    degree L = ((∑ x ∈ fin.toFinset, (I.colength x).toNat : ℕ) : ℤ) ∧
    (∀ x, I.colength x ≠ ⊤) ∧ ∀ x ∈ E, IsClosed {x} := by
  obtain ⟨y,hy⟩ := fo
  have hn : s ≠ 0 := fun e ↦ (hc.isUnit_iff.mpr (mt (hs y).mp hy)).ne_zero (congrFun e y)
  have hz := finiteZeros π hd.le hc.reg hn
  have eq (x : Z) : vanishing s x = I.colength x := by rw [vanishing,colength,hc.stalk]
  refine ⟨?_,fun x ↦ (eq x) ▸ (hz.length x).ne,fun x hx ↦ hz.closed x ?_⟩
  · rw [degree_eq_zeros π hd hc.reg hn]
    change ((∑ᶠ x, (vanishing s x).toNat : ℕ) : ℤ) = _
    simp_rw [eq]
    congr 1
    apply finsum_eq_sum_of_support_subset
    intro x hx
    apply fin.mem_toFinset.mpr
    exact (hs x).mp (colength_pos.mp (pos_of_ne_zero (fun h ↦ hx (congrArg ENat.toNat h))))
  · rw [eq]; exact (colength_pos.mpr ((hs x).mpr hx)).ne'

/-- On a curve the reduced boundary counts each of its scheme points once. -/
theorem boundary_degree {E : Set Z} (h : SNC π E) (fin : E.Finite) :
    degree (boundaryLine E) = (E.ncard : ℤ) := by
  obtain ⟨he,_,cl⟩ := cut_degree π hd (cuts_boundary h.nc.isCartier)
    (fun _ ↦ mem_support_boundaryIdeal h.nc.isClosed) (exists_off_snc h) fin
  have one (x : Z) (hx : x ∈ fin.toFinset) : ((boundaryIdeal E).colength x).toNat = 1 := by
    rw [boundaryIdeal_of_isClosed h.nc.isClosed]
    have hm : Maximal (· ∈ (⟨E,h.nc.isClosed⟩ : TopologicalSpace.Closeds Z)) x := by
      refine ⟨fin.mem_toFinset.mp hx,fun y hy hxy ↦ ?_⟩
      have hh : x = y := (Scheme.le_iff_specializes.mp hxy).mem_closed (cl y hy) rfl
      exact hh.ge
    rw [colength_vanishingIdeal hm]; rfl
  rw [he,Finset.sum_congr rfl one,ncard_eq_toFinset_card E fin]
  simp

/-- Every point in the inverse image costs at least one. Points in the
selected sub-divisor cost at least `m` instead. -/
private theorem ram_degree {E B : Set Z} {I : Z.IdealSheafData} {s : Z.Raw} {m : ℕ}
    (hc : Cuts I L s) (hs : ∀ x, x ∈ I.support ↔ x ∈ E) (fo : ∃ x, x ∉ E)
    (fin : E.Finite) (sub : B ⊆ E) (hb : IsClosed B) (hB : (boundaryIdeal B).IsCartier)
    (hr : I ≤ boundaryIdeal B ^ m) :
    (E.ncard : ℤ) + (B.ncard : ℤ) * ((m - 1 : ℕ) : ℤ) ≤ degree L := by
  classical
  obtain ⟨he,ht,_⟩ := cut_degree π hd hc hs fo fin
  have fb := fin.subset sub
  have inc : fb.toFinset ⊆ fin.toFinset := Set.Finite.toFinset_mono sub
  have hsum : (∑ x ∈ fin.toFinset, (1 + if x ∈ fb.toFinset then m - 1 else 0 : ℕ)) ≤
      ∑ x ∈ fin.toFinset, (I.colength x).toNat := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have h := colength_pos.mpr ((hs x).mpr (fin.mem_toFinset.mp hx))
    have ho := ENat.toNat_pos h.ne' (ht x)
    split_ifs with hx'
    · have hpos := colength_pos.mpr ((mem_support_boundaryIdeal hb).mpr (fb.mem_toFinset.mp hx'))
      have hle := colength_anti hr x
      rw [hB.colength_pow] at hle
      have hh := (mul_le_mul_of_nonneg_left (Order.one_le_iff_pos.mpr hpos) (bot_le : (0 : ℕ∞) ≤ m)).trans hle
      rw [mul_one] at hh
      have hmx := ENat.toNat_le_toNat hh (ht x)
      rw [ENat.toNat_natCast] at hmx
      omega
    · omega
  rw [Finset.sum_add_distrib,Finset.sum_ite_mem _ _ (fun _ ↦ m - 1),
    Finset.inter_eq_right.mpr inc] at hsum
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at hsum
  rw [he,ncard_eq_toFinset_card B fb,ncard_eq_toFinset_card E fin]
  exact_mod_cast hsum

/-- Every point in a reduced inverse image contributes at least one to
its degree, with no ramification assumption. -/
private theorem preimage_cost {β : Y ⟶ Sp ℂ} {R : Set Y} (hr : SNC β R) (μ : Z ⟶ Y)
    (fo : ∃ x, μ x ∉ R) (fin : (μ ⁻¹' R).Finite) :
    ((μ ⁻¹' R).ncard : ℤ) ≤ degree (μ.lineMap (boundaryLine R)) := by
  let I := (boundaryIdeal R).comap μ
  have hs (x) : x ∈ I.support ↔ x ∈ μ ⁻¹' R :=
    (mem_support_comap _ _ _).trans (mem_support_boundaryIdeal hr.isClosed)
  obtain ⟨he,ht,-⟩ := cut_degree π hd ((cuts_boundary hr.nc.isCartier).comap μ) hs fo fin
  have hc : ∑ _ ∈ fin.toFinset, (1 : ℕ) ≤ ∑ x ∈ fin.toFinset, (I.colength x).toNat := by
    apply Finset.sum_le_sum
    intro x hx
    have ho := colength_pos.mpr ((hs x).mpr (fin.mem_toFinset.mp hx))
    exact ENat.toNat_pos ho.ne' (ht x)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at hc
  rw [he,ncard_eq_toFinset_card _ fin]
  exact_mod_cast hc

/-- Compare the full and residual boundary after pullback, without a
formula for the degree of the covering or any uniformity of fibre sizes. -/
private theorem pull_balance {β : Y ⟶ Sp ℂ} [IsIntegral Y] [IsProjective β]
    (hy : topologicalKrullDim Y = 1) (μ : Z ⟶ Y) [IsDominant μ] {K D R : Y.Line}
    (h : 2 * degree R ≤ 3 * degree K + 2 * degree D) :
    2 * degree (μ.lineMap R) ≤ 3 * degree (μ.lineMap K) + 2 * degree (μ.lineMap D) := by
  have hn : 0 ≤ degree (K ^ 3 * D ^ 2 / R ^ 2) := by
    have e := degree_mul β hy (K ^ 3 * D ^ 2 / R ^ 2) (R ^ 2)
    rw [div_mul_cancel, degree_mul β hy, Higgs.curve_degree_pow β hy,
      Higgs.curve_degree_pow β hy, Higgs.curve_degree_pow β hy] at e
    omega
  have hb := pull_nonnegative π hd (β := β) hy μ hn
  rw [map_div,map_mul,map_pow,map_pow,map_pow] at hb
  have e := degree_mul π hd (μ.lineMap K ^ 3 * μ.lineMap D ^ 2 / μ.lineMap R ^ 2)
    (μ.lineMap R ^ 2)
  rw [div_mul_cancel, degree_mul π hd, Higgs.curve_degree_pow π hd,
    Higgs.curve_degree_pow π hd, Higgs.curve_degree_pow π hd] at e
  omega

end Positive.Active.CurvePeriod

namespace Positive.Active.CurvePeriod

/-! Compute the canonical degree on a curve presented by an isomorphism
with the projective line. All sections and stalks are on the given model. -/
namespace RationalLine
variable {Y : SchFT ℂ} (h : SmoothN Y.π 1)

private def wr (a b : Y.X.Raw) : Y.X.Raw := fun x ↦
  h.cot.volume x (fun _ ↦ a x • cotangent.dx Y.π x (b x) - b x • cotangent.dx Y.π x (a x))

private theorem volume_smul (x : Y.X) (r : Y.X.Os x) (v : (cotangent Y.π).stalk x) :
    h.cot.volume x (fun _ ↦ r • v) = r * h.cot.volume x (fun _ ↦ v) := by
  simpa [smul_eq_mul] using (h.cot.volume x).map_smul_univ (fun _ ↦ r) (fun _ ↦ v)

private theorem wr_swap (a b : Y.X.Raw) : wr h a b = -wr h b a := by
  funext x
  unfold wr
  rw [Pi.neg_apply,← neg_one_mul,← volume_smul h]
  simp only [neg_one_smul,neg_sub]

private theorem wr_at (a b : Y.X.Raw) (x : Y.X) (t : Y.X.Os x) (he : a x * t = b x) :
    wr h a b x = a x ^ 2 * h.volume x (fun _ ↦ t) := by
  have leib : cotangent.dx Y.π x (a x * t) = a x • cotangent.dx Y.π x t +
      t • cotangent.dx Y.π x (a x) := ((cotangent.family Y.π).diff.stalk x).dx_mul ..
  unfold wr SmoothN.volume
  rw [← he,leib,Function.comp_def,← volume_smul h]
  simp only [smul_add,smul_smul,pow_two,add_sub_cancel_right]

private theorem wr_regular {L : Y.X.Line} {a b : Y.X.Raw} {x : Y.X}
    (ha : L.RegAt x a) (hb : L.RegAt x b) (hu : IsUnit (a x)) :
    (canonical Y.π * L ^ 2).RegAt x (wr h a b) := by
  let u := LineBundle.unitize a
  let t : Y.X.Raw := ↑u⁻¹ * b
  have ht : Y.X.RegAt x t := (ha.unitize hu).frame_iff'.mp hb
  have hd := cotangent.regAt_dx Y.π ht
  have hv := h.cot.regAt_volume (fun _ : Fin 1 ↦ hd)
  refine (hv.mul (ha.pow 2)).congr ?_
  filter_upwards [ha.eventually_isUnit hu] with y hy
  have hp : a y * t y = b y := by
    have eq : (u : Y.X.Raw) * t = b := by unfold t; rw [← mul_assoc,Units.mul_inv,one_mul]
    exact (LineBundle.unitize_apply hy) ▸ congrFun eq y
  rw [wr_at h a b y (t y) hp,mul_comm]
  rfl

variable (e : Y ≅ projectiveLine)
private abbrev coordLine := e.hom.hom.lineMap (PSpace.relO1 (Sp ℂ) (Fin 2))
private abbrev s (i : Fin 2) := e.hom.hom.rawMap (PSpace.relX (Sp ℂ) i)
private abbrev aff (i : Fin 2) := ProjectiveLine.ofAffine (Sp ℂ) i ≫ e.inv.hom

private theorem cancels : e.inv.hom ≫ e.hom.hom = 𝟙 projectiveLine.X := by
  rw [← SFT.comp_hom,e.inv_hom_id,SFT.id_hom]

private theorem pull_coord (i j : Fin 2) :
    (aff e i).rawMap (s e j) =
      (ProjectiveLine.ofAffine (Sp ℂ) i).rawMap (PSpace.relX (Sp ℂ) j) := by
  unfold aff s
  rw [← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,Category.assoc,cancels,Category.comp_id]

private theorem coord_germ {A B : Scheme.{0}} (f : A ⟶ B) (U : B.Opens)
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (v : Γ(B,U)) (x : A) :
    f.mapOs x (B.germOs U (f x) (hf trivial) v) = A.germOs ⊤ x trivial (f.appLE U ⊤ hf v) := by
  change f.stalkMap x (B.presheaf.germ U (f x) (hf trivial) v) =
    A.presheaf.germ ⊤ x trivial (f.appLE U ⊤ hf v)
  rw [← CommRingCat.comp_apply,← CommRingCat.comp_apply,Scheme.Hom.appLE,
    Category.assoc,TopCat.Presheaf.germ_res,Scheme.Hom.germ_stalkMap]

private theorem aff_eq (i : Fin 2) (x : 𝔸(Unit; Sp ℂ)) :
    IsUnit ((aff e i).rawMap (s e i) x) ∧
    (aff e i).rawMap (s e i) x * AffineSpace.raw (Sp ℂ) () x =
      (aff e i).rawMap (s e i.rev) x := by
  rw [pull_coord,pull_coord]
  let p := ProjectiveLine.ofAffine (Sp ℂ) i
  have hp := ProjectiveLine.lands_ofAffine (Sp ℂ) i
  refine ⟨((PSpace.isUnit_relX (Sp ℂ) i _).mpr (hp.mem x)).map (p.mapOs x),?_⟩
  have he := congrArg (p.mapOs x) (PSpace.relX_mul_relRatio (Sp ℂ) i i.rev (p x) (hp.mem x))
  erw [map_mul,coord_germ p (ProjectiveLine.chart (Sp ℂ) i) hp (ProjectiveLine.ratio (Sp ℂ) i)] at he
  rw [AffineSpace.raw_apply,← ProjectiveLine.coord_ofAffine (Sp ℂ) i]
  exact he

private theorem aff_mem (i : Fin 2) (y : Y.X) (hy : IsUnit (s e i y)) :
    ∃ x, aff e i x = y := by
  have hm : e.hom.hom y ∈ range (ProjectiveLine.ofAffine (Sp ℂ) i) := by
    rw [ProjectiveLine.range_ofAffine]
    exact (PSpace.isUnit_relX _ i _).mp ((isUnit_map_iff (e.hom.hom.mapOs y) _).mp hy)
  obtain ⟨x,hx⟩ := hm
  refine ⟨x,e.hom.hom.injective ?_⟩
  unfold aff
  rw [← Scheme.Hom.comp_apply,Category.assoc,cancels,Category.comp_id]
  exact hx

private theorem wr_unit (i : Fin 2) (y : Y.X) (hy : IsUnit (s e i y)) :
    IsUnit (wr h (s e i) (s e i.rev) y) := by
  obtain ⟨x,rfl⟩ := aff_mem e i y hy
  let p := aff e i
  obtain ⟨t,ht⟩ := (p.bijective_mapOs x).2 (AffineSpace.raw (Sp ℂ) () x)
  have he : s e i (p x) * t = s e i.rev (p x) := by
    apply (p.bijective_mapOs x).1
    rw [map_mul,ht]; exact (aff_eq e i x).2
  have chart : Y.π.Chart (p x) (fun _ : Fin 1 ↦ t) := by
    apply Scheme.Hom.Chart.of_open (f := p)
    have hp : p ≫ Y.π = 𝔸(Unit; Sp ℂ) ↘ Sp ℂ := by
      unfold p aff
      rw [Category.assoc,e.inv.over]; exact ProjectiveLine.ofAffine_π ..
    rw [hp,Function.comp_def,ht]
    exact (AffineSpace.chart x).reindex finOneEquiv
  rw [wr_at h _ _ _ t he]
  exact (hy.pow 2).mul (h.volume_chart chart)

private abbrev origin : Sp ℂ ⟶ 𝔸(Unit; Sp ℂ) :=
  AffineSpace.homOfVector (𝟙 (Sp ℂ)) (fun _ ↦ 0)

private theorem simple_origin (x : Sp ℂ) :
    RingHom.ker (origin.mapOs x) = Ideal.span {AffineSpace.raw (Sp ℂ) () (origin x)} := by
  have hz : origin.ker = AffineSpace.originIdeal (Sp ℂ) Unit := by
    apply AffineSpace.ker_origin _ (AffineSpace.homOfVector_over ..)
    intro i
    rw [AffineSpace.rawMap_homOfVector]
    funext t
    rw [Scheme.rawOf_apply _ _ (show t ∈ (⊤ : (Sp ℂ).Opens) from trivial),map_zero]; rfl
  have : IsClosedImmersion origin := isClosedImmersion_of_comp_eq_id (𝔸(Unit; Sp ℂ) ↘ Sp ℂ)
    origin (AffineSpace.homOfVector_over ..)
  rw [← origin.stalk_ker,hz,AffineSpace.stalk_originIdeal]
  congr 1
  ext y
  exact ⟨fun ⟨(),he⟩ ↦ he.symm,fun he ↦ ⟨(),Eq.symm he⟩⟩

private theorem stalk_span (x : Sp ℂ) :
    RingHom.ker ((origin ≫ aff e 0).mapOs x) =
      Ideal.span {s e 1 ((origin ≫ aff e 0) x)} := by
  let p := aff e 0
  let y := origin x
  have eq : (RingHom.ker (origin.mapOs x)) =
      Ideal.map (p.mapOs y) (Ideal.span {s e 1 (p y)}) := by
    rw [simple_origin,Ideal.map_span,image_singleton]
    change Ideal.span {AffineSpace.raw (Sp ℂ) () y} = Ideal.span {p.rawMap (s e 1) y}
    obtain ⟨hu,he⟩ := aff_eq e 0 y
    rw [← ProjectiveLine.rev_zero,← he,le_antisymm_iff,Ideal.span_singleton_le_span_singleton,
      Ideal.span_singleton_le_span_singleton]
    exact ⟨hu.mul_left_dvd.mpr (dvd_refl _),dvd_mul_left ..⟩
  change RingHom.ker ((origin ≫ p).mapOs x) = Ideal.span {s e 1 (p y)}
  rw [Scheme.Hom.comp_mapOs]
  change Ideal.comap (p.mapOs y) (RingHom.ker (origin.mapOs x)) = _
  rw [eq,Ideal.comap_map_of_bijective _ (p.bijective_mapOs y)]

private theorem vanish_one (x : Sp ℂ) :
    vanishing (s e 1) ((origin ≫ aff e 0) x) = 1 := by
  let j := origin ≫ aff e 0
  have : IsClosedImmersion j := by
    unfold j aff
    rw [← Category.assoc]
    change IsClosedImmersion (ProjectiveLine.center (Sp ℂ) 0 ≫ e.inv.hom)
    infer_instance
  have he : vanishing (s e 1) (j x) = j.ker.colength (j x) := by
    rw [vanishing,Scheme.IdealSheafData.colength,j.stalk_ker,stalk_span]
  have hy : IsMax x := fun y _ ↦ (Subsingleton.elim y x).le
  have : Ring.KrullDimLE 0 ((Sp ℂ).Os x) :=
    krullDimLE_of_coheight_le (by rw [Order.coheight_eq_zero.mpr hy]; exact bot_le)
  let : Field ((Sp ℂ).Os x) := Ring.KrullDimLE.isField_of_isReduced.toField
  exact he.trans ((j.colength_ker x).trans (Module.length_eq_one ..))

private theorem off_center (x : Sp ℂ) (y : Y.X) (hy : y ≠ (origin ≫ aff e 0) x) :
    IsUnit (s e 1 y) := by
  apply (isUnit_map_iff (e.hom.hom.mapOs y) _).mpr
  apply (PSpace.isUnit_relX (Sp ℂ) 1 _).mpr
  by_contra hn
  have hm : e.hom.hom y ∈ range (ProjectiveLine.center (Sp ℂ) 0) := by
    rw [ProjectiveLine.range_center (Sp ℂ) (show (0 : Fin 2) ≠ 1 by decide)]
    exact hn
  obtain ⟨t,ht⟩ := hm
  rw [Subsingleton.elim t x] at ht
  apply hy
  apply e.hom.hom.injective
  rw [← Scheme.Hom.comp_apply,Category.assoc,aff,Category.assoc,cancels,Category.comp_id]
  exact ht.symm

private theorem degree_coord [IsIntegral Y.X] [IsProjective Y.π]
    (d : topologicalKrullDim Y.X = 1) : degree (coordLine e) = 1 := by
  let x : Sp ℂ := default
  let y := (origin ≫ aff e 0) x
  have hv : vanishing (s e 1) y = 1 := vanish_one e x
  have hu : ∀ z, z ≠ y → IsUnit (s e 1 z) := off_center e x
  have hn : s e 1 ≠ 0 := by
    let z := e.inv.hom (ProjectiveLine.center (Sp ℂ) 1 x)
    have hz : IsUnit (s e 1 z) := by
      apply (isUnit_map_iff (e.hom.hom.mapOs z) _).mpr
      apply (PSpace.isUnit_relX (Sp ℂ) 1 _).mpr
      unfold z
      rw [← Scheme.Hom.comp_apply,cancels]
      exact (ProjectiveLine.lands_center _ 1).mem x
    exact fun hzero ↦ hz.ne_zero (congrFun hzero z)
  rw [degree_eq_zeros Y.π d ((PSpace.reg_relX _ _).pull e.hom.hom) hn]
  change ((∑ᶠ z, (vanishing (s e 1) z).toNat : ℕ) : ℤ) = 1
  rw [finsum_eq_single _ y,hv]; rfl
  intro z hz
  rw [(vanishing_eq_zero z).mpr (hu z hz)]; rfl

include e in
/-- `X₀ dX₁ - X₁ dX₀` has no zeros: on chart `i` it is, up to sign,
`Xᵢ²` times the differential of the affine coordinate. The coordinate
section `X₁` cuts the reduced origin, of length one. -/
theorem canonical_degree [IsIntegral Y.X] [IsProjective Y.π] [Smooth Y.π]
    (d : topologicalKrullDim Y.X = 1) : degree (canonical Y.π) = -2 := by
  have h : SmoothN Y.π 1 := by
    refine ⟨inferInstance,fun x ↦ ?_⟩
    have hd := (Y.π.rdim_eq_dim x).trans d
    exact_mod_cast hd
  let w := wr h (s e 0) (s e 1)
  have hg : (coordLine e).Generates (s e) := (PSpace.generates_relX _ _).pull e.hom.hom
  have both (y : Y.X) : (canonical Y.π * coordLine e ^ 2).RegAt y w ∧ IsUnit (w y) := by
    obtain ⟨i,hi⟩ := hg.exists_isUnit y
    fin_cases i
    · exact ⟨wr_regular h (hg.reg 0 y) (hg.reg 1 y) hi,wr_unit h e 0 y hi⟩
    · unfold w
      rw [wr_swap h]
      exact ⟨(wr_regular h (hg.reg 1 y) (hg.reg 0 y) hi).neg,(wr_unit h e 1 y hi).neg⟩
  have hn : w ≠ 0 := fun he ↦ (both (Classical.arbitrary Y.X)).2.ne_zero (congrFun he _)
  have he : degree (canonical Y.π * coordLine e ^ 2) = 0 := by
    rw [degree_eq_zeros Y.π d (fun y ↦ (both y).1) hn]
    have hz (y : Y.X) : vanishing w y = 0 := (vanishing_eq_zero y).mpr (both y).2
    change ((∑ᶠ y, (vanishing w y).toNat : ℕ) : ℤ) = 0
    simp_rw [hz]; simp
  rw [degree_mul Y.π d,Higgs.curve_degree_pow Y.π d,degree_coord e d] at he
  omega

include e in
/-- A reduced divisor with three points suffices for log general type. -/
theorem log_big [IsIntegral Y.X] [IsProjective Y.π] [Smooth Y.π]
    (d : topologicalKrullDim Y.X = 1) {E : Set Y.X} (hs : SNC Y.π E)
    (fin : E.Finite) (h3 : 2 < E.ncard) : Big (logCanonical Y.π E) := by
  apply big_of_degree Y.π d
  rw [logCanonical,degree_mul Y.π d,canonical_degree e d,boundary_degree Y.π d hs fin]
  omega

end RationalLine
end Positive.Active.CurvePeriod

namespace Positive.Active.SheetModel
open Scheme.IdealSheafData OrderComparison
variable {O Y A : SchFT ℂ} {π : A ⟶ O} {j : O ⟶ Y} {m : ℕ}
    {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop}
    (B : SheetModel π j test m)

/-- Keep the unreduced pullback degree between the two inequalities:
forgetting it prematurely loses the contributions of the other fibres. -/
private theorem curve_costs [IsIntegral Y.X] [Smooth Y.π] (h : NC Y.π (range j.hom)ᶜ)
    (hd : topologicalKrullDim B.Z.X = 1) :
    let D := (range j.hom)ᶜ
    let E := B.μ.hom ⁻¹' D
    (E.ncard : ℤ) + (B.boundary.divisor.ncard : ℤ) * ((m - 1 : ℕ) : ℤ) ≤
      degree (B.μ.hom.lineMap (boundaryLine D)) ∧
    degree (B.μ.hom.lineMap (canonical Y.π)) + degree (B.μ.hom.lineMap (boundaryLine D)) ≤
      degree (canonical B.Z.π) + (E.ncard : ℤ) := by
  have := B.integral
  have := B.proj
  have := B.inc
  have := B.snc.smooth
  have : IsProjective (B.μ.hom ≫ Y.π) := by rw [B.μ.over]; exact B.proj
  let D := (range j.hom)ᶜ
  let E := B.μ.hom ⁻¹' D
  have hfin : E.Finite := by
    unfold E D
    rw [complement_of_square B.square]
    exact finite_curve_boundary B.w B.dense hd
  have hs : ∀ x, x ∈ ((boundaryIdeal D).comap B.μ.hom).support ↔ x ∈ E := fun x ↦
    (mem_support_comap _ _ _).trans (mem_support_boundaryIdeal h.isClosed)
  have hram := CurvePeriod.ram_degree (B.μ.hom ≫ Y.π) hd ((cuts_boundary h.isCartier).comap B.μ.hom)
    hs (exists_off_snc B.snc) hfin B.boundary.subset B.boundary.crossings.nc.isClosed
    B.boundary.crossings.nc.isCartier B.ram
  have hb := CurvePeriod.boundary_degree (B.μ.hom ≫ Y.π) hd B.snc hfin
  obtain ⟨t,ht,hu⟩ := NC.discrepancy B.μ.hom h B.snc.nc (constRdim _) (constRdim _)
  obtain ⟨x,hx⟩ := B.point
  have hp := CurvePeriod.eff_nonnegative (B.μ.hom ≫ Y.π) hd (L :=
    logCanonical (B.μ.hom ≫ Y.π) E / B.μ.hom.lineMap (logCanonical Y.π D)) ⟨t,ht,x,hu x hx⟩
  have he := degree_mul (B.μ.hom ≫ Y.π) hd (logCanonical (B.μ.hom ≫ Y.π) E /
    B.μ.hom.lineMap (logCanonical Y.π D)) (B.μ.hom.lineMap (logCanonical Y.π D))
  rw [div_mul_cancel] at he
  have hl := (le_add_of_nonneg_left hp).trans he.ge
  rw [logCanonical,logCanonical,map_mul,degree_mul (B.μ.hom ≫ Y.π) hd,
    degree_mul (B.μ.hom ≫ Y.π) hd] at hl
  rw [← B.μ.over]
  exact ⟨hram,hl.trans_eq (congrArg (_ + ·) hb)⟩

/-- A lower Riemann--Hurwitz inequality on this very component. Only the
active part of the reduced boundary contributes the extra `m - 1`; all
inactive points cancel against the full reduced logarithmic boundary. -/
theorem curve_ramification [IsIntegral Y.X] [Smooth Y.π] (h : NC Y.π (range j.hom)ᶜ)
    (hd : topologicalKrullDim B.Z.X = 1) :
    degree (B.μ.hom.lineMap (canonical Y.π)) +
      (B.boundary.divisor.ncard : ℤ) * ((m - 1 : ℕ) : ℤ) ≤ degree (canonical B.Z.π) := by
  obtain ⟨hram,hl⟩ := B.curve_costs h hd
  omega

/-- Three full active fibres suffice when the base canonical degree is at
least -2 and the depth is at least four. The other fibres need not be
active, or even unramified. `R` is the residual boundary on the base. -/
theorem three_fibres [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    (h : SNC Y.π (range j.hom)ᶜ) (hy : topologicalKrullDim Y.X = 1)
    (hz : topologicalKrullDim B.Z.X = 1) (hm : 4 ≤ m) (hk : -2 ≤ degree (canonical Y.π))
    {S : Set Y.X} (hs : S ⊆ (range j.hom)ᶜ) (h3 : 2 < S.ncard)
    (hr : SNC Y.π ((range j.hom)ᶜ \ S)) (ha : B.μ.hom ⁻¹' S ⊆ B.boundary.divisor)
    (fin : (range j.hom)ᶜ.Finite) :
    (B.boundary.divisor.ncard : ℤ) ≤ 3 * degree (canonical B.Z.π) ∧
      Big (canonical B.Z.π) := by
  have := B.integral
  have := B.proj
  have := B.rel
  have := B.inc
  have := IsProjective.isProper B.μ.hom
  have := dominant_of_etale_point B.point
  let D := (range j.hom)ᶜ
  let R := D \ S
  let E := B.μ.hom ⁻¹' D
  let A' := B.boundary.divisor
  have hE : E.Finite := by
    unfold E D
    rw [complement_of_square B.square]
    exact finite_curve_boundary B.w B.dense hz
  have sub : A' ⊆ E := B.boundary.subset
  have pos : 0 < A'.ncard := by
    obtain ⟨y,hy'⟩ := (ncard_pos (fin.subset hs)).mp (by omega)
    obtain ⟨x,hx⟩ := B.μ.hom.isClosedMap.isClosed_range.closure_subset (B.μ.hom.denseRange y)
    exact (ncard_pos (hE.subset sub)).mpr ⟨x,ha (show B.μ.hom x ∈ S by rwa [hx])⟩
  have hbal : 2 * degree (boundaryLine R) ≤
      3 * degree (canonical Y.π) + 2 * degree (boundaryLine D) := by
    rw [CurvePeriod.boundary_degree Y.π hy hr (fin.subset sdiff_subset),
      CurvePeriod.boundary_degree Y.π hy h fin]
    have hc := ncard_sdiff_add_ncard_of_subset hs fin
    omega
  have hb := CurvePeriod.pull_balance B.Z.π hz (β := Y.π) hy B.μ.hom hbal
  have hR : (B.μ.hom ⁻¹' R).Finite := hE.subset (preimage_mono sdiff_subset)
  obtain ⟨x,hx⟩ := exists_off_snc B.snc
  have hc := CurvePeriod.preimage_cost B.Z.π hz hr B.μ.hom ⟨x,fun h' ↦ hx h'.1⟩ hR
  have hi : E \ A' ⊆ B.μ.hom ⁻¹' R := fun _ h' ↦ ⟨h'.1,fun h'' ↦ h'.2 (ha h'')⟩
  have hn := ncard_le_ncard hi hR
  have he := ncard_sdiff_add_ncard_of_subset sub hE
  obtain ⟨hc₁,hc₂⟩ := B.curve_costs h.nc hz
  have hm' := mul_le_mul_of_nonneg_left (show (3 : ℤ) ≤ ((m - 1 : ℕ) : ℤ) by omega)
    (Int.natCast_nonneg A'.ncard)
  have hlow : (A'.ncard : ℤ) ≤ 3 * degree (canonical B.Z.π) := by
    simp only [R,E,D,A'] at *
    omega
  exact ⟨hlow,CurvePeriod.big_of_degree B.Z.π hz (by omega)⟩

end Positive.Active.SheetModel

namespace Positive.Active.SelectedFrame.SectionModel
open OrderComparison PathGeneration.LocalSystem
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.sm WindowCompletion.proj
  WindowCompletion.inc WindowCompletion.integral FinitePatch.irr FinitePatch.sm Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel l)
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)

/-- An arc needs no extra `Single` hypothesis on a curve. Its centre meets
one branch by the support equality and at most one by the SNC dimension bound.
Use the monodromy of the original restriction, not its finite quotient. -/
theorem active_iff_infinite (hd : topologicalKrullDim P.O.X = 1)
    (c : Arc X.T.B.μ (range X.W.j.hom)ᶜ) :
    (c.p 0).support ∈ X.T.B.boundary.divisor ↔ ¬ ArcFinite X.W.j X.r.monodromy c := by
  let x := (c.p 0).support
  let B := X.T.B.boundary
  obtain ⟨i,hi⟩ := (B.support x).mp c.hit
  have hc := (Scheme.coheight_le_dim x).trans (X.curve_geometry hd).1.le
  have hh := (B.hs.card_active_le x).trans (WithBot.coe_le_coe.mp hc)
  have : Subsingleton (Scheme.Hom.active x B.J) :=
    Finite.card_le_one_iff_subsingleton.mp (by exact_mod_cast hh)
  have uniq (k) (hk : x ∈ (B.J k).support) : k = i :=
    congrArg Subtype.val (Subsingleton.elim (⟨k,hk⟩ : Scheme.Hom.active x B.J) ⟨i,hi⟩)
  have hs : Single B.J i c := ⟨hi,fun k hne hmem ↦ hne (uniq k hmem)⟩
  refine Iff.trans ?_ (X.r.selected_iff_not_original_finite X.T.B X.r.monodromy
    (MonoidHom.id _) rfl X.T.on_sheet (fun g hg ↦ by
      change g = 1 at hg; rw [hg]; exact IsOfFinOrder.one) hs)
  exact ⟨fun ⟨k,hk⟩ ↦ (uniq k.val hk) ▸ k.property,fun hi' ↦ ⟨⟨i,hi'⟩,hi⟩⟩

open Scheme.IdealSheafData in
/-- Every point, not just some point of each prime divisor, is the centre
of a transverse test on the given RET model of a curve. -/
theorem arc_through (hd : topologicalKrullDim P.O.X = 1) {x : X.T.B.Z.X}
    (hx : X.T.B.μ.hom x ∈ (range X.W.j.hom)ᶜ) :
    ∃ c : Arc X.T.B.μ (range X.W.j.hom)ᶜ, (c.p 0).support = x := by
  have := X.T.B.integral
  have := X.T.B.inc
  have : IsProjective (X.T.B.μ.hom ≫ X.W.T.π) := by rw [X.T.B.μ.over]; exact X.T.B.proj
  let P' := X.T.B.boundary
  obtain ⟨hz,fin⟩ := X.curve_geometry hd
  rw [← complement_of_square X.T.B.square] at fin
  have hs := X.T.B.snc
  obtain ⟨_,_,cl⟩ := CurvePeriod.cut_degree (X.T.B.μ.hom ≫ X.W.T.π) hz
    (cuts_boundary hs.nc.isCartier) (fun _ ↦ mem_support_boundaryIdeal hs.nc.isClosed)
    (exists_off_snc hs) fin
  obtain ⟨i,hi⟩ := (P'.support x).mp hx
  obtain ⟨c,hc⟩ := P'.realized i
  have hg := (P'.irred i).isGenericPoint_genericPoint (P'.J i).support.isClosed
  have hcl := cl _ ((P'.support _).mpr ⟨i,hg.mem⟩)
  have ex : x = (P'.irred i).genericPoint := (hg.specializes hi).mem_closed hcl rfl
  have ec : (c.p 0).support = (P'.irred i).genericPoint := (hg.specializes hc.1).mem_closed hcl rfl
  exact ⟨c,ec.trans ex.symm⟩

/-- The active divisor consists precisely of the centres of arcs with
infinite local image. In dimension one the realization on a component
provided by `Split` has to pass through its unique scheme point. -/
theorem infinite_centres (hd : topologicalKrullDim P.O.X = 1) :
    {x | ∃ c : Arc X.T.B.μ (range X.W.j.hom)ᶜ,
      (c.p 0).support = x ∧ ¬ ArcFinite X.W.j X.r.monodromy c} = X.T.B.boundary.divisor := by
  ext x
  constructor
  · rintro ⟨c,rfl,hc⟩
    exact (X.active_iff_infinite hd c).mpr hc
  · intro hx
    obtain ⟨c,rfl⟩ := X.arc_through hd (X.T.B.boundary.subset hx)
    exact ⟨c,rfl,(X.active_iff_infinite hd c).mp hx⟩

include h in
theorem rational_infinite_centres (hd : topologicalKrullDim P.O.X = 1)
    (e : X.T.B.Z ≅ projectiveLine) :
    2 < {x | ∃ c : Arc X.T.B.μ (range X.W.j.hom)ᶜ,
      (c.p 0).support = x ∧ ¬ ArcFinite X.W.j X.r.monodromy c}.ncard := by
  rw [X.infinite_centres hd]
  exact X.rational_active h hd e

include h in
/-- Log general type on the actual rational RET model, using only the
original infinite-image centres. The ordinary canonical line on this
model has degree -2, so this is deliberately a logarithmic assertion. -/
theorem rational_active_big (hd : topologicalKrullDim P.O.X = 1)
    (e : X.T.B.Z ≅ projectiveLine) : Big (logCanonical X.T.B.Z.π X.T.B.boundary.divisor) := by
  have := X.T.B.integral
  have := X.T.B.smooth
  have := X.T.B.proj
  obtain ⟨hz,hfin⟩ := X.curve_geometry hd
  have hs : SNC X.T.B.Z.π X.T.B.boundary.divisor := by
    rw [← X.T.B.μ.over]; exact X.T.B.boundary.crossings
  exact RationalLine.log_big e hz hs (hfin.subset X.active_subset) (X.rational_active h hd e)

/-- A lower bound using the prescribed depth alone, independent of the
auxiliary exponent chosen by the RET construction. -/
theorem canonical_lower (hd : topologicalKrullDim P.O.X = 1) :
    degree (X.T.B.μ.hom.lineMap (canonical X.W.T.π)) +
      (X.T.B.boundary.divisor.ncard : ℤ) * (l : ℤ) ≤ degree (canonical X.T.B.Z.π) := by
  have hl : l ≤ (l + 1) * X.T.s - 1 := Nat.le_sub_one_of_lt (Nat.le_mul_of_pos_right _ X.T.pos)
  apply le_trans _ (X.T.B.curve_ramification X.W.snc.nc (X.curve_geometry hd).1)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hl) (Int.natCast_nonneg _)) _

include h in
/-- Here the three units of depth come from entire-curve rigidity on the
marked period charts, not an assumption on the number of punctures. -/
theorem rational_ramification (hd : topologicalKrullDim P.O.X = 1)
    (e : X.T.B.Z ≅ projectiveLine) :
    degree (X.T.B.μ.hom.lineMap (canonical X.W.T.π)) + 3 * (l : ℤ) ≤
      degree (canonical X.T.B.Z.π) := by
  have h3 : (3 : ℤ) ≤ X.T.B.boundary.divisor.ncard := by
    have := X.rational_active h hd e
    omega
  exact (add_le_add_right (mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg l)) _).trans
    (X.canonical_lower hd)

/-- Numerical input on the base remains nonnegative on the sheet, even if
no tensor power on the base has been supplied with a nonzero section. -/
theorem canonical_lower_of_nonnegative (hd : topologicalKrullDim P.O.X = 1)
    (hk : 0 ≤ degree (canonical X.W.T.π)) :
    (X.T.B.boundary.divisor.ncard : ℤ) * (l : ℤ) ≤ degree (canonical X.T.B.Z.π) := by
  have := X.T.B.integral
  have := X.T.B.proj
  have := dominant_of_etale_point X.T.B.point
  have hy := (Resolved.etale_dim X.W.j).symm.trans hd
  have hb := pull_nonnegative X.T.B.Z.π (X.curve_geometry hd).1 (β := X.W.T.π) hy X.T.B.μ.hom hk
  exact (le_add_of_nonneg_left hb).trans (X.canonical_lower hd)

/-- One infinite local monodromy on one sheet suffices in nonnegative base
canonical degree. The base may have degree zero; neither curve is assumed
of general type. The quotient depth need only be positive. -/
theorem big_of_curve_arc (hd : topologicalKrullDim P.O.X = 1) (hl : 0 < l)
    (hk : 0 ≤ degree (canonical X.W.T.π)) (c : Arc X.T.B.μ (range X.W.j.hom)ᶜ)
    (hc : ¬ ArcFinite X.W.j X.r.monodromy c) : Big (canonical X.T.B.Z.π) := by
  have := X.T.B.integral
  have := X.T.B.proj
  obtain ⟨hz,fin⟩ := X.curve_geometry hd
  have ha := (ncard_pos (fin.subset X.active_subset)).mpr ⟨_,(X.active_iff_infinite hd c).mpr hc⟩
  exact big_of_degree X.T.B.Z.π hz ((mul_pos (Int.natCast_pos.mpr ha)
    (Int.natCast_pos.mpr hl)).trans_le (X.canonical_lower_of_nonnegative hd hk))

open Scheme.IdealSheafData in
/-- On the base curve, *any* subfamily of the boundary points (even one
specified by an analytic extension problem) is SNC. -/
theorem snc_subset (hd : topologicalKrullDim P.O.X = 1) {E : Set X.W.T.X}
    (he : E ⊆ (range X.W.j.hom)ᶜ) : SNC X.W.T.π E := by
  have hy := (Resolved.etale_dim X.W.j).symm.trans hd
  have fin := finite_curve_boundary X.W.j X.W.dense hy
  have hs := X.W.snc
  obtain ⟨_,_,cl⟩ := CurvePeriod.cut_degree X.W.T.π hy (cuts_boundary hs.nc.isCartier)
    (fun _ ↦ mem_support_boundaryIdeal hs.nc.isClosed) (exists_off_snc hs) fin
  let A := X.W.tori
  have eq (i : Fin A.n) {x : X.W.T.X} (hx : x ∈ (A.I i).support) : x = (A.irred i).genericPoint := by
    have hg := (A.irred i).isGenericPoint_genericPoint (A.I i).support.isClosed
    exact (hg.specializes hx).mem_closed (cl _ ((A.support _).mpr ⟨i,hg.mem⟩)) rfl
  let s := {i : Fin A.n | (A.irred i).genericPoint ∈ E}
  have hset : A.divisor s = E := by
    ext x
    constructor
    · rintro ⟨i,hi⟩
      rw [eq i.val hi]
      exact i.property
    · intro hx
      obtain ⟨i,hi⟩ := (A.support _).mp (he hx)
      exact ⟨⟨i,show (A.irred i).genericPoint ∈ E by rwa [← eq i hi]⟩,hi⟩
  rw [← hset]
  exact A.crossings s

/-- On the rational base, use just the punctures with no single-valued
horizontal representative. No comparison with monodromy is needed here. -/
theorem rational_period_big (ht : Prescribed.Translates G M)
    (hd : topologicalKrullDim P.O.X = 1) (e : X.W.T ≅ projectiveLine) :
    Big (logCanonical X.W.T.π (badSupport X.W.j F.period)) := by
  obtain ⟨hy,fin,h3⟩ := X.base_curve ht hd
  have off := badSupport_subset X.W.j F.period
  exact RationalLine.log_big e hy (X.snc_subset hd off) (fin.subset off) (h3 e)

/-- Only three base points must have fully active inverse image. All
other fibres may contain omitted primes. The residual SNC condition is
proved on this completion, and the depth does not depend on `T.s`. -/
theorem big_of_three_fibres (hd : topologicalKrullDim P.O.X = 1) (hl : 3 ≤ l)
    (hk : -2 ≤ degree (canonical X.W.T.π)) {E : Set X.W.T.X}
    (he : E ⊆ (range X.W.j.hom)ᶜ) (h3 : 2 < E.ncard)
    (ha : X.T.B.μ.hom ⁻¹' E ⊆ X.T.B.boundary.divisor) : Big (canonical X.T.B.Z.π) := by
  have hy := (Resolved.etale_dim X.W.j).symm.trans hd
  have hm : 4 ≤ (l + 1) * X.T.s := le_trans (by omega : 4 ≤ l + 1) (Nat.le_mul_of_pos_right _ X.T.pos)
  exact (X.T.B.three_fibres X.W.snc hy (X.curve_geometry hd).1 hm hk he h3
    (X.snc_subset hd sdiff_subset) ha (finite_curve_boundary X.W.j X.W.dense hy)).2

/-- It is enough that the original return matrices retain three base
points. No assumption on the exceptional primes of `B` is required. -/
theorem big_of_three_retained (hd : topologicalKrullDim P.O.X = 1) (hl : 3 ≤ l)
    (hk : -2 ≤ degree (canonical X.W.T.π)) (h3 : 2 < (F.maxBoundary X.W.tori).ncard) :
    Big (canonical X.T.B.Z.π) := by
  have off := F.maxBoundary_off X.W.tori
  exact X.big_of_three_fibres hd hl hk off h3
    (X.T.B.preimage_subset_of_discTest (F.maxBoundary_discTest X.W.tori)
      (F.maxBoundary_snc X.W.tori).nc off)

/-- On a rational base, a non-big model has an actual finite-image arc
above a puncture where the period fails to extend on the base. The two
conditions refer to different spaces; ramification need not descend. -/
theorem rational_base_obstruction (ht : Prescribed.Translates G M)
    (hd : topologicalKrullDim P.O.X = 1) (hl : 3 ≤ l)
    (iso : X.W.T ≅ projectiveLine)
    (hn : ¬ Big (canonical X.T.B.Z.π)) :
    ∃ c : Arc X.T.B.μ (range X.W.j.hom)ᶜ, ArcFinite X.W.j X.r.monodromy c ∧
      X.T.B.μ.hom (c.p 0).support ∈ badSupport X.W.j F.period := by
  by_contra hbad
  have off := badSupport_subset X.W.j F.period
  apply hn
  obtain ⟨hy,_,h3⟩ := X.base_curve ht hd
  refine X.big_of_three_fibres hd hl (RationalLine.canonical_degree iso hy).ge off (h3 iso) ?_
  intro x hx
  obtain ⟨c,rfl⟩ := X.arc_through hd (off hx)
  exact (X.active_iff_infinite hd c).mpr fun hc ↦ hbad ⟨c,hc,hx⟩

end Positive.Active.SelectedFrame.SectionModel

namespace Positive.Whole.NormalModification
attribute [local instance] NormalModification.qc FinitePatch.inc PolarizedCover.addW
  PolarizedCover.modW PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
  PolarizedCover.count PolarizedCover.flagAction
variable {S Z : Scheme.{0}} {D : Atlas S} {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ} {b : Sp ℂ ⟶ S}
  {A : AtlasAction D a π} (M : NormalModification A) [IsAffine Z] [GroupoidLaws D]
  (e : π ≫ b = a ≫ D.p) [LocallyOfFiniteType π] [IsSFT (pullback.fst b D.p)]
local notation "p" => M.O.ι.fromNormalization

variable [IsClosedImmersion (pullback.lift π a e)]

attribute [local instance] coverFinite RealLocalLift.addW RealLocalLift.modW RealLocalLift.normV
  RealLocalLift.modV RealLocalLift.finV RealLocalLift.count

variable (lifts : RealLocalLift.{i} (RelativeDiagonal.J₀ D b))

omit [IsSFT (pullback.fst b D.p)] [IsClosedImmersion (pullback.lift π a e)] in
/-- On a one-dimensional node the chosen chart of any admissible part
is at most one-dimensional, and its finite quotient is positive. -/
theorem curve_patch (C : Positive.Active.Part (M.complex e)) (Q : FinitePatch C.complex)
    (hQ : Set.range Q.v.hom ⊆ C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z)))
    (hd : topologicalKrullDim Z = 1) : topologicalKrullDim Q.O.X = 1 := by
  have hw : IsOpenImmersion ((Q.v.hom ≫ C.e.hom) ≫ p) := by
    apply window_open_of_normalization
    rw [M.O.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hQ (Set.mem_range_self x)
  exact Q.curve_of_chart
    (((Q.v.hom ≫ C.e.hom) ≫ p).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hd.le)

/-- At every prescribed depth this selects an actual RET component on the
node, not an abstract open curve with prescribed period representatives. -/
theorem exists_curve_model (hd : topologicalKrullDim Z = 1) (l : ℕ) :
    ∃ (C : Positive.Active.Part (M.complex e)) (Q : FinitePatch C.complex)
      (hQ : Set.range Q.v.hom ⊆ C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z)))
      (X : (M.frameOn e C Q hQ lifts.cover).SectionModel l),
      topologicalKrullDim Q.O.X = 1 ∧ topologicalKrullDim X.T.B.Z.X = 1 ∧
      (range X.T.B.w.hom)ᶜ.Finite ∧ X.T.B.boundary.divisor.Finite ∧
      (∀ _ : X.T.B.Z ≅ projectiveLine, 2 < X.T.B.boundary.divisor.ncard) ∧
      X.periodBoundary.Finite ∧
      (∀ _ : X.T.B.Z ≅ projectiveLine, 2 < X.periodBoundary.ncard) ∧
      (∀ _ : X.W.T ≅ projectiveLine,
        2 < (badSupport X.W.j (M.frameOn e C Q hQ lifts.cover).period).ncard) := by
  obtain ⟨C,Q,hQ,⟨X⟩⟩ := M.exists_section_data e lifts (by rw [hd]; exact zero_lt_one) l
  have h := M.curve_patch e C Q hQ hd
  obtain ⟨d,fin⟩ := X.curve_geometry h
  exact ⟨C,Q,hQ,X,h,d,fin,fin.subset X.active_subset,
    X.rational_active (PureFrameTate.selected_compatible lifts.charts (M.frameOn e C Q hQ lifts.cover)) h,
    fin.subset X.periodBoundary_subset,
    X.rational_periodBoundary lifts.cover.curve_translates h,
    (X.base_curve lifts.cover.curve_translates h).2.2⟩

/-- Single-arc input on the compactification of a single chosen part. The
same realization supplies the finite cover of the full normalization. -/
theorem window_of_curve_arc (hd : topologicalKrullDim Z = 1)
    (C : Positive.Active.Part (M.complex e)) (Q : FinitePatch C.complex)
    (hQ : Set.range Q.v.hom ⊆ C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z)))
    {l : ℕ} (X : (M.frameOn e C Q hQ lifts.cover).SectionModel l) (hl : 0 < l)
    (hk : 0 ≤ degree (canonical X.W.T.π))
    (c : OrderComparison.Arc X.T.B.μ (range X.W.j.hom)ᶜ)
    (hc : ¬ ArcFinite X.W.j X.r.monodromy c) : ComplexWindow M.action (p ⁻¹ᵁ M.O) := by
  have hb := X.big_of_curve_arc (M.curve_patch e C Q hQ hd) hl hk c hc
  exact M.window_of_minimal_section e lifts ⟨C,Q,hQ,l,X,(X.T.hyperplane_iff X.j).mpr hb⟩

/-- Original monodromy test at just three points of a single chosen base. -/
theorem window_of_three_retained (hd : topologicalKrullDim Z = 1)
    (C : Positive.Active.Part (M.complex e)) (Q : FinitePatch C.complex)
    (hQ : Set.range Q.v.hom ⊆ C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z)))
    {l : ℕ} (X : (M.frameOn e C Q hQ lifts.cover).SectionModel l) (hl : 3 ≤ l)
    (hk : -2 ≤ degree (canonical X.W.T.π))
    (h3 : 2 < ((M.frameOn e C Q hQ lifts.cover).maxBoundary X.W.tori).ncard) :
    ComplexWindow M.action (p ⁻¹ᵁ M.O) := by
  have hb := X.big_of_three_retained (M.curve_patch e C Q hQ hd) hl hk h3
  exact M.window_of_minimal_section e lifts ⟨C,Q,hQ,l,X,(X.T.hyperplane_iff X.j).mpr hb⟩

/-- The exceptional arc in the rational-base alternative is on the very
RET model used to produce the equivariant cover. -/
theorem rational_curve_obstruction (hd : topologicalKrullDim Z = 1)
    (C : Positive.Active.Part (M.complex e)) (Q : FinitePatch C.complex)
    (hQ : Set.range Q.v.hom ⊆ C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z)))
    {l : ℕ} (X : (M.frameOn e C Q hQ lifts.cover).SectionModel l) (hl : 3 ≤ l)
    (iso : X.W.T ≅ projectiveLine)
    (hn : ¬ ComplexWindow M.action (p ⁻¹ᵁ M.O)) :
    ∃ c : OrderComparison.Arc X.T.B.μ (range X.W.j.hom)ᶜ, ArcFinite X.W.j X.r.monodromy c ∧
      X.T.B.μ.hom (c.p 0).support ∈ badSupport X.W.j (M.frameOn e C Q hQ lifts.cover).period := by
  refine X.rational_base_obstruction lifts.cover.curve_translates (M.curve_patch e C Q hQ hd)
    hl iso fun hb ↦ hn ?_
  exact M.window_of_minimal_section e lifts ⟨C,Q,hQ,l,X,(X.T.hyperplane_iff X.j).mpr hb⟩

/-- The *additional* condition is horizontal extension on the **base**
at the projections of finite-image arcs. Single-valued extension only
after ramified base change is not substituted for this condition. -/
theorem window_of_rational_base (hd : topologicalKrullDim Z = 1)
    (C : Positive.Active.Part (M.complex e)) (Q : FinitePatch C.complex)
    (hQ : Set.range Q.v.hom ⊆ C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z)))
    {l : ℕ} (X : (M.frameOn e C Q hQ lifts.cover).SectionModel l) (hl : 3 ≤ l)
    (iso : X.W.T ≅ projectiveLine)
    (fill : ∀ c : OrderComparison.Arc X.T.B.μ (range X.W.j.hom)ᶜ,
      ArcFinite X.W.j X.r.monodromy c → ∀ y : X.W.T.ratPt,
      y.val.support = X.T.B.μ.hom (c.p 0).support →
      ∃ U q, y ∈ U ∧ Represents X.W.j (M.frameOn e C Q hQ lifts.cover).period U q) :
    ComplexWindow M.action (p ⁻¹ᵁ M.O) := by
  by_contra hn
  obtain ⟨c,hc,y,hy,ey⟩ := M.rational_curve_obstruction e lifts hd C Q hQ X hl iso hn
  exact hy.2 (fill c hc y ey)

/-- What remains if a positive-depth model over a nonnegative base does
not give a window: degree zero, no infinite local image, and a *compact*
pointed entire-curve obstruction, with no punctures left to avoid. -/
theorem curve_obstruction (hd : topologicalKrullDim Z = 1)
    (C : Positive.Active.Part (M.complex e)) (Q : FinitePatch C.complex)
    (hQ : Set.range Q.v.hom ⊆ C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z)))
    {l : ℕ} (X : (M.frameOn e C Q hQ lifts.cover).SectionModel l) (hl : 0 < l)
    (hk : 0 ≤ degree (canonical X.W.T.π)) (hn : ¬ ComplexWindow M.action (p ⁻¹ᵁ M.O)) :
    degree (canonical X.T.B.Z.π) = 0 ∧ X.T.B.boundary.divisor = ∅ ∧
    (∀ c : OrderComparison.Arc X.T.B.μ (range X.W.j.hom)ᶜ, ArcFinite X.W.j X.r.monodromy c) ∧
    ∃ x : X.T.B.C.ratPt, ∀ u : ℂ → X.T.B.Z.ratPt, (∀ z, HolAt u z) →
      X.T.B.w.pt x ∈ range u → ∀ i j, u i = u j := by
  have h := M.curve_patch e C Q hQ hd
  have hf (c : OrderComparison.Arc X.T.B.μ (range X.W.j.hom)ᶜ) : ArcFinite X.W.j X.r.monodromy c :=
    Classical.byContradiction fun hc ↦ hn (M.window_of_curve_arc e lifts hd C Q hQ X hl hk c hc)
  have he : X.T.B.boundary.divisor = ∅ := by
    rw [← X.infinite_centres h]
    exact eq_empty_of_forall_notMem fun _ ⟨c,_,hc⟩ ↦ hc (hf c)
  refine ⟨?_,he,hf,?_⟩
  · have := X.T.B.integral
    have := X.T.B.proj
    have hz := (X.curve_geometry h).1
    have hc := X.canonical_lower_of_nonnegative h hk
    rw [he,ncard_empty,Nat.cast_zero,zero_mul] at hc
    refine le_antisymm (le_of_not_gt fun hpos ↦ hn ?_) hc
    exact M.window_of_minimal_section e lifts ⟨C,Q,hQ,l,X,(X.T.hyperplane_iff X.j).mpr
      (big_of_degree X.T.B.Z.π hz hpos)⟩
  · obtain ⟨x,hx⟩ := X.active_entire
      (PureFrameTate.selected_compatible lifts.charts (M.frameOn e C Q hQ lifts.cover)) h
    exact ⟨x,fun u hu hit ↦ hx u hu hit (by simp [he])⟩

end Positive.Whole.NormalModification

end

#print axioms Positive.Active.CurvePeriod.entire_avoiding_two
#print axioms Positive.Active.CurvePeriod.pointed_three
#print axioms Positive.Active.CurvePeriod.entire_hits
#print axioms Positive.Active.CurvePeriod.rational_three
#print axioms Positive.Active.CurvePeriod.branch_constant
#print axioms Positive.Active.SelectedFrame.curve_interior
#print axioms Positive.Active.SelectedFrame.SectionModel.rational_boundary
#print axioms Positive.Active.SelectedFrame.SectionModel.active_entire
#print axioms Positive.Active.SelectedFrame.SectionModel.rational_active
#print axioms Positive.Whole.NormalModification.exists_curve_model
#print axioms Positive.Active.CurvePeriod.boundary_degree
#print axioms Positive.Active.SheetModel.curve_ramification
#print axioms Positive.Active.SelectedFrame.SectionModel.active_iff_infinite
#print axioms Positive.Active.SelectedFrame.SectionModel.rational_ramification
#print axioms Positive.Active.SelectedFrame.SectionModel.big_of_curve_arc
#print axioms Positive.Whole.NormalModification.window_of_curve_arc
#print axioms Positive.Active.SelectedFrame.SectionModel.rational_infinite_centres
#print axioms Positive.Whole.NormalModification.curve_obstruction
#print axioms Positive.Active.SheetModel.three_fibres
#print axioms Positive.Active.SelectedFrame.SectionModel.arc_through
#print axioms Positive.Active.SelectedFrame.SectionModel.snc_subset
#print axioms Positive.Active.SelectedFrame.SectionModel.big_of_three_fibres
#print axioms Positive.Active.SelectedFrame.SectionModel.big_of_three_retained
#print axioms Positive.Active.SelectedFrame.SectionModel.rational_base_obstruction
#print axioms Positive.Whole.NormalModification.window_of_three_retained
#print axioms Positive.Whole.NormalModification.rational_curve_obstruction
#print axioms Positive.Whole.NormalModification.window_of_rational_base
#print axioms Positive.Active.CurvePeriod.RationalLine.canonical_degree
#print axioms Positive.Active.CurvePeriod.RationalLine.log_big
#print axioms Positive.Active.SelectedFrame.SectionModel.rational_active_big
#print axioms Positive.Active.SelectedFrame.SectionModel.rational_period_big
