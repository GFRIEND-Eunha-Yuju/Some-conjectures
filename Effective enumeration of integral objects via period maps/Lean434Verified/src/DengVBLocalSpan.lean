import DengVBAlgebraize
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.HolDomain

/-! # Local line generation by principal parts on curves

Use two consecutive pole orders at a point. The obstructions at all orders
lie in the **untwisted** first cohomology group. Stabilization of their
kernels lets us prescribe the highest coefficient of a principal part.

Independently, the span of global line columns is saturated. Interpolate
on a finite sum of lines and divide in the target. Thus a full-rank
meromorphic frame, tested by a nonzero germ at just one point, suffices
for generation at every point, with no cohomology bound on the target.

Finally, normalizing just one nonzero meromorphic section gives an
actual line subbundle. Rank induction then only needs one such section
on each vector bundle quotient of rank at least two.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 85000

namespace Positive.Active.Deng.AlgebraicBlocks
open FinitePresent
namespace VBLocalSpan

variable {X : Type} [TopologicalSpace X] {R : RingSh.{0} (TopSite X)}
  {M P Q : ModSh.{0,0,0} R}

/-- Compare the exact sequences with common middle term `Q`. Given a
principal part modulo `d ∘ b`, its image modulo `d` lifts whenever the
kernel on first cohomology has not grown. -/
theorem lift_last [T1Space X] (x : X) (b : M.Hom P) (d : P.Hom Q)
    (hb : ∀ y, Injective (b y)) (hd : ∀ y, Injective (d y))
    (hoff : ∀ y, y ≠ x → Surjective (d.comp b y))
    (hk : ∀ c, (d.comp b).H 1 c = 0 → b.H 1 c = 0) (m : Q x) :
    ∃ r : Q.Sections, m - r x () ∈ d.range x := by
  let j := d.comp b
  have e : ModSh.ShortExact j j.range.mkQ :=
    ⟨fun y => (hd y).comp (hb y), fun y => LinearMap.exact_map_mkQ_range (j y),
      j.range.mkQ_surjective⟩
  have e' : ModSh.ShortExact d d.range.mkQ :=
    ⟨hd, fun y => LinearMap.exact_map_mkQ_range (d y), d.range.mkQ_surjective⟩
  have hle : j.range ≤ d.range.comap (ModSh.Hom.id Q) := by
    rintro y _ ⟨v,rfl⟩
    exact ⟨b y v,rfl⟩
  let w := j.range.mapQ d.range (ModSh.Hom.id Q) hle
  have hw : d.range.mkQ.comp (ModSh.Hom.id Q) = w.comp j.range.mkQ :=
    (j.range.mapQ_comp_mkQ d.range (ModSh.Hom.id Q) hle).symm
  obtain ⟨s,hs,es⟩ := Q.exists_regAt m
  have ht : j.range.quotient.sheets.Global (j.range.mkQ.rawMap s) := by
    apply Sheets.global_of_regAt
    intro y
    by_cases hy : y = x
    · subst y; exact j.range.mkQ.regAt hs
    refine (j.range.quotient.regAt_zero y).congr ?_
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show y ∈ ({x} : Set X)ᶜ from hy)] with z hz
    exact ((Submodule.Quotient.mk_eq_zero (j.range z)).mpr (hoff z hz (s z))).symm
  let q := Sheets.mkGlobal _ _ ht
  let t := j.range.quotient.hZero q
  have hzero : e'.conn (i := 0) (j := 1) rfl (w.H 0 t) = 0 := by
    refine (e.conn_natural e' b (ModSh.Hom.id Q) w rfl hw (i := 0) (j := 1) rfl t).trans ?_
    exact hk _ ((e.les.left (i := 0) (j := 1) rfl).apply_apply_eq_zero t)
  obtain ⟨z,hz⟩ := (e'.les.right rfl _).mp hzero
  obtain ⟨r,rfl⟩ := Q.hZero.surjective z
  have he : d.range.mkQ.sections r = w.sections q := by
    apply d.range.quotient.hZero.injective
    rw [← ModSh.Hom.H_hZero, ← ModSh.Hom.H_hZero]
    exact hz
  refine ⟨r,?_⟩
  rw [← es]
  exact (Submodule.Quotient.eq (d.range x)).mp (congrArg (fun f => f x ()) he.symm)

section Poles
variable {L : LineBundle R} {s : R.Raw}

/-- Raising the pole order by one. -/
private def step (M : ModSh.{0,0,0} R) (hs : L.Reg s) (n : ℕ) :
    (M.twist (L ^ n)).Hom (M.twist (L ^ (n+1))) where
  stalk y := s y • (LinearMap.id : M y →ₗ[R y] M y)
  good := Sheets.map_of_regAt fun y t ht => by
    change M.TwRegAt (L ^ (n+1)) y (s • t)
    rw [pow_succ']
    exact ModSh.TwRegAt.smul (M := M) (K := L ^ n) ht (hs y)

private theorem step_comp (M : ModSh.{0,0,0} R) (hs : L.Reg s) (n : ℕ) :
    (step M hs n).comp (M.smulMap _ (hs.pow n)) = M.smulMap _ (hs.pow (n+1)) := by
  ext y m
  change s y • ((s ^ n) y • m) = (s ^ (n+1)) y • m
  rw [pow_succ', Pi.mul_apply, mul_smul]

/-- Only the untwisted group needs to be Noetherian over the scalars. -/
private theorem stable {k : Type} [CommRing k] (α : k →+* R.Sections) (hs : L.Reg s)
    (hf : letI := M.scalar α; _root_.IsNoetherian k (M.H 1)) :
    ∃ n : ℕ, ∀ c, (M.smulMap _ (hs.pow (n+1))).H 1 c = 0 →
      (M.smulMap _ (hs.pow n)).H 1 c = 0 := by
  let := M.scalar α
  let K (n : ℕ) : Submodule k (M.H 1) :=
    letI := (M.twist (L ^ n)).scalar α
    LinearMap.ker ((M.smulMap _ (hs.pow n)).HLinear α 1)
  have hK : Monotone K := by
    apply monotone_nat_of_le_succ
    intro n c hc
    change (M.smulMap _ (hs.pow n)).H 1 c = 0 at hc
    change (M.smulMap _ (hs.pow (n+1))).H 1 c = 0
    rw [← step_comp M hs n, ModSh.Hom.comp_H, AddMonoidHom.comp_apply, hc, map_zero]
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr hf ⟨K,hK⟩
  exact ⟨n,fun _ hc => (show K (n+1) ≤ K n from (hn _ (Nat.le_succ n)).ge) hc⟩

variable [T1Space X] [∀ x, IsLocalRing (R x)] [∀ x, IsDomain (R x)]

/-- At a point admitting an isolated Cartier zero, some power of its
line bundle generates the twisted stalk, not just the generic fibre. -/
theorem span_at_pole {k : Type} [CommRing k] (α : k →+* R.Sections) (hM : M.VB)
    (hf : letI := M.scalar α; _root_.IsNoetherian k (M.H 1))
    (x : X) (hs : L.Reg s) (hn : s x ≠ 0) (hx : s x ∈ IsLocalRing.maximalIdeal (R x))
    (hu : ∀ y, y ≠ x → IsUnit (s y)) :
    ∃ n : ℕ, Submodule.span (R x) (Set.range fun r : (M.twist (L ^ (n+1))).Sections =>
      r x ()) = ⊤ := by
  obtain ⟨n,hk⟩ := stable (M := M) α hs hf
  let b := M.smulMap _ (hs.pow n)
  let d := step M hs n
  have ne (y : X) : s y ≠ 0 := by
    by_cases h : y = x
    · exact h ▸ hn
    exact (hu y h).ne_zero
  have hb (y : X) : Injective (b y) := by
    let := (hM y).free
    exact smul_right_injective (M y) (show (s ^ n) y ≠ 0 by
      rw [Pi.pow_apply]; exact pow_ne_zero n (ne y))
  have hd (y : X) : Injective (d y) := by
    let := (hM y).free
    exact smul_right_injective (M y) (ne y)
  have hoff (y : X) (hy : y ≠ x) : Surjective (d.comp b y) := by
    rw [show d.comp b = _ from step_comp M hs n]
    exact (show IsUnit ((s ^ (n+1)) y) by rw [Pi.pow_apply]; exact (hu y hy).pow _).smul_bijective.2
  refine ⟨n,top_unique ?_⟩
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (hM.ft x).finite.fg_top
    (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal (R x)) bot_ne_top).ge ?_
  intro m _
  obtain ⟨r,v,hv⟩ := lift_last x b d hb hd hoff (by rw [show d.comp b = _ from step_comp M hs n]; exact hk) m
  refine Submodule.mem_sup.mpr ⟨r x (), Submodule.subset_span ⟨r,rfl⟩, m - r x (), ?_, add_sub_cancel ..⟩
  rw [← hv]
  exact Submodule.smul_mem_smul hx (Submodule.mem_top (x := v))

end Poles

/-- Glue the reciprocal of a local equation to the standard frame away
from `x`. The resulting section is the equation at `x` and `1` elsewhere. -/
theorem point_line [T1Space X] (x : X) (a : R.Raw) (ha : R.RegAt x a)
    (hx : ¬ IsUnit (a x)) (hu : ∀ᶠ y in 𝓝 x, y ≠ x → IsUnit (a y)) :
    ∃ (L : LineBundle R) (s : R.Raw), L.Reg s ∧ s x = a x ∧ ∀ y, y ≠ x → s y = 1 := by
  classical
  obtain ⟨U,hU,ho,hxU⟩ := mem_nhds_iff.mp (ha.eventually.and hu)
  let u : R.Rawˣ := (LineBundle.unitize a)⁻¹
  have trans (y : X) (hy : y ∈ U) (hne : y ≠ x) :
      (1 : LineBundle R).RegAt y (LineBundle.unitize a).val := by
    have hr : (1 : LineBundle R).RegAt y a := (hU hy).1
    exact hr.unitize ((hU hy).2 hne)
  let A : LineBundle.Atlas R := {
    Frame := fun y v => (y ≠ x ∧ v = 1) ∨ (y ∈ U ∧ v = u)
    eventually := by
      rintro y v (⟨hy,rfl⟩|⟨hy,rfl⟩)
      · filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
          (show y ∈ ({x} : Set X)ᶜ from hy)] with z hz using .inl ⟨hz,rfl⟩
      · filter_upwards [ho.mem_nhds hy] with z hz using .inr ⟨hz,rfl⟩
    cover := by
      intro y
      by_cases h : y = x
      · subst y; exact ⟨u,.inr ⟨hxU,rfl⟩⟩
      exact ⟨1,.inl ⟨h,rfl⟩⟩
    compat := by
      rintro y v w (⟨hy,rfl⟩|⟨hy,rfl⟩) (⟨hz,rfl⟩|⟨hz,rfl⟩)
      · rw [Units.inv_mul]; exact R.regAt_one _
      · rw [inv_one, Units.val_one, one_mul]
        have h := (trans y hz hy).inv
        rw [inv_one] at h
        exact h
      · rw [Units.val_one, mul_one, show u⁻¹ = _ from inv_inv (LineBundle.unitize a)]
        exact trans y hy hz
      · rw [Units.inv_mul]; exact R.regAt_one _ }
  let s : R.Raw := fun y => if y = x then a y else 1
  have off (y : X) (h : y ≠ x) : s y = 1 := ite_eq_right h
  refine ⟨A.line,s,?_,ite_eq_left rfl,off⟩
  intro y
  by_cases h : y = x
  · subst y
    have hframe : A.line.RegAt x u.val := A.regAt_line (.inr ⟨hxU,rfl⟩)
    apply hframe.frame_iff.mpr
    rw [show u⁻¹ = _ from inv_inv (LineBundle.unitize a)]
    refine ha.congr ?_
    filter_upwards [hu] with z hz
    rw [Pi.mul_apply]
    by_cases hzx : z = x
    · subst z
      have ev : (LineBundle.unitize a).val x = 1 := ite_eq_right hx
      rw [ev, one_mul, show s x = a x from ite_eq_left rfl]
    rw [off z hzx, mul_one, LineBundle.unitize_apply (hz hzx)]
  · have hframe : A.line.RegAt y (1 : R.Rawˣ).val := A.regAt_line (.inl ⟨h,rfl⟩)
    refine hframe.congr ?_
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show y ∈ ({x} : Set X)ᶜ from h)] with z hz using (off z hz).symm

section Analytic
variable [Plots X] [T1Space X]

omit [T1Space X] in
private theorem coordinate {x : X} (h : HasDim x 1) :
    ∃ f : X → ℂ, HolIsoAt f x ∧ f x = 0 := by
  obtain ⟨c,hc⟩ := h
  let a := c x 0
  let v := fun z : Cn 1 => z 0 - a
  let w := fun z : ℂ => fun _ : Fin 1 => z + a
  have hv : HolIsoAt v (c x) := by
    refine ⟨(regAt_apply 0).sub regAt_const,w,regAt_pi.mpr (fun _ => regAt_id.add regAt_const),?_,?_⟩
    · filter_upwards with z
      funext i
      rw [Subsingleton.elim i 0]
      simp [w,v]
    · filter_upwards with z
      simp [v,w]
  let f := v ∘ c
  have hf : HolIsoAt f x := hv.comp (c.holIsoAt hc)
  have fx : f x = 0 := sub_self _
  exact ⟨f,hf,fx⟩

omit [T1Space X] in
private theorem punctured_units {x : X} (h : HasDim x 1) (u : HolOs x) (hn : u ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ≠ x → IsUnit (HolSheaf.germ u.rep y) := by
  obtain ⟨f,hf,_⟩ := coordinate h
  obtain ⟨g,hg,el,_⟩ := hf.exists_inverse
  have hfg : g (f x) = x := el.self_of_nhds
  have ht : HolAt u.rep (g (f x)) := hfg.symm ▸ u.holAt_rep
  have nz : ∀ᶠ z in 𝓝[≠] (f x), u.rep (g z) ≠ 0 := by
    refine (ht.comp hg).analyticAt.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro he
    apply hn
    apply u.eq_zero_iff.mpr
    filter_upwards [hf.holAt.continuousAt.eventually he,el] with y hy ey
    exact (congrArg u.rep ey.symm).trans hy
  filter_upwards [hf.holAt.continuousAt.eventually (eventually_nhdsWithin_iff.mp nz),el,
    u.holAt_rep.eventually] with y hy ey hr hne
  change IsUnit (holGerm y u.rep)
  rw [HolRing.isUnit_iff, value_holGerm hr]
  have hne' : f y ≠ f x := fun e => hne (ey.symm.trans ((congrArg g e).trans hfg))
  exact fun he => hy hne' ((congrArg u.rep ey).trans he)

/-- A point of analytic dimension one has an effective Cartier line with
an isolated, nonzero local equation. No algebraization of the point line. -/
theorem analytic_point_line {x : X} (h : HasDim x 1) :
    ∃ (L : HolLine X) (s : (HolSheaf X).Raw), L.Reg s ∧ s x ≠ 0 ∧
      s x ∈ IsLocalRing.maximalIdeal (HolSheaf X x) ∧ ∀ y, y ≠ x → IsUnit (s y) := by
  obtain ⟨f,hf,fx⟩ := coordinate h
  have hnu : ¬ IsUnit (holGerm x f) := by
    rw [HolRing.isUnit_iff, value_holGerm hf.holAt, fx]
    exact not_not.mpr rfl
  have hn : holGerm x f ≠ 0 := by
    intro he
    obtain ⟨g,hg,el,er⟩ := hf.exists_inverse
    have nz : ∀ᶠ z in 𝓝 (f x), z = 0 := by
      have ht : Tendsto g (𝓝 (f x)) (𝓝 x) := by
        have h' : g (f x) = x := el.self_of_nhds
        simpa only [h'] using hg.continuousAt.tendsto
      filter_upwards [ht.eventually ((holGerm_eq_zero_iff hf.holAt).mp he), er] with z hz ez
      exact ez.symm.trans hz
    apply HolOs.parameter_ne_zero (f x)
    apply (holGerm_eq_zero_iff (regAt_id.sub regAt_const)).mpr
    filter_upwards [nz] with z hz using sub_eq_zero.mpr (hz.trans fx.symm)
  have hu : ∀ᶠ y in 𝓝 x, y ≠ x → IsUnit (HolSheaf.germ f y) := by
    obtain ⟨V,hV,hi⟩ := hf.holImmersionAt.injOn
    filter_upwards [hf.holAt.eventually,hV] with y hy hmem hne
    change IsUnit (holGerm y f)
    rw [HolRing.isUnit_iff, value_holGerm hy]
    exact fun he => hne (hi hmem (mem_of_mem_nhds hV) (he.trans fx.symm))
  obtain ⟨L,s,hs,es,off⟩ := point_line x _ (HolSheaf.regAt_germ hf.holAt) hnu hu
  refine ⟨L,s,hs,?_,?_,fun y hy => ?_⟩
  · rw [es]; exact hn
  · rw [es]; exact hnu
  · rw [off y hy]; exact isUnit_one

end Analytic

section Curve
variable {Y : SchFT ℂ} [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
  {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

/-- On a smooth projective integral curve, finite dimensionality of `H¹(F)`
alone suffices. Neither a generating family nor vanishing for twists nor
an algebraic comparison for `F` is required. -/
theorem curve_lineSpan (dim : topologicalKrullDim Y.X = 1) (hF : F.VB)
    (hf : letI := F.scalar (HolSheaf Y.ratPt).holScalar; Module.Finite ℂ (F.H 1))
    (x : Y.ratPt) : lineSpan F x = ⊤ := by
  have := IsProjective.isProper Y.π
  have ed : Y.π.rdim x.val.support = 1 := by
    exact_mod_cast (Y.π.rdim_eq_dim x.val.support).trans dim
  have hd : HasDim x 1 := ed ▸ Y.π.hasDim_an x
  obtain ⟨L,s,hs,hn,hx,hu⟩ := analytic_point_line hd
  have : ∀ y, IsDomain (HolSheaf Y.ratPt y) := fun y => inferInstanceAs (IsDomain (HolOs y))
  let := F.scalar (HolSheaf Y.ratPt).holScalar
  have : Module.Finite ℂ (F.H 1) := hf
  obtain ⟨n,h⟩ := span_at_pole (HolSheaf Y.ratPt).holScalar hF (by infer_instance) x hs hn hx hu
  refine top_unique (h.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨t,rfl⟩
  let r : F.Raw := fun y => t y ()
  have hr : F.TwRegOn ((L ^ (n+1))⁻¹)⁻¹ Set.univ r := by
    rw [inv_inv]; exact fun y _ => t.isGlobal.regAt y
  exact ⟨⟨(L ^ (n+1))⁻¹, ModSh.homOfLine r hr⟩,one_smul (HolSheaf Y.ratPt x) (r x)⟩

end Curve

section Division

/-- At an isolated zero, lift a prescribed germ modulo the local equation.
Here `P` will be a twist of a sum of lines, not the bundle of interest. -/
private theorem lift_mod [T1Space X] [∀ x, IsDomain (R x)] (x : X) (hp : P.VB)
    (hv : Subsingleton (P.H 1)) {L : LineBundle R} {s : R.Raw} (hs : L.Reg s)
    (hn : s x ≠ 0) (hu : ∀ y, y ≠ x → IsUnit (s y)) (v : P x) :
    ∃ (r : (P.twist L).Sections) (z : P x), s x • z = v - r x () := by
  let d := P.smulMap _ hs
  have hd (y : X) : Injective (d y) := by
    have := (hp y).free
    by_cases h : y = x
    · subst y; exact smul_right_injective (P x) hn
    exact (hu y h).smul_bijective.1
  exact lift_last x (ModSh.Hom.id P) d (fun _ => injective_id) hd
    (fun y hy => (hu y hy).smul_bijective.2) (fun _ _ => hv.elim ..) v

/-- Divide a twisted global section if its germ is divisible at the only
zero of `s`. This uses injectivity on stalks, not on residue fibres. -/
private theorem divide_at [∀ x, IsDomain (R x)] (x : X) (hM : M.VB)
    {L : LineBundle R} {s : R.Raw} (hs : L.Reg s) (hn : s x ≠ 0)
    (hu : ∀ y, y ≠ x → IsUnit (s y)) (r : (M.twist L).Sections)
    (m : M x) (he : s x • m = r x ()) : ∃ t : M.Sections, t x () = m := by
  have hi (y : X) : Injective (fun v : M y => s y • v) := by
    have := (hM y).free
    by_cases h : y = x
    · subst y; exact smul_right_injective (M x) hn
    exact (hu y h).smul_bijective.1
  have div (y : X) : ∃ v : M y, s y • v = r y () := by
    by_cases h : y = x
    · subst y; exact ⟨m,he⟩
    exact (hu y h).smul_bijective.2 _
  choose t ht using div
  have reg : M.sheets.Global t := by
    apply Sheets.global_of_regAt
    intro y
    apply Sheets.regAt_reflect (b := (M.twist L).sheets) (f := fun y v => s y • v)
      (fun _ => (hs y).smul_twist) (Eventually.of_forall hi)
    exact (r.isGlobal.regAt y).congr (Eventually.of_forall fun z => (ht z).symm)
  exact ⟨Sheets.mkGlobal _ _ reg,hi x ((ht x).trans he.symm)⟩

private theorem section_mem {K : LineBundle R} (x : X) (t : (M.twist K).Sections) :
    t x () ∈ lineSpan M x := by
  let r : M.Raw := fun y => t y ()
  have hr : M.TwRegOn (K⁻¹)⁻¹ Set.univ r := by
    rw [inv_inv]; exact fun y _ => t.isGlobal.regAt y
  exact Submodule.subset_span ⟨⟨K⁻¹, ModSh.homOfLine r hr⟩,one_smul (R x) (r x)⟩

/-- A linear combination of line columns can be represented using one
finite sum of lines as source. -/
private theorem finite_source (x : X) {v : M x} (hv : v ∈ lineSpan M x) :
    ∃ (ι : Type) (_ : Finite ι) (K : ι → LineBundle R)
      (b : (ModSh.pi fun i => (K i).toMod).Hom M), v ∈ LinearMap.range (b x) := by
  classical
  obtain ⟨J,hJ,hv⟩ := Submodule.mem_span_finite_of_mem_span hv
  choose w hw using fun j : J => hJ j.property
  let P (j : J) := (w j).1.toMod
  let f (j : J) : (P j).Hom M := (w j).2
  refine ⟨J,inferInstance,fun j => (w j).1,ModSh.Hom.lsum f,Submodule.span_le.mpr ?_ hv⟩
  intro z hz
  let j : J := ⟨z,hz⟩
  refine ⟨ModSh.single P j x (1 : R x),?_⟩
  exact (congrArg (fun a => a.stalk x (1 : R x)) (ModSh.Hom.lsum_single f j)).trans (hw j)

end Division

section Saturation
variable {Y : SchFT ℂ} [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
  {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

/-- On a projective curve the analytic line span is already saturated in
every stalk, even when there are not enough columns to span generically.
The only vanishing used is for a twist of a finite **sum of lines**. -/
theorem lineSpan_saturated (dim : topologicalKrullDim Y.X = 1) (hF : F.VB)
    (x : Y.ratPt) {a : HolSheaf Y.ratPt x} (ha : a ≠ 0) {m : F x}
    (hm : a • m ∈ lineSpan F x) : m ∈ lineSpan F x := by
  have := IsProjective.isProper Y.π
  have : ∀ y, IsDomain (HolSheaf Y.ratPt y) := fun y => inferInstanceAs (IsDomain (HolOs y))
  by_cases hau : IsUnit a
  · obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hau
    have he := (lineSpan F x).smul_mem b hm
    rwa [← mul_smul, mul_comm, hb, one_smul] at he
  have ed : Y.π.rdim x.val.support = 1 := by
    exact_mod_cast (Y.π.rdim_eq_dim x.val.support).trans dim
  have hd : HasDim x 1 := ed ▸ Y.π.hasDim_an x
  let u : HolOs x := a
  have he : HolSheaf.germ u.rep x = a := u.holGerm_rep
  obtain ⟨L,s,hs,es,off⟩ := point_line x _ (HolSheaf.regAt_germ u.holAt_rep)
    (by rw [he]; exact hau) (punctured_units hd u ha)
  have sa : s x = a := es.trans he
  have hn : s x ≠ 0 := sa ▸ ha
  have hu (y) (hy : y ≠ x) : IsUnit (s y) := (off y hy).symm ▸ isUnit_one
  obtain ⟨ι,hi,K,b,v,hv⟩ := finite_source x hm
  let P := ModSh.pi fun i => (K i).toMod
  let A : Realization P := Realization.sum fun i => holLine (K i)
  obtain ⟨T,_,_,hH⟩ := VBAlgebraize.common_twist A A
  have hp : P.VB := ModSh.VB.pi fun i => (K i).vb
  obtain ⟨r,z,hz⟩ := lift_mod x (hp.twist T) hH hs hn hu v
  have heq : s x • (m - b x z) = b x (r x ()) := by
    rw [smul_sub, ← map_smul, hz, map_sub, hv, sa, sub_sub_cancel]
  obtain ⟨t,ht⟩ := divide_at x (hF.twist T) hs hn hu
    (((b.twist T).twist L).sections r) (m - b x z) heq
  have hsub : m - b x z ∈ lineSpan F x := ht ▸ section_mem (M := F) (K := T) x t
  have him : lineSpan P x ≤ (lineSpan F x).comap (b x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    exact Submodule.subset_span ⟨⟨c.1,b.comp c.2⟩,rfl⟩
  have hz' : b x z ∈ lineSpan F x := him (by
    rw [VBAlgebraize.analytic_span A.vb.fp A.bc]; exact Submodule.mem_top)
  exact (sub_add_cancel m (b x z)) ▸ (lineSpan F x).add_mem hsub hz'

end Saturation

section Propagation

/-- A nonzero germ of a bundle section stays a nonzero *germ*. It need
not have nonzero residue. Test it by one locally extended functional. -/
private theorem nonzero_near [Plots X] {G : ModSh.{0,0,0} (HolSheaf X)}
    (hG : G.VB) {x : X} (hd : HasDim x 1) {t : G.Raw} (ht : G.RegAt x t)
    (hne : t x ≠ 0) : ∀ᶠ y in 𝓝 x, t y ≠ 0 := by
  have := (hG x).free
  have := (hG x).finite
  let e := Module.finBasis (HolSheaf X x) (G x)
  obtain ⟨i,hi⟩ : ∃ i, e.coord i (t x) ≠ 0 := by
    by_contra! h
    apply hne
    refine e.ext_elem_iff.mpr fun i => ?_
    rw [map_zero]; exact h i
  obtain ⟨g,hg,eg⟩ := (hG.fp x).exists_homRegAt (N := (HolSheaf X).self) (e.coord i)
  let u : HolOs x := g x (t x)
  have hu : u ≠ 0 := by unfold u; rw [eg]; exact hi
  have reg : (HolSheaf X).RegAt x (fun y => g y (t y)) := hg.self_of_nhds ht
  have he := reg.eventuallyEq (HolSheaf.regAt_germ u.holAt_rep) u.holGerm_rep.symm
  filter_upwards [he, punctured_units hd u hu] with y hy hunit
  by_cases h : y = x
  · subst y; exact hne
  intro hz
  apply (hunit h).ne_zero
  exact hy.symm.trans ((congrArg (g y) hz).trans (map_zero _))

/-- The determinant here is a raw family of germs. Multiplying by local
frames makes it regular and leaves its zero-germ locus unchanged. -/
private theorem wedge_near [Plots X] {G : ModSh.{0,0,0} (HolSheaf X)}
    (hG : G.VB) {n : ℕ} (w : Fin n → Column G) {x : X} (hd : HasDim x 1) :
    let D := fun y => Wedge.wedge (HolSheaf X y) n (fun i => value y (w i))
    ∀ᶠ y in 𝓝 x, D y = 0 ↔ D x = 0 := by
  intro D
  choose u hu using fun i => (w i).1.exists_frame x
  let t : (G.exterior n).Raw := fun y => Wedge.wedge (HolSheaf X y) n
    (fun i => (w i).2 y ((u i).val y))
  have ht : (G.exterior n).RegAt x t := G.regAt_wedge (n := n) (fun i => (w i).2.regAt (hu i))
  have e (y : X) : t y = 0 ↔ D y = 0 := by
    have hu' : IsUnit (∏ i, (u i).val y) := by
      simpa only [Units.coe_prod, Finset.prod_apply] using LineBundle.isUnit_apply (∏ i, u i) y
    have et : t y = (∏ i, (u i).val y) • D y := by
      simp only [t, D, value, ← ModSh.lineCoeff_apply, AlternatingMap.map_smul_univ,
        one_smul]
    rw [et]
    refine ⟨fun hz => hu'.smul_bijective.1 (hz.trans (smul_zero _).symm), ?_⟩
    exact fun hz => by rw [hz, smul_zero]
  by_cases h : t x = 0
  · filter_upwards [ht.eventuallyEq ((G.exterior n).regAt_zero x) h] with y hy
    exact iff_of_true ((e y).mp hy) ((e x).mp h)
  filter_upwards [nonzero_near (hG.exterior n) hd ht h] with y hy
  exact iff_of_false (mt (e y).mpr hy) (mt (e x).mpr h)

/-- Cramer's rule gives a denominator for *any* germ. -/
private theorem det_mem {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    {n : ℕ} (e : Module.Basis (Fin n) A V) (w : Fin n → V) (m : V) :
    e.det w • m ∈ Submodule.span A (Set.range w) := by
  apply (Submodule.mem_span_range_iff_exists_fun A).mpr
  refine ⟨(e.toMatrix w).cramer (e.equivFun m),?_⟩
  apply e.equivFun.injective
  ext j
  have h := congrFun (Matrix.mulVec_cramer (e.toMatrix w) (e.equivFun m)) j
  rw [map_sum,map_smul]
  simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,Module.Basis.toMatrix_apply,
    Module.Basis.equivFun_apply] at h
  simp only [map_smul,Pi.smul_apply,Finset.sum_apply,Module.Basis.equivFun_apply,
    Module.Basis.det_apply]
  exact (Finset.sum_congr rfl fun _ _ => mul_comm ..).trans h

end Propagation

section Frame
variable {Y : SchFT ℂ} [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
  {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

/-- It suffices to exhibit a single maximal minor which is a nonzero
*germ at one point*. Its residue may be zero there and it may degenerate
at other points. No finiteness or vanishing hypothesis on `H¹(F)`. -/
theorem curve_lineSpan_of_minor (dim : topologicalKrullDim Y.X = 1) (hF : F.VB)
    {n : ℕ} (w : Fin n → Column F) (p : Y.ratPt)
    (hr : Module.finrank (HolSheaf Y.ratPt p) (F p) = n)
    (hn : Wedge.wedge (HolSheaf Y.ratPt p) n (fun i => value p (w i)) ≠ 0)
    (x : Y.ratPt) : lineSpan F x = ⊤ := by
  have : PreconnectedSpace Y.ratPt := (Y.preconnected_complex_pt_iff cxPt).mpr inferInstance
  let ρ (y : Y.ratPt) := Module.finrank (HolSheaf Y.ratPt y) (F y)
  have hloc : IsLocallyConstant ρ := by
    apply VBAlgebraize.rank_locally_constant (F := F)
    intro y
    have := (hF y).free
    have := (hF y).finite
    exact (hF.fp y).freeAt (Module.finBasis (HolSheaf Y.ratPt y) (F y))
  let D (y : Y.ratPt) := Wedge.wedge (HolSheaf Y.ratPt y) n (fun i => value y (w i))
  have hd : IsLocallyConstant (fun y => D y = 0) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    have ed : Y.π.rdim y.val.support = 1 := by
      exact_mod_cast (Y.π.rdim_eq_dim y.val.support).trans dim
    have hdy : HasDim y 1 := ed ▸ Y.π.hasDim_an y
    filter_upwards [wedge_near hF w hdy] with z hz using propext hz
  have hdx : D x ≠ 0 := fun h => hn ((hd.apply_eq_of_preconnectedSpace x p).mp h)
  have := (hF x).free
  have := (hF x).finite
  let e := Module.finBasisOfFinrankEq (HolSheaf Y.ratPt x) (F x)
    ((hloc.apply_eq_of_preconnectedSpace x p).trans hr)
  let v : Fin n → F x := fun i => value x (w i)
  have hdet : e.det v ≠ 0 := by
    rw [← Wedge.volume_wedge]
    exact fun h => hdx ((Wedge.volume e).injective (h.trans (map_zero _).symm))
  apply top_unique
  intro m _
  apply lineSpan_saturated dim hF x hdet
  refine Submodule.span_mono ?_ (det_mem e v m)
  rintro _ ⟨i,rfl⟩
  exact ⟨w i,rfl⟩

end Frame

section Meromorphic

/-- A meromorphic section specified without a divisor or a line bundle.
The value assigned right at a pole is irrelevant: the equation is on a
punctured neighbourhood and the denominator is a nonzero **germ**. -/
def LocallyFractional (M : ModSh.{0,0,0} R) (v : M.Raw) : Prop :=
  ∀ x : X, ∃ (a : R.Raw) (t : M.Raw), R.RegAt x a ∧ a x ≠ 0 ∧ M.RegAt x t ∧
    ∀ᶠ y in 𝓝 x, y ≠ x → a y • v y = t y

/-- Clear poles locally, and glue the reciprocal frames. At a regular
point use denominator one, so the column has exactly the original value. -/
private theorem clear_poles [T1Space X] {v : M.Raw} (hv : LocallyFractional M v)
    (hiso : ∀ (x : X) (a : R.Raw), R.RegAt x a → a x ≠ 0 →
      ∀ᶠ y in 𝓝 x, y ≠ x → IsUnit (a y)) :
    ∃ c : Column M, ∀ x, M.RegAt x v → value x c = v x := by
  classical
  have local_data (x : X) : ∃ (a : R.Raw) (t : M.Raw),
      R.RegAt x a ∧ M.RegAt x t ∧ (M.RegAt x v → a = 1 ∧ t = v) ∧
      ∀ᶠ y in 𝓝 x, y ≠ x → IsUnit (a y) ∧ a y • v y = t y := by
    by_cases h : M.RegAt x v
    · exact ⟨1,v,R.regAt_one _,h,fun _ => ⟨rfl,rfl⟩,
        Eventually.of_forall fun y _ => ⟨isUnit_one,one_smul (R y) (v y)⟩⟩
    obtain ⟨a,t,ha,hn,ht,he⟩ := hv x
    refine ⟨a,t,ha,ht,fun h' => (h h').elim,?_⟩
    filter_upwards [he,hiso x a ha hn] with y hy hu hne using ⟨hu hne,hy hne⟩
  choose a t ha ht hreg he using local_data
  have patch (x : X) : ∀ᶠ y in 𝓝 x, R.RegAt y (a x) ∧
      (y ≠ x → IsUnit (a x y) ∧ M.RegAt y v) := by
    filter_upwards [(ha x).eventually,(ht x).eventually,he x,(he x).eventually_nhds]
      with y hy hr hy' hloc
    refine ⟨hy, fun hne => ⟨(hy' hne).1,?_⟩⟩
    have hs : M.RegAt y (a x • v) := by
      apply hr.congr
      filter_upwards [hloc,isClosed_singleton.isOpen_compl.mem_nhds
        (show y ∈ ({x} : Set X)ᶜ from hne)] with z hz hz' using (hz hz').2.symm
    exact hs.of_smul hy (hy' hne).1
  choose U hU hopen hmem using fun x => mem_nhds_iff.mp (patch x)
  let u (x : X) : R.Rawˣ := (LineBundle.unitize (a x))⁻¹
  have good {x y : X} (hy : y ∈ U x) (hr : M.RegAt y v) : R.RegAt y (u x).val := by
    have hun : IsUnit (a x y) := by
      by_cases h : y = x
      · subst y; rw [(hreg x hr).1]; exact isUnit_one
      exact ((hU x hy).2 h).1
    have h : (1 : LineBundle R).RegAt y (a x) := (hU x hy).1
    exact (show R.RegAt y (LineBundle.unitize (a x)).val from h.unitize hun).units_inv
  let A : LineBundle.Atlas R := {
    Frame := fun y f => ∃ x, y ∈ U x ∧ f = u x
    eventually := by
      rintro y _ ⟨x,hx,rfl⟩
      filter_upwards [(hopen x).mem_nhds hx] with z hz using ⟨x,hz,rfl⟩
    cover := fun y => ⟨u y,y,hmem y,rfl⟩
    compat := by
      rintro y _ _ ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩
      by_cases h : x = z
      · subst z; rw [Units.inv_mul]; exact R.regAt_one y
      have hr : M.RegAt y v := by
        by_cases hy : y = x
        · subst y; exact ((hU z hz).2 h).2
        exact ((hU x hx).2 hy).2
      exact (good hx hr).units_inv.mul (good hz hr) }
  let r : M.Raw := fun y => (u y).val y • t y y
  have cancel (y : X) : ((u y)⁻¹).val y • r y = t y y := by
    unfold r
    rw [← mul_smul, ← Pi.mul_apply, Units.inv_mul, Pi.one_apply, one_smul]
  have eq (y : X) (hy : M.RegAt y v) : r y = v y := by
    have e := cancel y
    rw [show (u y)⁻¹ = _ from inv_inv (LineBundle.unitize (a y)),(hreg y hy).1,
      (hreg y hy).2,LineBundle.unitize_apply (show IsUnit ((1 : R.Raw) y) from isUnit_one),
      Pi.one_apply,one_smul] at e
    exact e
  have hr : M.TwRegOn (A.line⁻¹)⁻¹ Set.univ r := by
    rw [inv_inv]
    intro x _
    have hf : A.line.RegAt x (u x).val := A.regAt_line ⟨x,hmem x,rfl⟩
    apply hf.tw_iff.mpr
    refine (ht x).congr ?_
    filter_upwards [he x,patch x] with y hy hp
    rw [Pi.smul_apply']
    by_cases h : y = x
    · subst y; exact (cancel x).symm
    rw [eq y ((hp.2 h).2),show (u x)⁻¹ = _ from inv_inv (LineBundle.unitize (a x)),
      LineBundle.unitize_apply (hy h).1]
    exact (hy h).2.symm
  exact ⟨⟨A.line⁻¹,ModSh.homOfLine r hr⟩,fun y hy => (one_smul (R y) (r y)).trans (eq y hy)⟩

end Meromorphic

section MeromorphicFrame
variable {Y : SchFT ℂ} [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
  {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

/-- On a curve every locally fractional family gives an honest global
line column agreeing with the original section wherever it is regular. -/
theorem column_of_fractional (dim : topologicalKrullDim Y.X = 1)
    {v : F.Raw} (hv : LocallyFractional F v) :
    ∃ c : Column F, ∀ x, F.RegAt x v → value x c = v x := by
  have := IsProjective.isProper Y.π
  apply clear_poles hv
  intro x a ha hn
  have ed : Y.π.rdim x.val.support = 1 := by
    exact_mod_cast (Y.π.rdim_eq_dim x.val.support).trans dim
  have hd : HasDim x 1 := ed ▸ Y.π.hasDim_an x
  let u : HolOs x := a x
  have he := ha.eventuallyEq (HolSheaf.regAt_germ u.holAt_rep) u.holGerm_rep.symm
  filter_upwards [he,punctured_units hd u hn] with y hy hu hne
  rw [hy]; exact hu hne

/-- A generically independent meromorphic family suffices. The given
sections need not generate the stalk at `p`, even modulo its maximal ideal.
There is no prescribed divisor and no uniform bound on pole orders. -/
theorem curve_lineSpan_of_meromorphic (dim : topologicalKrullDim Y.X = 1) (hF : F.VB)
    {n : ℕ} (v : Fin n → F.Raw) (hv : ∀ i, LocallyFractional F (v i))
    (p : Y.ratPt) (hp : ∀ i, F.RegAt p (v i))
    (hr : Module.finrank (HolSheaf Y.ratPt p) (F p) = n)
    (hn : Wedge.wedge (HolSheaf Y.ratPt p) n (fun i => v i p) ≠ 0)
    (x : Y.ratPt) : lineSpan F x = ⊤ := by
  choose w hw using fun i => column_of_fractional dim (hv i)
  refine curve_lineSpan_of_minor dim hF w p hr ?_ x
  have ee : (fun i => value p (w i)) = (fun i => v i p) := funext fun i => hw i p (hp i)
  rw [ee]; exact hn

end MeromorphicFrame

section Primitive

/-- Divide a nonzero vector by the generator of its order ideal. The
functional attaining that generator splits the resulting line. -/
private theorem primitive {A V : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [AddCommGroup V] [Module A V] [Module.Free A V] [Module.Finite A V]
    (v : V) (hn : v ≠ 0) :
    ∃ (a : A) (u : V) (g : V →ₗ[A] A), a ≠ 0 ∧ a • u = v ∧ g u = 1 := by
  let ev : (V →ₗ[A] A) →ₗ[A] A := LinearMap.applyₗ v
  let I : Ideal A := LinearMap.range ev
  let a := Submodule.IsPrincipal.generator I
  obtain ⟨g,hg⟩ := Submodule.IsPrincipal.generator_mem I
  change g v = a at hg
  let b := Module.finBasis A V
  choose r hr using fun i => (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp
    (show (b.coord i) v ∈ I from ⟨b.coord i,rfl⟩)
  let u := b.equivFun.symm r
  have hu : a • u = v := by
    apply b.equivFun.injective
    ext i
    rw [map_smul,Pi.smul_apply,show b.equivFun u = r from b.equivFun.apply_symm_apply r]
    exact (mul_comm a (r i)).trans (hr i).symm
  have ha : a ≠ 0 := by rintro e; rw [e,zero_smul] at hu; exact hn hu.symm
  refine ⟨a,u,g,ha,hu,mul_left_cancel₀ ha ?_⟩
  rw [mul_one,← smul_eq_mul,← map_smul,hu,hg]

/-- Glue the primitive generators. A local frame is exactly a unit
multiple of the chosen family which is regular as a section of `M`. -/
private theorem primitive_column (hM : M.VB) (u : M.Raw)
    (g : ∀ x, M x →ₗ[R x] R x) (hg : ∀ x, g x (u x) = 1)
    (hc : ∀ x, ∃ f : R.Rawˣ, M.RegAt x (f.val • u)) :
    ∃ c : Column M, ∀ x, value x c = u x := by
  let A : LineBundle.Atlas R := {
    Frame := fun x f => M.RegAt x (f.val • u)
    eventually := fun h => h.eventually
    cover := hc
    compat := by
      intro x f w hf hw
      obtain ⟨l,hl,el⟩ := (hM.fp x).exists_homRegAt (N := R.self) (g x)
      let t : R.Raw := fun y => l y ((f.val • u) y)
      have ht : R.RegAt x t := hl.regAt hf
      have hu : IsUnit (t x) := by
        simp only [t,Pi.smul_apply',el,map_smul,hg,smul_eq_mul,mul_one]
        exact LineBundle.isUnit_apply f x
      apply Sheets.RegAt.of_smul _ ht hu
      refine (show R.RegAt x (fun y => l y ((w.val • u) y)) from hl.regAt hw).congr ?_
      filter_upwards with y
      simp only [t,Pi.smul_apply',map_smul,Pi.mul_apply,smul_eq_mul]
      have he : f.val y * (f⁻¹).val y = 1 := by rw [← Pi.mul_apply, Units.mul_inv, Pi.one_apply]
      change w.val y * l y (u y) = f.val y * l y (u y) * ((f⁻¹).val y * w.val y)
      rw [mul_mul_mul_comm,he,one_mul,mul_comm] }
  have hr : M.TwRegOn A.line⁻¹ Set.univ u := by
    intro x _
    obtain ⟨f,hf⟩ := hc x
    have h : A.line.RegAt x f.val := A.regAt_line hf
    apply h.inv.tw_iff.mpr
    rw [inv_inv]; exact hf
  exact ⟨⟨A.line,ModSh.homOfLine u hr⟩,fun y => one_smul (R y) (u y)⟩

private theorem parallel {A V : Type} [CommRing A] [IsDomain A]
    [AddCommGroup V] [Module A V] [Module.Free A V]
    {u v : V} {a b : A} (ha : a ≠ 0) (he : a • v = b • u)
    {g : V →ₗ[A] A} (hg : g u = 1) : g v • u = v := by
  have h := congrArg g he
  rw [map_smul,map_smul,hg, smul_eq_mul, smul_eq_mul, mul_one] at h
  apply smul_right_injective V ha
  change a • (g v • u) = a • v
  rw [← mul_smul,h,he]

variable [Plots X] {G : ModSh.{0,0,0} (HolSheaf X)}

/-- The zero-*germ* locus of a line column is both open and closed. -/
private theorem nonzero_column [PreconnectedSpace X] (hd : ∀ x : X, HasDim x 1)
    (hG : G.VB) (c : Column G) (p : X) (hn : value p c ≠ 0) : ∀ x, value x c ≠ 0 := by
  have hc : IsLocallyConstant (fun y => value y c = 0) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨f,hf⟩ := c.1.exists_frame x
    let t := c.2.rawMap f.val
    have ht : G.RegAt x t := c.2.regAt hf
    have e (y : X) : t y = 0 ↔ value y c = 0 := by
      change c.2 y (f.val y) = 0 ↔ _
      rw [← ModSh.lineCoeff_apply]
      exact ⟨fun h => (LineBundle.isUnit_apply f y).smul_bijective.1
        (h.trans (smul_zero _).symm),fun h => by change ModSh.lineCoeff c.2 y = 0 at h; rw [h,smul_zero]⟩
    by_cases h : t x = 0
    · filter_upwards [ht.eventuallyEq (G.regAt_zero x) h] with y hy
      exact propext (iff_of_true ((e y).mp hy) ((e x).mp h))
    filter_upwards [nonzero_near hG (hd x) ht h] with y hy
    exact propext (iff_of_false (mt (e y).mpr hy) (mt (e x).mpr h))
  exact fun x he => hn ((hc.apply_eq_of_preconnectedSpace x p).mp he)

/-- Remove all zero divisors of one column. The hypotheses concern only
one nonzero germ, while the output has a retraction at **every** stalk. -/
theorem primitive_of_column [PreconnectedSpace X] [T1Space X]
    (hd : ∀ x : X, HasDim x 1) (hG : G.VB) (c : Column G) (p : X) (hn : value p c ≠ 0) :
    ∃ d : Column G, ∀ y, ∃ (g : G y →ₗ[HolSheaf X y] HolSheaf X y) (a : HolSheaf X y),
      g (value y d) = 1 ∧ a ≠ 0 ∧ a • value y d = value y c := by
  have : ∀ y, IsDomain (HolSheaf X y) := fun y => (hd y).isDomain_holOs
  have hp (y : X) : IsPrincipalIdealRing (HolSheaf X y) := by
    obtain ⟨f,hf,_⟩ := coordinate (hd y)
    exact IsPrincipalIdealRing.of_surjective (HolOs.pull f hf.holAt).toAlgHom hf.bijective_pull.2
  have hc := nonzero_column hd hG c p hn
  have : ∀ y, Module.Free (HolSheaf X y) (G y) := fun y => (hG y).free
  have : ∀ y, Module.Finite (HolSheaf X y) (G y) := fun y => (hG y).finite
  choose a u g ha hu hg using fun y => primitive (A := HolSheaf X y) (value y c) (hc y)
  have cover (x : X) : ∃ f : (HolSheaf X).Rawˣ, G.RegAt x (f.val • u) := by
    obtain ⟨t,ht,et⟩ := G.exists_regAt (u x)
    obtain ⟨s,hs,es⟩ := c.1.toMod.exists_regAt (1 : HolSheaf X x)
    obtain ⟨b,hb,eb⟩ := (HolSheaf X).exists_regAt (a x)
    have he : (b • t) x = c.2.rawMap s x := by
      rw [Pi.smul_apply',eb,et,hu]; change value x c = c.2 x (s x); rw [es]; rfl
    have nz : c.2.rawMap s x ≠ 0 := by
      change c.2 x (s x) ≠ 0; rw [es]; exact hc x
    obtain ⟨l,hl,el⟩ := (hG.fp x).exists_homRegAt (N := (HolSheaf X).self) (g x)
    have hl' : (HolSheaf X).RegAt x (fun y => l y (t y)) := hl.regAt ht
    have he' := hl'.eventually_isUnit (by rw [et,el,hg]; exact isUnit_one)
    refine ⟨LineBundle.unitize (fun y => g y (t y)),ht.congr ?_⟩
    filter_upwards [(hb.smul ht).eventuallyEq (c.2.regAt hs) he,
      nonzero_near hG (hd x) (c.2.regAt hs) nz,he'] with y ey hy hunit
    have hby : b y ≠ 0 := by
      intro h; apply hy; rw [← ey, Pi.smul_apply', h,zero_smul]
    change b y • t y = c.2 y (s y) at ey
    rw [← ModSh.lineCoeff_apply] at ey
    let sy : HolSheaf X y := s y
    have ev : b y • t y = (sy * a y) • u y := by
      rw [mul_smul,hu]; exact ey
    have ef := parallel hby ev (hg y)
    have hu' : IsUnit (g y (t y)) := by
      have hh : IsUnit (l y (g y (t y) • u y)) := ef.symm ▸ hunit
      rw [map_smul,smul_eq_mul] at hh
      obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp hh
      exact isUnit_iff_exists_inv.mpr ⟨_,(mul_assoc _ _ _).symm.trans hr⟩
    rw [Pi.smul_apply',LineBundle.unitize_apply (f := fun z => g z (t z)) (i := y) hu',ef]
  obtain ⟨d,hd'⟩ := primitive_column hG u g hg cover
  exact ⟨d,fun y => ⟨g y,a y,by rw [hd',hg],ha y,by rw [hd',hu]⟩⟩

end Primitive

section RankReduction
open VBAlgebraize GradedFrame BlockRead
variable {Y : SchFT ℂ} [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
  {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
local notation "𝓐" => HolSheaf Y.ratPt

/-- A single meromorphic section, nonzero as a germ somewhere, produces
an analytic line subbundle with the literal locally free cokernel. -/
theorem line_subbundle_of_meromorphic (dim : topologicalKrullDim Y.X = 1)
    {n : ℕ} (hF : F.VBOfRank (1+n)) {v : F.Raw} (hv : LocallyFractional F v)
    (p : Y.ratPt) (hp : F.RegAt p v) (hn : v p ≠ 0) :
    ∃ (L : HolLine Y.ratPt) (f : L.toMod.Hom F),
      (∀ y, Injective (f y)) ∧ f.range.quotient.VBOfRank n := by
  have := IsProjective.isProper Y.π
  have : PreconnectedSpace Y.ratPt := (Y.preconnected_complex_pt_iff cxPt).mpr inferInstance
  have hd (x : Y.ratPt) : HasDim x 1 := by
    have ed : Y.π.rdim x.val.support = 1 := by
      exact_mod_cast (Y.π.rdim_eq_dim x.val.support).trans dim
    exact ed ▸ Y.π.hasDim_an x
  obtain ⟨c,hc⟩ := column_of_fractional dim hv
  obtain ⟨d,hd'⟩ := primitive_of_column hd hF.vb c p (by rw [hc p hp]; exact hn)
  refine ⟨d.1,d.2,?_,?_⟩
  · intro y
    obtain ⟨g,_,hg,_⟩ := hd' y
    have he (z : 𝓐 y) : g (d.2 y z) = z := by
      rw [← ModSh.lineCoeff_apply,map_smul,
        show g (ModSh.lineCoeff d.2 y) = 1 from hg,smul_eq_mul,mul_one]
    exact (show LeftInverse g (d.2 y) from he).injective
  intro y
  obtain ⟨g,_,hg,_⟩ := hd' y
  let l : F y →ₛₗ[fibreEval y] ℂ := {
    toFun := fun z => fibreEval y (g z)
    map_add' := by intro a b; rw [map_add,map_add]
    map_smul' := by intro a b; rw [map_smul,smul_eq_mul,map_mul]; rfl }
  let e : Fin 1 → d.1.toMod y := fun _ => (1 : 𝓐 y)
  have gen : Submodule.span (𝓐 y) (Set.range e) = ⊤ := by
    apply top_unique
    intro z _
    have h : e 0 ∈ Submodule.span (𝓐 y) (Set.range e) := Submodule.subset_span ⟨0,rfl⟩
    let r : 𝓐 y := z
    have hr := (Submodule.span (𝓐 y) (Set.range e)).smul_mem r h
    change r * 1 ∈ Submodule.span (𝓐 y) (Set.range e) at hr
    rw [mul_one] at hr; exact hr
  have li : LinearIndependent ℂ (fun i => l (d.2 y (e i))) := by
    apply linearIndependent_unique_iff.mpr
    change fibreEval y (g (value y d)) ≠ 0
    rw [hg,map_one]; exact one_ne_zero
  obtain ⟨A,hy,_⟩ := exists_of_fibre d.2 (d.1.vb.ft y) (hF y) e gen l li
  exact A.freeAt hy

/-- A minimal obstruction test on the original bundle. No meromorphic
frame, simultaneous independence or lifting of sections of the quotients
is required. There is no condition on line or zero quotients. -/
theorem curve_lineSpan_of_section_on_quotients (dim : topologicalKrullDim Y.X = 1)
    (hF : F.VB)
    (hs : ∀ (Q : ModSh.{0,0,0} 𝓐) (q : F.Hom Q), (∀ y, Surjective (q y)) → Q.VB →
      (∃ y, 2 ≤ Module.finrank (𝓐 y) (Q y)) →
      ∃ (v : Q.Raw) (p : Y.ratPt), LocallyFractional Q v ∧ Q.RegAt p v ∧ v p ≠ 0)
    (x : Y.ratPt) : lineSpan F x = ⊤ := by
  have := IsProjective.isProper Y.π
  have : PreconnectedSpace Y.ratPt := (Y.preconnected_complex_pt_iff cxPt).mpr inferInstance
  have build (n : ℕ) (Q : ModSh.{0,0,0} 𝓐) (q : F.Hom Q) (hq : ∀ y, Surjective (q y))
      (hQ : Q.VBOfRank n) : Built Q := by
    induction n generalizing Q with
    | zero => exact Built.of_small (ρ := fun _ => 0) hQ ⟨x,by decide⟩
    | succ n ih =>
      by_cases h : n + 1 ≤ 1
      · exact Built.of_small (ρ := fun _ => n+1) hQ ⟨x,h⟩
      obtain ⟨v,p,hv,hp,hn⟩ := hs Q q hq hQ.vb ⟨x,by rw [hQ.finrank]; omega⟩
      have he : Q.VBOfRank (1+n) := Nat.add_comm n 1 ▸ hQ
      obtain ⟨L,f,hi,hc⟩ := line_subbundle_of_meromorphic dim he hv p hp hn
      have se : ModSh.ShortExact f f.range.mkQ := ⟨hi,
        fun y => LinearMap.exact_map_mkQ_range (f y), f.range.mkQ_surjective⟩
      exact Built.extension se hQ.vb (Built.line L) (ih _ (f.range.mkQ.comp q)
        (fun y => (f.range.mkQ_surjective y).comp (hq y)) hc)
  let ρ (y : Y.ratPt) := Module.finrank (𝓐 y) (F y)
  have hf (y : Y.ratPt) : F.FreeAt y (Fin (ρ y)) := by
    have := (hF y).free
    have := (hF y).finite
    exact (hF.fp y).freeAt (Module.finBasis (𝓐 y) (F y))
  have hv : F.VBOfRank (ρ x) := ModSh.vbOfRank_iff_vb_finrank.mpr
    ⟨hF,fun y => (rank_locally_constant hf).apply_eq_of_preconnectedSpace y x⟩
  obtain ⟨A⟩ := (build _ F (ModSh.Hom.id F) (fun _ => surjective_id) hv).model
  exact analytic_span A.vb.fp A.bc x

end RankReduction
end VBLocalSpan
end Positive.Active.Deng.AlgebraicBlocks
