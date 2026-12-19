import ActiveNormal
import OAI.NumberTheory.Transcendence.Geo.Betti.Turn

/-!
# The meridian word of a projected arc

Compare actual circles in the punctured arc with the product of normal axes
in the fundamental groupoid. The comparison is made before choosing a
representation. A single path from its base point then suffices to test `Clean`.
The winding equivalence on the complex units upgrades the single-circle test
to triviality of the pullback on the full punctured disc fundamental group.
-/

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData
open Q478.Cover Q478.Cover.BoundaryInertia

namespace Positive.Active
open TransverseOrders OrderComparison PathGeneration.LocalSystem
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] {n : ℕ} {R s t : ℝ}

section Topology
open scoped unitInterval
variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A] {x y z o : X}

/-- The two local loops agree after transport along a path between their bases. -/
def LoopTransport (a : FundamentalGroup X x) (b : FundamentalGroup X y) : Prop :=
  ∃ w : Path x y, a.toPath.trans (.mk w) = (Path.Homotopic.Quotient.mk w).trans b.toPath

namespace LoopTransport
variable {a : FundamentalGroup X x} {b : FundamentalGroup X y} {c : FundamentalGroup X z}

protected theorem trans (h : LoopTransport a b) (k : LoopTransport b c) : LoopTransport a c := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p.trans q,?_⟩
  let P := Path.Homotopic.Quotient.mk p
  let Q := Path.Homotopic.Quotient.mk q
  change a.toPath.trans (P.trans Q) = (P.trans Q).trans c.toPath
  open Path.Homotopic.Quotient in
    rw [← trans_assoc, hp, trans_assoc, hq, trans_assoc]

theorem of_pointwise {p : Path x x} {q : Path y y} (h : ∀ u, p u = q u) :
    LoopTransport (FundamentalGroup.fromPath (.mk p)) (FundamentalGroup.fromPath (.mk q)) := by
  have he : x = y := by simpa using h 0
  subst y
  have he' : p = q := Path.ext (funext h)
  subst q
  refine ⟨Path.refl x,?_⟩
  open Path.Homotopic.Quotient in
    change (Path.Homotopic.Quotient.mk p).trans (.refl x) =
      (Path.Homotopic.Quotient.refl x).trans (.mk p)
    rw [trans_refl, refl_trans]

theorem of_homotopy {f g : C(A,X)} (h : f.Homotopic g) {u : A} (γ : Path u u) :
    LoopTransport (FundamentalGroup.fromPath (.mk (γ.map f.continuous)))
      (FundamentalGroup.fromPath (.mk (γ.map g.continuous))) := by
  obtain ⟨H⟩ := h
  exact ⟨H.evalAt u,Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H γ)⟩

/-- The same transport works for every multi-index of winding numbers. -/
theorem of_tori {f g : C(Fin n → Circle,X)} (h : f.Homotopic g) (k : Fin n → ℕ) :
    LoopTransport (word (axis f) k) (word (axis g) k) := by
  have he := of_homotopy h (loopPath (word (axisLoop turn) k))
  change LoopTransport (FundamentalGroup.map f 1 (loopClass _ (word (axisLoop turn) k)))
    (FundamentalGroup.map g 1 (loopClass _ (word (axisLoop turn) k))) at he
  simp only [map_word] at he
  exact he

/-- Paths from a common base point may be chosen independently. -/
theorem isConj (h : LoopTransport a b) (r : Path o x) (s : Path o y) :
    IsConj ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm a)
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath s).symm b) := by
  obtain ⟨p,hp⟩ := h
  let u := Path.Homotopic.Quotient.mk r
  let v := Path.Homotopic.Quotient.mk s
  let w := Path.Homotopic.Quotient.mk p
  refine isConj_iff.mpr ⟨FundamentalGroup.fromPath ((u.trans w).trans v.symm),?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  change (u.trans (a.toPath.trans u.symm)).trans ((u.trans w).trans v.symm) =
    ((u.trans w).trans v.symm).trans (v.trans (b.toPath.trans v.symm))
  open Path.Homotopic.Quotient in
    simp only [trans_assoc]
  open Path.Homotopic.Quotient in
    rw [← trans_assoc u.symm u, symm_trans, refl_trans, ← trans_assoc v.symm v,
      symm_trans, refl_trans, ← trans_assoc a.toPath w, hp, trans_assoc]

/-- Moving the radius through the punctured disc transports the loop, even
when the given parametrization is only continuous away from the origin. -/
theorem circles {l : ℂ → X} (hl : ContinuousOn l (punctured R))
    (hs : 0 < s) (hsR : s < R) (ht : 0 < t) (htR : t < R) :
    LoopTransport (FundamentalGroup.fromPath (.mk (transverseCircle hl hs hsR)))
      (FundamentalGroup.fromPath (.mk (transverseCircle hl ht htR))) := by
  have mem (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) R) (θ : Circle) : (u : ℂ) * θ ∈ punctured R :=
    ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.1.ne') θ.coe_ne_zero, by
      simpa [abs_of_pos hu.1] using hu.2⟩
  let f (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) R) : C(Circle,X) :=
    ⟨fun θ => l ((u : ℂ) * θ),hl.comp_continuous (f := fun θ : Circle => (u : ℂ) * θ)
      (by fun_prop) (mem u hu)⟩
  let v (q : I × Circle) := (1 - q.1.val) * s + q.1.val * t
  have hv (q : I × Circle) : v q ∈ Ioo (0 : ℝ) R :=
    (convex_Ioo (0 : ℝ) R) ⟨hs,hsR⟩ ⟨ht,htR⟩ (sub_nonneg.mpr q.1.property.2)
      q.1.property.1 (sub_add_cancel _ _)
  have H : (f s ⟨hs,hsR⟩).Homotopic (f t ⟨ht,htR⟩) := by
    let g := fun q : I × Circle => (v q : ℂ) * q.2
    have hg : Continuous g := by unfold g v; fun_prop
    exact ⟨⟨⟨l ∘ g,hl.comp_continuous hg fun q => mem _ (hv q) q.2⟩,
      fun θ => by simp [g,v,f],fun θ => by simp [g,v,f]⟩⟩
  exact (of_pointwise (p := transverseCircle hl hs hsR)
    (q := turn.map (f s ⟨hs,hsR⟩).continuous) (fun _ => rfl)).trans
    ((of_homotopy H turn).trans (of_pointwise (fun _ => rfl)))

/-- The analytic units contract on a common small circle. Radial transport
then compares any circle of the punctured disc to any torus of the slice. -/
theorem of_orders {ρ : ℝ} {l : ℂ → X} (hl : ContinuousOn l (punctured R))
    {χ : ℂ × (Fin n → ℂ) → X} (hc : ContinuousOn χ (domain n ρ))
    {φ : Fin n → ℂ → ℂ} (D : OrderDisc φ ρ)
    (hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ), l z = χ (z,fun i => φ i z))
    (hs : 0 < s) (hsR : s < R) {v : ℂ × (Fin n → ℂ)} (hv : v ∈ domain n ρ) :
    LoopTransport (FundamentalGroup.fromPath (.mk (transverseCircle hl hs hsR)))
      (word (axis (normalTorus hc hv)) (fun i => analyticOrderNatAt (φ i) 0)) := by
  obtain ⟨t,ht,ht',he⟩ := small_circle hp (lt_min (hs.trans hsR) D.pos)
  obtain ⟨htR,htD⟩ := lt_min_iff.mp ht'
  let f := D.family ht htD hc
  let u := D.base ht htD
  let d : C(Fin n → Circle,X) := f.comp ⟨fun θ => (u,θ),by fun_prop⟩
  have hd : d = normalTorus hc (D.base_mem ht htD) :=
    ContinuousMap.ext (congrFun (D.family_base ht htD hc))
  obtain ⟨p,hp',hw⟩ := D.meridian_class ht htD hc
  have h : LoopTransport (FundamentalGroup.fromPath (.mk (transverseCircle hl ht htR)))
      (word (axis d) (fun i => analyticOrderNatAt (φ i) 0)) := by
    change LoopTransport _ (word (meridians f u turn) _)
    rw [← hw]
    exact of_pointwise (fun i => (he i).trans (hp' i).symm)
  rw [hd] at h
  exact (circles hl hs hsR ht htR).trans
    (h.trans (of_tori (normalTorus_homotopic hc (D.base_mem ht htD) hv) _))

/-- Compare the original representation of a loop with the represented
word for an independently based torus. No reduction to a finite image. -/
theorem word_isConj {d : C(Fin n → Circle,X)} {k : Fin n → ℕ}
    (h : LoopTransport a (word (axis d) k)) (τ : FundamentalGroup X o →* G)
    (r : Path o x) (p : Path o (d 1)) :
    IsConj (τ ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm a))
      (word (fun i => τ (basedAxes d p i)) k) := by
  obtain ⟨g,hg⟩ := isConj_iff.mp (h.isConj r p)
  refine isConj_iff.mpr ⟨τ g,?_⟩
  rw [← map_inv, ← map_mul, ← map_mul, hg]
  let e := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.toMonoidHom
  change τ (e (word (axis d) k)) = _
  rw [map_word,map_word]
  rfl

theorem eq_one_iff_word {d : C(Fin n → Circle,X)} {k : Fin n → ℕ}
    (h : LoopTransport a (word (axis d) k)) (τ : FundamentalGroup X o →* G)
    (r : Path o x) (p : Path o (d 1)) :
    τ ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm a) = 1 ↔
      word (fun i => τ (basedAxes d p i)) k = 1 := by
  obtain ⟨g,hg⟩ := isConj_iff.mp (h.word_isConj τ r p)
  rw [← hg,conj_eq_one_iff]

end LoopTransport

namespace Disc

/-- The base point of the positive circle in the punctured parameter disc. -/
def point (hs : 0 < s) (hsR : s < R) : punctured R :=
  ⟨s,Complex.ofReal_ne_zero.mpr hs.ne',by simpa [abs_of_pos hs] using hsR⟩

def generator (hs : 0 < s) (hsR : s < R) : Path (point hs hsR) (point hs hsR) where
  toFun t := ⟨circle s t,circle_mem hs hsR t⟩
  continuous_toFun := (circle s).continuous.subtype_mk _
  source' := Subtype.ext (circle s).source
  target' := Subtype.ext (circle s).target

/-- Radial rescaling from the punctured disc to the complex units. -/
private def expand (R : ℝ) : C(↥(punctured R),ℂˣ) where
  toFun z := Units.mk0 (z.val / (↑(R - ‖z.val‖) : ℂ))
    (div_ne_zero z.property.1 (Complex.ofReal_ne_zero.mpr (sub_pos.mpr z.property.2).ne'))
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    continuous_subtype_val.div (by fun_prop) fun z =>
      Complex.ofReal_ne_zero.mpr (sub_pos.mpr z.property.2).ne'

private def shrink (hR : 0 < R) : C(ℂˣ,↥(punctured R)) where
  toFun z := ⟨(R : ℂ) * (z : ℂ) / (↑(1 + ‖(z : ℂ)‖) : ℂ),by
    have h : 0 < 1 + ‖(z : ℂ)‖ := by positivity
    refine ⟨div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') z.ne_zero)
      (Complex.ofReal_ne_zero.mpr h.ne'),?_⟩
    rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos hR,abs_of_pos h,div_lt_iff₀ h]
    linarith⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul Units.continuous_val).div (by fun_prop) fun z =>
      Complex.ofReal_ne_zero.mpr (by positivity)

private theorem shrink_expand (hR : 0 < R) : Function.LeftInverse (shrink hR) (expand R) := by
  intro z
  have h := sub_pos.mpr z.property.2
  apply Subtype.ext
  change (R : ℂ) * (z.val / (↑(R - ‖z.val‖) : ℂ)) /
    (↑(1 + ‖z.val / (↑(R - ‖z.val‖) : ℂ)‖) : ℂ) = z.val
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,
    show 1 + ‖z.val‖ / (R - ‖z.val‖) = R / (R - ‖z.val‖) by field_simp; ring,
    Complex.ofReal_div]
  have h₀ := Complex.ofReal_ne_zero.mpr hR.ne'
  have h₁ := Complex.ofReal_ne_zero.mpr h.ne'
  field_simp

private theorem map_injective {f : C(X,A)} {g : C(A,X)} (h : Function.LeftInverse g f) :
    Function.Injective (FundamentalGroup.map f x) := by
  have repr (a : FundamentalGroup X x) : ∃ p : Path x x, FundamentalGroup.fromPath (.mk p) = a :=
    Quotient.exists_rep a.toPath
  intro a b hab
  obtain ⟨p,rfl⟩ := repr a
  obtain ⟨q,rfl⟩ := repr b
  have hm : (p.map f.continuous).Homotopic (q.map f.continuous) :=
    Path.Homotopic.Quotient.eq.mp hab
  have he (u : Path x x) : ((u.map f.continuous).map g.continuous).cast (h x).symm (h x).symm = u :=
    Path.ext (funext fun t => h (u t))
  have hp := (hm.map g).pathCast (h x).symm (h x).symm
  rw [he,he] at hp
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hp)

private theorem winding_generator (hs : 0 < s) (hsR : s < R) :
    Betti.wind ((generator hs hsR).map (expand R).continuous) = 1 := by
  let x := expand R (point hs hsR)
  have e : (generator hs hsR).map (expand R).continuous =
      ((Path.refl x).mul Betti.genLoop).cast (mul_one x).symm (mul_one x).symm := by
    apply Path.ext
    funext t
    apply Units.ext
    change circle s t / (↑(R - ‖circle s t‖) : ℂ) =
      (↑s / (↑(R - ‖(s : ℂ)‖) : ℂ)) * (Betti.genLoop t : ℂ)
    rw [norm_circle hs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    have eg : (Betti.genLoop t : ℂ) = (turn t : ℂ) := by
      rw [Betti.genLoop_apply,Betti.coe_cexp]
      change _ = (Circle.exp (2 * Real.pi * t.val) : ℂ)
      rw [Circle.coe_exp]
      congr 1
      push_cast
      ring
    rw [eg]
    change ↑s * (turn t : ℂ) / _ = _
    ring
  have cast_wind {u v : ℂˣ} (p : Path u u) (h : v = u) :
      Betti.wind (p.cast h h) = Betti.wind p := by subst v; rfl
  rw [e,cast_wind,Betti.wind_mul,Betti.wind_refl,Betti.wind_genLoop,zero_add]

/-- Every based loop in the punctured disc is an integral power of its
positive circle. This uses the actual winding equivalence on `ℂˣ`. -/
theorem exists_zpow (hs : 0 < s) (hsR : s < R)
    (a : FundamentalGroup (punctured R) (point hs hsR)) :
    ∃ k : ℤ, a = FundamentalGroup.fromPath (.mk (generator hs hsR)) ^ k := by
  let x := point hs hsR
  let f := FundamentalGroup.map (expand R) x
  let w := Betti.windEquiv (expand R x)
  let u := FundamentalGroup.fromPath (.mk (generator hs hsR))
  have h : w (Additive.ofMul (f u)) = 1 := winding_generator hs hsR
  let k := w (Additive.ofMul (f a))
  refine ⟨k,map_injective (x := x) (shrink_expand (hs.trans hsR)) ?_⟩
  change f a = f (u ^ k)
  rw [map_zpow]
  apply Additive.ofMul.injective
  apply w.injective
  change k = w (k • Additive.ofMul (f u))
  rw [map_zsmul,h,zsmul_eq_mul,Int.cast_id,mul_one]

/-- Pull the original representation back to the punctured parameter disc. -/
def monodromy (τ : FundamentalGroup X o →* G) {l : ℂ → X}
    (hl : ContinuousOn l (punctured R)) (hs : 0 < s) (hsR : s < R) (r : Path o (l s)) :
    FundamentalGroup (punctured R) (point hs hsR) →* G :=
  let f : C(↥(punctured R),X) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hl⟩
  (τ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm.toMonoidHom).comp
    (FundamentalGroup.map f (point hs hsR))

theorem monodromy_eq_one_iff (τ : FundamentalGroup X o →* G) {l : ℂ → X}
    (hl : ContinuousOn l (punctured R)) (hs : 0 < s) (hsR : s < R) (r : Path o (l s)) :
    monodromy τ hl hs hsR r = 1 ↔ τ ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm
      (FundamentalGroup.fromPath (.mk (transverseCircle hl hs hsR)))) = 1 := by
  let ρ := monodromy τ hl hs hsR r
  change ρ = 1 ↔ ρ (FundamentalGroup.fromPath (.mk (generator hs hsR))) = 1
  constructor
  · intro h
    rw [h]; rfl
  · intro h
    apply MonoidHom.ext
    intro a
    obtain ⟨k,rfl⟩ := exists_zpow hs hsR a
    rw [map_zpow,h,one_zpow]; rfl

end Disc
end Topology

variable {O Y Z : SchFT ℂ} {j : O ⟶ Y} [IsOpenImmersion j.hom] {μ : Z ⟶ Y}
    {ι : Type} {I : ι → Y.X.IdealSheafData} {o : O.ratPt} {σ : FundamentalGroup O.ratPt o →* G}
    (hs : Y.π.SNC I) (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    {b : Arc μ (Set.range j.hom)ᶜ} {l : ℂ → O.ratPt}

/-- Existence of the actual projected arc in the open complement, independently
of the choices of local equations or a normal slice. -/
theorem exists_projected_arc (b : Arc μ (Set.range j.hom)ᶜ) :
    ∃ (R : ℝ) (l : ℂ → O.ratPt), 0 < R ∧ ContinuousOn l (punctured R) ∧
      ∀ z ∈ punctured R, (j.pt (l z)).val = μ.hom.pt (b.p z) := by
  classical
  obtain ⟨f,hf,hf'⟩ := b.projected_germ
  have closed := j.hom.isOpenEmbedding.isOpen_range.isClosed_compl.preimage μ.hom.continuous
  have h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt f z ∧ f z ∈ Set.range j.pt ∧
      (f z).val = μ.hom.pt (b.p z) := by
    filter_upwards [b.avoids closed,hf.eventually.filter_mono nhdsWithin_le_nhds,
      hf'.filter_mono nhdsWithin_le_nhds] with z hz hcz hez
    refine ⟨hcz.continuousAt, (j.mem_range_analytic_pt (f z)).mpr ?_,hez⟩
    rw [hez]
    exact not_not.mp hz
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhdsWithin_iff.mp h
  have hm (z) (hz : z ∈ punctured R) : ContinuousAt f z ∧ f z ∈ Set.range j.pt ∧
      (f z).val = μ.hom.pt (b.p z) := hsub ⟨mem_ball_zero_iff.mpr hz.2,hz.1⟩
  obtain ⟨z,_,⟨x,_⟩,_⟩ := h.exists
  let : Nonempty O.ratPt := ⟨x⟩
  let L := Function.invFun j.pt ∘ f
  have eq : EqOn (j.pt ∘ L) f (punctured R) := fun z hz => Function.invFun_eq (hm z hz).2.1
  refine ⟨R,L,hR,(j.isOpenEmbedding_pt _).isInducing.continuousOn_iff.mpr ?_,fun z hz => ?_⟩
  · exact (show ContinuousOn f (punctured R) from
      fun z hz => (hm z hz).1.continuousWithinAt).congr eq
  · exact (congrArg Subtype.val (eq hz)).trans (hm z hz).2.2

include hs he in
/-- The outgoing arc misses every boundary component. Spreading each
stalk generator to a neighbourhood rules out identically zero coordinates. -/
theorem Slice.finite_orders (F : Slice j I b n) (i : Fin n) :
    analyticOrderAt (F.φ i) 0 ≠ ⊤ := by
  obtain ⟨a,w,hw⟩ := F.branches
  obtain ⟨hr,heq,hφ⟩ := hw i
  have ht : Tendsto (fun z => μ.hom (b.p z).support) (𝓝 (0 : ℂ)) (𝓝 b.center) :=
    μ.hom.continuous.continuousAt.tendsto.comp
      (Scheme.pt.continuous_support.continuousAt.tendsto.comp b.hol.continuousAt.tendsto)
  have hi := ht.eventually (((hs.sncAt b.center).fgAt (a i)).eventually_eq
    (fgAt_span_singleton hr) heq)
  have closed := j.hom.isOpenEmbedding.isOpen_range.isClosed_compl.preimage μ.hom.continuous
  intro htop
  obtain ⟨z,hout,hgen,hz,hzero⟩ := ((b.avoids closed).and
    ((hi.filter_mono nhdsWithin_le_nhds).and (hφ.and
      ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds)))).exists
  apply hout
  refine (he _).mpr ⟨a i,(I (a i)).mem_support_iff_stalk_ne_top.mpr ?_⟩
  rw [hgen,Ne,Ideal.span_singleton_eq_top]
  intro hu
  exact ((μ.hom.pt (b.p z)).eval_ne_zero_iff (w i)).mpr hu (hz.symm.trans hzero)

include hs he in
/-- A circle in the actual projected arc and the word of *any* slice agree
up to transport in the fundamental groupoid of the open complement. -/
theorem Slice.transport_circle (F : Slice j I b n)
    (hl : ContinuousOn l (punctured R))
    (hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (j.pt (l z)).val = μ.hom.pt (b.p z))
    (hs₀ : 0 < s) (hsR : s < R) {v : ℂ × (Fin n → ℂ)} (hv : v ∈ domain n F.R) :
    LoopTransport (FundamentalGroup.fromPath (.mk (transverseCircle hl hs₀ hsR)))
      (word (axis (normalTorus F.cont hv)) (fun i => analyticOrderNatAt (F.φ i) 0)) := by
  obtain ⟨D⟩ := exists_orderDisc F.analytic (F.finite_orders hs he) F.pos
    (fun i => by rw [F.zero i,norm_zero]; exact F.pos)
  refine LoopTransport.of_orders hl F.cont D ?_ hs₀ hsR hv
  filter_upwards [hp,F.proj] with z hz hP
  exact (j.isOpenEmbedding_pt _).injective (Subtype.ext (hz.trans hP))

/-- One based positive turn on a projected arc tests all the choices
in `Clean`, with no connectedness assumption beyond the displayed path. -/
theorem clean_iff_circle (hl : ContinuousOn l (punctured R))
    (hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (j.pt (l z)).val = μ.hom.pt (b.p z))
    (hs₀ : 0 < s) (hsR : s < R) (r : Path o (l s)) :
    Clean hs he σ b ↔ σ ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm
      (FundamentalGroup.fromPath (.mk (transverseCircle hl hs₀ hsR)))) = 1 := by
  constructor
  · intro h
    let : Finite ι := hs.finite
    obtain ⟨k,⟨e⟩⟩ := Finite.exists_equiv_fin (Scheme.Hom.active b.center I)
    let F := normalSlice hs he b e.symm
    let v := PathGeneration.LocalSystem.inner k F.pos
    have htr := F.transport_circle hs he hl hp hs₀ hsR v.property
    obtain ⟨p,_⟩ := id htr
    exact (htr.eq_one_iff_word σ r (r.trans p)).mpr (h k e.symm v v.property (r.trans p))
  · intro h k e F v hv p
    exact ((F.transport_circle hs he hl hp hs₀ hsR hv).eq_one_iff_word σ r p).mp h

/-- `Clean` is precisely triviality of the full pullback on the punctured
disc. The given lift need only be identified with the projection as a germ. -/
theorem clean_iff_monodromy (hl : ContinuousOn l (punctured R))
    (hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (j.pt (l z)).val = μ.hom.pt (b.p z))
    (hs₀ : 0 < s) (hsR : s < R) (r : Path o (l s)) :
    Clean hs he σ b ↔ Disc.monodromy σ hl hs₀ hsR r = 1 :=
  (clean_iff_circle hs he hl hp hs₀ hsR r).trans
    (Disc.monodromy_eq_one_iff σ hl hs₀ hsR r).symm

omit [IsOpenImmersion j.hom] in
private theorem projected_germ_of_disc (hR : 0 < R)
    (hp : ∀ z ∈ punctured R, (j.pt (l z)).val = μ.hom.pt (b.p z)) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), (j.pt (l z)).val = μ.hom.pt (b.p z) := by
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball 0 R := Metric.ball_mem_nhds _ hR
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with z hn hz
  exact hp z ⟨hn,mem_ball_zero_iff.mp hz⟩

/-- Apply the criterion directly to the circle upstairs from `Arc.punctured_lift`.
The commutative square identifies its image in the open complement. -/
theorem clean_iff_lift_circle {A : SchFT ℂ} (w : A ⟶ Z) (ρ : A ⟶ O)
    (hc : ρ ≫ j = w ≫ μ) {L : ℂ → A.ratPt} (hl : ContinuousOn L (punctured R))
    (hp : ∀ z ∈ punctured R, (w.pt (L z)).val = b.p z)
    (hs₀ : 0 < s) (hsR : s < R) (r : Path o (ρ.pt (L s))) :
    Clean hs he σ b ↔ σ ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm
      (FundamentalGroup.fromPath (.mk ((transverseCircle hl hs₀ hsR).map
        (ρ.continuous_pt _))))) = 1 := by
  have hg : ∀ z ∈ punctured R, (j.pt (ρ.pt (L z))).val = μ.hom.pt (b.p z) := by
    intro z hz
    change ((ρ ≫ j).pt (L z)).val = _
    rw [hc]
    exact congrArg μ.hom.pt (hp z hz)
  exact clean_iff_circle hs he ((ρ.continuous_pt _).comp_continuousOn hl)
    (projected_germ_of_disc (l := ρ.pt ∘ L) (b := b) (hs₀.trans hsR) hg) hs₀ hsR r

/-- One word, with any one choice of slice, ordering, radii and path,
tests `Clean`. The slice need not be the one chosen by `normalSlice`. -/
theorem clean_iff_slice_word (F : Slice j I b n)
    {v : ℂ × (Fin n → ℂ)} (hv : v ∈ domain n F.R)
    (p : Path o (normalTorus F.cont hv 1)) :
    Clean hs he σ b ↔ word (fun i => σ (basedAxes (normalTorus F.cont hv) p i))
      (fun i => analyticOrderNatAt (F.φ i) 0) = 1 := by
  obtain ⟨R,l,hR,hl,hp⟩ := exists_projected_arc b
  obtain ⟨s,hs₀,hsR⟩ := exists_between hR
  have hg := projected_germ_of_disc (b := b) hR hp
  have htr := F.transport_circle hs he hl hg hs₀ hsR hv
  obtain ⟨w,_⟩ := id htr
  let r := p.trans w.symm
  exact (clean_iff_circle hs he hl hg hs₀ hsR r).trans (htr.eq_one_iff_word σ r p)

/-- Intrinsic test using only the projected punctured arc and its original
representation. No choice of SNC divisor or branch order enters this test. -/
def ArcTrivial (j : O ⟶ Y) (σ : FundamentalGroup O.ratPt o →* G)
    (b : Arc μ (Set.range j.hom)ᶜ) : Prop :=
  ∃ (R : ℝ) (l : ℂ → O.ratPt) (s : ℝ) (hl : ContinuousOn l (punctured R))
    (hs₀ : 0 < s) (hsR : s < R) (r : Path o (l s)),
    (∀ z ∈ punctured R, (j.pt (l z)).val = μ.hom.pt (b.p z)) ∧
    Disc.monodromy σ hl hs₀ hsR r = 1

theorem ArcTrivial.clean (h : ArcTrivial j σ b) : Clean hs he σ b := by
  obtain ⟨R,l,s,hl,hs₀,hsR,r,hp,heq⟩ := h
  exact (clean_iff_monodromy hs he hl (projected_germ_of_disc (b := b) (hs₀.trans hsR) hp)
    hs₀ hsR r).mpr heq

/-- Connectedness provides the one path to the projected circle. -/
theorem clean_iff_arcTrivial [ConnectedSpace O.X] : Clean hs he σ b ↔ ArcTrivial j σ b := by
  refine ⟨fun h => ?_,ArcTrivial.clean hs he⟩
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := O.ratPt)
  obtain ⟨R,l,hR,hl,hp⟩ := exists_projected_arc b
  obtain ⟨s,hs₀,hsR⟩ := exists_between hR
  let r := PathConnectedSpace.somePath o (l s)
  exact ⟨R,l,s,hl,hs₀,hsR,r,hp,(clean_iff_monodromy hs he hl
    (projected_germ_of_disc (b := b) hR hp) hs₀ hsR r).mp h⟩

#print axioms LoopTransport.word_isConj
#print axioms Slice.finite_orders
#print axioms Slice.transport_circle
#print axioms exists_projected_arc
#print axioms clean_iff_circle
#print axioms clean_iff_lift_circle
#print axioms clean_iff_monodromy
#print axioms clean_iff_slice_word
#print axioms clean_iff_arcTrivial
#print axioms Disc.exists_zpow
end
end Positive.Active
