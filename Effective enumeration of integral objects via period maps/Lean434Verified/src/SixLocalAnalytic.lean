import SixLocalNormal
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import OAI.NumberTheory.Transcendence.Geo.RET.Branch

/-!
# §6. Principal quotients on the analytification of a normal atlas

Hartogs is applied to the *algebraic* local ring, with the analytic stalk as
flat target. The two roles of the algebraic ring are to remove an ideal of
codimension at least two and to supply genuine non-zero-divisors. In particular
neither normality of a completion nor injectivity of analytic evaluation is
assumed in the bounded quotient criterion below.

`finite_divisor_criterion` chooses a uniform algebraic denominator by a
finite projection and a diagonal kernel. For the resulting finite list of
prime divisors at each point it gives an exact test, as well as a stronger
sufficient condition: faithfulness of evaluation on one reduced slice per
prime. The latter is automatic at smooth slice points, but is left open at
singular slice points. `removal_of_sliceFaithful` applies this to the given
resolution open of an affine complex atlas.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Set Topology Filter CategoryTheory.Limits
open scoped Manifold ContDiff
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Q478.Res.Glue.FibreNerve
open Positive.Active Positive.PathGeneration Positive.ResolutionGerms Positive.ResolutionAnalytic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 450000

namespace Positive.TheoremSix.LocalAnalytic

section Flat
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Module.Flat A B]

/-- Test membership in a regular principal ideal of a flat algebra by localizing
only in the base, and only at primes of height at most one. The algebra need
not be reduced, finite or a domain. -/
theorem dvd_iff_height_one {d v : B} (hd : IsLeftRegular d) :
    d ∣ v ↔ ∀ p : Ideal A, p.IsPrime → p.height ≤ 1 → ∃ a ∉ p, d ∣ a • v := by
  constructor
  · intro h p hp _
    exact ⟨1,hp.one_notMem,by simpa only [one_smul] using h⟩
  intro h
  let I : Ideal A := {
    carrier := {a | d ∣ a • v}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb ↦ by
      change d ∣ (a + b) • v
      rw [add_smul]
      exact dvd_add ha hb
    smul_mem' := fun c a ha ↦ by
      change d ∣ (c * a) • v
      rw [mul_smul, Algebra.smul_def c]
      exact Dvd.dvd.mul_left ha _ }
  have avoid (p : Ideal A) (hp : p.IsPrime) (ht : p.height ≤ 1) : ¬ I ≤ p := by
    obtain ⟨a,ha,hv⟩ := h p hp ht
    exact fun he ↦ ha (he (show a ∈ I from hv))
  choose q hq using fun a : I ↦ (show d ∣ (a : A) • v from a.property)
  let f : I →ₗ[A] B := {
    toFun := q
    map_add' := fun a b ↦ by
      apply hd
      change d * q (a + b) = d * (q a + q b)
      rw [mul_add, ← hq, ← hq, ← hq]
      exact add_smul (a : A) (b : A) v
    map_smul' := fun c a ↦ by
      apply hd
      change d * q (c • a) = d * (c • q a)
      rw [mul_smul_comm, ← hq, ← hq]
      exact mul_smul c (a : A) v }
  obtain ⟨b,hb⟩ := BranchAlg.extends_flat I avoid f
  obtain ⟨a,ha,hv⟩ := h ⊥ inferInstance (by simp)
  let t : I := ⟨a,hv⟩
  have he : q t = a • b := hb t
  refine ⟨b,(smul_right_inj (show a ≠ 0 from ha)).mp ?_⟩
  change (t : A) • v = a • (d * b)
  rw [hq, he, mul_smul_comm]

end Flat

local notation "s₀" => Sp.pt (RingHom.id ℂ)
local notation "Caff" n:max => 𝔸(Fin n; Sp ℂ)
local notation "E₀" n:max => AffineSpace.anHomeomorph (Fin n) s₀

variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFinitePresentation π]
  {m : ℕ} {x : π.An s₀}

/-- The point of `X` seen by a prime of the algebraic stalk at `x`. -/
def center (x : π.An s₀) (p : Ideal (X.Os x.val.support)) [p.IsPrime] : X :=
  ((X.ptOs x.val.support).map (algebraMap _ p.ResidueField)).support

/-- Algebraic normality puts every codimension-zero or -one test in the
smooth locus, even when the original complex point is singular. -/
theorem smooth_center (hn : ∀ y : X, IsDomain (X.Os y) ∧ IsIntegrallyClosed (X.Os y))
    (p : Ideal (X.Os x.val.support)) [p.IsPrime] (ht : p.height ≤ 1) :
    π.SmoothAt (center x p) := by
  obtain ⟨_,_⟩ := hn (center x p)
  apply π.smoothAt_codimOne
  unfold center
  rw [Scheme.Hom.coheight_ptOs_map, Ideal.ker_algebraMap_residueField]
  exact ht

/-- The multiplier test is literal vanishing of the class of `v` modulo `d`
after localization in the algebraic stalk. -/
def AwayFromSingular (x : π.An s₀) (d v : π.AOs x) : Prop :=
  ∀ p : Ideal (X.Os x.val.support), [p.IsPrime] → p.height ≤ 1 →
    π.SmoothAt (center x p) → ∃ a ∉ p, d ∣ π.anOs x a * v

theorem dvd_iff_away (hn : ∀ y : X, IsDomain (X.Os y) ∧ IsIntegrallyClosed (X.Os y))
    {d v : π.AOs x} (hd : IsLeftRegular d) : d ∣ v ↔ AwayFromSingular x d v := by
  obtain ⟨_,_⟩ := hn x.val.support
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  let := (π.anOs x).toAlgebra
  have : Module.Flat (X.Os x.val.support) (π.AOs x) := π.flat_anOs x
  rw [dvd_iff_height_one (A := X.Os x.val.support) hd]
  exact ⟨fun h p hp ht _ ↦ h p hp ht, fun h p hp ht ↦ h p ht (smooth_center hn p ht)⟩

/-- An algebraic multiplier really is cancellable in the analytic stalk. -/
theorem regular_anOs [IsDomain (X.Os x.val.support)] {a : X.Os x.val.support} (ha : a ≠ 0) :
    IsLeftRegular (π.anOs x a) := by
  let := (π.anOs x).toAlgebra
  have : Module.Flat (X.Os x.val.support) (π.AOs x) := π.flat_anOs x
  exact fun _ _ h ↦ (smul_right_inj ha).mp h

#print axioms dvd_iff_height_one
#print axioms smooth_center
#print axioms dvd_iff_away
#print axioms regular_anOs

section Evaluation
variable {T : Type} [TopologicalSpace T] [Plots T] {y : T}

/-- Two actual holomorphic germs; there is no function on a punctured open
in this test. Density is local on *every* branch through the point. -/
def BoundedPair (g v : HolOs y) : Prop :=
  (∀ᶠ z in 𝓝 y, ∃ᶠ w in 𝓝 z, g.rep w ≠ 0) ∧
    ∃ C : ℝ, ∀ᶠ z in 𝓝 y, ‖v.rep z‖ ≤ C * ‖g.rep z‖

private theorem mul_eq_iff {a b c d : HolOs y} :
    a * b = c * d ↔ ∀ᶠ z in 𝓝 y, a.rep z * b.rep z = c.rep z * d.rep z := by
  change _ ↔ (fun z ↦ a.rep z * b.rep z) =ᶠ[𝓝 y] fun z ↦ c.rep z * d.rep z
  rw [← holGerm_eq_iff (a.holAt_rep.mul b.holAt_rep) (c.holAt_rep.mul d.holAt_rep),
    holGerm_mul a.holAt_rep b.holAt_rep, holGerm_mul c.holAt_rep d.holAt_rep]
  simp only [HolOs.holGerm_rep]

private theorem eq_mul_iff {a b c : HolOs y} :
    a = b * c ↔ ∀ᶠ z in 𝓝 y, a.rep z = b.rep z * c.rep z := by
  change _ ↔ a.rep =ᶠ[𝓝 y] fun z ↦ b.rep z * c.rep z
  rw [← holGerm_eq_iff a.holAt_rep (b.holAt_rep.mul c.holAt_rep),
    holGerm_mul b.holAt_rep c.holAt_rep]
  simp only [HolOs.holGerm_rep]

/-- A bounded analytic quotient is divisible on each smooth germ. This uses
one-variable removal in smooth coordinates, not normality or a comparison
between the supports of coherent analytic and algebraic modules. -/
theorem BoundedPair.smooth_dvd {g v : HolOs y} (h : BoundedPair g v) :
    ∀ᶠ z in 𝓝 y, ∀ n, HasDim z n → holGerm z g.rep ∣ holGerm z v.rep := by
  obtain ⟨hd,C,hb⟩ := h
  filter_upwards [hd, hd.eventually_nhds, hb.eventually_nhds,
    g.holAt_rep.eventually, v.holAt_rep.eventually] with z hn hn' hC hg hv n hz
  obtain ⟨f,hf,ef⟩ := hol_extension_of_equation (u := fun w ↦ v.rep w / g.rep w)
    (R := {w | g.rep w ≠ 0}) (C := C) hz hg hn (.of_forall fun _ hne ↦ hne) (by
      filter_upwards [hC,hg.eventually,hv.eventually] with w hw hgw hvw hw'
      change g.rep w ≠ 0 at hw'
      exact ⟨by rw [norm_div]; exact (div_le_iff₀ (norm_pos_iff.mpr hw')).mpr hw,
        hvw.div hgw hw'⟩)
  refine ⟨holGerm z f, ?_⟩
  rw [← holGerm_mul hg hf,holGerm_eq_iff hv (hg.mul hf)]
  filter_upwards [hn',ef.eventually_nhds,hg.eventually,hv.eventually,hf.eventually]
    with w hw he hgw hvw hfw
  apply tendsto_nhds_unique_of_frequently_eq hvw.continuousAt.tendsto
    (hgw.mul hfw).continuousAt.tendsto
  exact (hw.and_eventually he).mono fun _ hu ↦ (div_eq_iff hu.1).mp (hu.2 hu.1) |>.trans
    (mul_comm _ _)

end Evaluation

/-- Nonzero algebraic germs remain non-zero-divisors even after *pointwise*
analytic evaluation. On a disconnected scheme use the clopen component of the
point. This is not a claim of faithfulness on the entire analytic stalk. -/
theorem dense_eval_anOs (hd : ∀ y : X, IsDomain (X.Os y))
    {a : X.Os x.val.support} (ha : a ≠ 0) :
    ∀ᶠ z in 𝓝 x, ∃ᶠ w in 𝓝 z, (π.anHolOs x (π.anOs x a)).rep w ≠ 0 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have := hd x.val.support
  obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
  let U := irreducibleComponent x.val.support
  have hc : IsClopen U := Scheme.isClopen_component hd
    (irreducibleComponent_mem_irreducibleComponents _)
  let i := algebraMap (X.Os x.val.support) (FractionRing (X.Os x.val.support))
  let z := (X.ptOs x.val.support).map i
  have hz : z.support ⤳ x.val.support := by
    simpa only [Scheme.pt.support_ptOs] using (X.ptOs x.val.support).specializes_support_map i
  have hU : z.support ∈ U := hz.mem_open hc.isOpen mem_irreducibleComponent
  have hu : z.support ∈ X.unitOpen s := by
    have hreg := (show ∀ᶠ y in 𝓝 z.support, X.RegAt y s from
      hs.eventually.filter_mono hz).self_of_nhds
    rw [hreg.mem_unitOpen, ← z.eval_ne_zero_iff]
    unfold z
    rw [Scheme.pt.eval_map_of_reg _ _ _ (by rwa [Scheme.pt.support_ptOs]), Scheme.pt.eval_ptOs]
    exact (map_ne_zero_iff i (IsFractionRing.injective _ _)).mpr ha
  let D := (X.unitOpen s : Set X) ∪ Uᶜ
  have dense : Dense D := by
    intro y
    by_cases hy : y ∈ U
    · apply mem_closure_iff.mpr
      intro o ho hyo
      obtain ⟨w,_,hw,hw'⟩ := (isIrreducible_irreducibleComponent (x := x.val.support)).2
        o _ ho (X.unitOpen s).isOpen ⟨y,hy,hyo⟩ ⟨_,hU,hu⟩
      exact ⟨w,hw,.inl hw'⟩
    exact subset_closure (show y ∈ D from .inr hy)
  have d := π.dense_anSupport_open s₀ ((X.unitOpen s).isOpen.union hc.isClosed.isOpen_compl) dense
  have near : ∀ᶠ w in 𝓝 x, w.val.support ∈ U :=
    (π.anSupport s₀).continuous.continuousAt.eventually
      (hc.isOpen.eventually_mem mem_irreducibleComponent)
  rw [← π.anRaw_apply,π.anHolOs_anRaw hs]
  have he : HolAt (fun w : π.An s₀ ↦ w.val.eval s) x := Scheme.Hom.regAt_eval hs
  filter_upwards [near.eventually_nhds,(rep_holGerm he).eventually_nhds] with y hy hey
  refine (mem_closure_iff_frequently.mp (d y)).mp ?_
  filter_upwards [hy,hey] with w hw hew hD
  rw [hew,Scheme.pt.eval_ne_zero_iff]
  exact Scheme.isUnit_of_mem_unitOpen (Or.resolve_right hD (fun h ↦ h hw))

#print axioms BoundedPair.smooth_dvd
#print axioms dense_eval_anOs

local notation "Reg" π:max => locus (Scheme.Opens.ι (Scheme.Hom.smoothLocus π)) π s₀

/-- Passing to a second presentation of the same fraction preserves the
norm bound, even at a zero of the first denominator. -/
theorem BoundedPair.change_fraction {T : Type} [TopologicalSpace T] [Plots T] {y : T}
    {g v a b : HolOs y} (h : BoundedPair g v)
    (ha : ∀ᶠ z in 𝓝 y, ∃ᶠ w in 𝓝 z, a.rep w ≠ 0) (he : a * v = g * b) :
    BoundedPair a b := by
  obtain ⟨hd,C,hC⟩ := h
  refine ⟨ha,C,?_⟩
  filter_upwards [hd,(mul_eq_iff.mp he).eventually_nhds,hC.eventually_nhds,
    a.holAt_rep.eventually,b.holAt_rep.eventually] with z hz hez hcz haz hbz
  apply le_of_tendsto_of_tendsto_of_frequently hbz.continuousAt.norm.tendsto
    (tendsto_const_nhds.mul haz.continuousAt.norm.tendsto)
  refine hz.mp ?_
  filter_upwards [hez,hcz] with w hw hcw hw'
  change ‖b.rep w‖ ≤ C * ‖a.rep w‖
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hw')
  rw [← norm_mul, ← hw, norm_mul]
  exact (mul_le_mul_of_nonneg_left hcw (norm_nonneg _)).trans_eq (by ring)

/-- Generic comparison: clear an analytic denominator by a nonzero element
of the *algebraic* stalk. Only equality after evaluation is needed. -/
def GenericTest (x : π.An s₀) : Prop :=
  ∀ g v : π.AOs x, BoundedPair (π.anHolOs x g) (π.anHolOs x v) →
    ∃ a : X.Os x.val.support, a ≠ 0 ∧ ∃ b : π.AOs x,
      π.anHolOs x (π.anOs x a) * π.anHolOs x v = π.anHolOs x g * π.anHolOs x b

/-- Test only the height-one primes of the algebraic divisor `(a)`. A single
representative is required, but it can differ from `b` by any element killed
by evaluation. We do not presume the analytic Nullstellensatz. -/
def DivisorAt (x : π.An s₀) (a : X.Os x.val.support) : Prop :=
  ∀ b : π.AOs x,
    BoundedPair (π.anHolOs x (π.anOs x a)) (π.anHolOs x b) →
    ∃ b' : π.AOs x, π.anHolOs x b' = π.anHolOs x b ∧
      ∀ p : Ideal (X.Os x.val.support), [p.IsPrime] → p.height = 1 → a ∈ p →
        π.SmoothAt (center x p) → ∃ c ∉ p, π.anOs x a ∣ π.anOs x c * b'

/-- A test for all algebraic denominators, independent of an embedding. -/
def DivisorTest (x : π.An s₀) : Prop :=
  ∀ a : X.Os x.val.support, a ≠ 0 → DivisorAt x a

private theorem smooth_dim {z : π.An s₀} (hz : z ∈ Reg π) :
    HasDim z (π.rdim z.val.support) := by
  change z.val.support ∈ range π.smoothLocus.ι at hz
  rw [π.smoothLocus.range_ι] at hz
  have hs : π.SmoothAt z.val.support := ⟨π.fpAt _, Scheme.Hom.mem_smoothLocus.mp hz⟩
  exact hs.hasDim_an

/-- The regularity of the denominator and flat Hartogs in the algebraic
base suffice to pass from codimension one to the whole germ. -/
theorem divide_algebraic (hn : ∀ y : X, IsDomain (X.Os y) ∧ IsIntegrallyClosed (X.Os y))
    {a : X.Os x.val.support} (ha : a ≠ 0) (ht : DivisorAt x a) {b : π.AOs x}
    (hp : BoundedPair (π.anHolOs x (π.anOs x a)) (π.anHolOs x b)) :
    ∃ c : π.AOs x, π.anHolOs x b = π.anHolOs x (π.anOs x a) * π.anHolOs x c := by
  have := (hn x.val.support).1
  obtain ⟨b',he,hb'⟩ := ht b hp
  have hdiv : π.anOs x a ∣ b' := by
    apply (dvd_iff_away hn (regular_anOs ha)).mpr
    intro p hpr ht' hs
    by_cases hm : a ∈ p
    · have hne : p.height ≠ 0 := fun h ↦ ha ((Ideal.height_eq_zero_iff_eq_bot.mp h).le hm)
      exact hb' p (ht'.antisymm (Order.one_le_iff_ne_zero.mpr hne)) hm hs
    exact ⟨a,hm,dvd_mul_right _ _⟩
  obtain ⟨c,hc⟩ := hdiv
  exact ⟨c,by rw [← he,hc,map_mul]⟩

#print axioms divide_algebraic

section Fractions

variable (t : X ⟶ Caff m) [IsClosedImmersion t] (ht : t ≫ (Caff m ↘ Sp ℂ) = π)
local notation "coords" => ((E₀ m) ∘ t.an ht)

omit [LocallyOfFinitePresentation π] in
/-- Both directions of the embedded presentation, stated for representatives
of the evaluated germs. Surjectivity is used, never injectivity. -/
private theorem reps (x : π.An s₀) :
    (∀ f : Cn m → ℂ, AnalyticAt ℂ f (coords x) →
      ∃ a : π.AOs x, (π.anHolOs x a).rep =ᶠ[𝓝 x] f ∘ coords) ∧
    ∀ a : π.AOs x, ∃ f : Cn m → ℂ, AnalyticAt ℂ f (coords x) ∧
      (π.anHolOs x a).rep =ᶠ[𝓝 x] f ∘ coords := by
  obtain ⟨Φ,hs,hw,_⟩ := anHolOs_presentation π x t ht
  have he : HolAt coords x := (AffineSpace.regAt_anHomeomorph _).comp (t.regAt_an ht x)
  constructor
  · intro f hf
    refine ⟨Φ (holGerm (coords x) f),?_⟩
    rw [← HolRing.Hom.comp_apply, hw]
    erw [HolOs.pull_holGerm _ he (holAt_iff.mpr hf)]
    exact rep_holGerm ((holAt_iff.mpr hf).comp he)
  intro a
  obtain ⟨v,rfl⟩ := hs a
  refine ⟨v.rep,v.holAt_rep.analyticAt,?_⟩
  rw [← HolRing.Hom.comp_apply, hw]
  exact HolOs.rep_pull _ he v

/-- A bounded pair defines one bounded holomorphic function on the regular
open. At zeros of the denominator, take the values of the local quotients;
their agreement follows from density, not from any extension at the center. -/
private theorem quotient_on_regular {g v : HolOs x} (hp : BoundedPair g v) :
    ∃ (u : π.An s₀ → ℂ) (C : ℝ), ∀ᶠ z in 𝓝 x, z ∈ Reg π →
      (‖u z‖ ≤ C ∧ AmbientGerm ℂ coords u z) ∧ v.rep z = g.rep z * u z := by
  classical
  have sm : Smooth (π.smoothLocus.ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun z _ ↦ z.property
  have he : Ambient coords (Reg π) := affine_ambient sm t ht
  let P (z : π.An s₀) (f : π.An s₀ → ℂ) := HolAt f z ∧
    ∀ᶠ w in 𝓝 z, v.rep w = g.rep w * f w
  let u (z : π.An s₀) := if h : ∃ f, P z f then h.choose z else 0
  have hu (z : π.An s₀) (f : π.An s₀ → ℂ) (hf : P z f)
      (hd : ∃ᶠ w in 𝓝 z, g.rep w ≠ 0) : u z = f z := by
    have h : ∃ f, P z f := ⟨f,hf⟩
    rw [show u z = h.choose z by simp only [u,dite_eq_left h]]
    apply tendsto_nhds_unique_of_frequently_eq h.choose_spec.1.continuousAt.tendsto
      hf.1.continuousAt.tendsto
    exact (hd.and_eventually (h.choose_spec.2.and hf.2)).mono fun _ hw ↦
      mul_left_cancel₀ hw.1 (hw.2.1.symm.trans hw.2.2)
  obtain ⟨C,hC⟩ := hp.2
  refine ⟨u,C,?_⟩
  filter_upwards [hp.smooth_dvd,hp.1.eventually_nhds,hC.eventually_nhds,
    g.holAt_rep.eventually,v.holAt_rep.eventually] with z hz hd hb hg hv hzR
  obtain ⟨a,ha⟩ := hz _ (smooth_dim hzR)
  have hf : P z a.rep := by
    refine ⟨a.holAt_rep,(holGerm_eq_iff hv (hg.mul a.holAt_rep)).mp ?_⟩
    rwa [holGerm_mul hg a.holAt_rep,HolOs.holGerm_rep]
  have eq := hu _ _ hf hd.self_of_nhds
  refine ⟨⟨?_,?_⟩,by rw [eq]; exact hf.2.self_of_nhds⟩
  · rw [eq]
    apply le_of_tendsto_of_frequently a.holAt_rep.continuousAt.norm.tendsto
    refine hd.self_of_nhds.mp ?_
    filter_upwards [hb,hf.2] with w hw hw' hne
    rw [hw',norm_mul,mul_comm] at hw
    exact le_of_mul_le_mul_right hw (norm_pos_iff.mpr hne)
  · obtain ⟨r,hr,er⟩ := (he.immersive z hzR).exists_retract
    have h0 : r (coords z) = z := er.self_of_nhds
    have hfr : HolAt (a.rep ∘ r) (coords z) := RegAt.comp (by rw [h0]; exact hf.1) hr
    refine ⟨a.rep ∘ r,contMDiffAt_iff_contDiffAt.mpr hfr.analyticAt.contDiffAt,?_⟩
    filter_upwards [hd,hf.1.eventually,hf.2.eventually_nhds,er] with w hdw hw hew hrw
    exact (hu _ _ ⟨hw,hew⟩ hdw).trans (congrArg a.rep hrw.symm)

private theorem divide_of_scalar (hd : ∀ y : X, IsDomain (X.Os y))
    (hs : ScalarRemovable coords (Reg π)) (g v : π.AOs x)
    (hp : BoundedPair (π.anHolOs x g) (π.anHolOs x v)) :
    ∃ c : π.AOs x, π.anHolOs x v = π.anHolOs x g * π.anHolOs x c := by
  have : AlgebraicGeometry.IsReduced X := by
    refine @isReduced_of_isReduced_stalk _ fun y ↦ ?_
    have : IsDomain (X.presheaf.stalk y) := hd y
    infer_instance
  have dense : Dense (Reg π) := by
    unfold Q478.Res.Glue.locus
    rw [π.smoothLocus.range_ι]
    exact π.dense_anSupport_open s₀ π.smoothLocus.isOpen π.dense_smoothLocus_of_perfectField
  obtain ⟨u,C,hu⟩ := quotient_on_regular t ht hp
  obtain ⟨f,hf,ef⟩ := hs x u C (hu.mono fun _ h hz ↦ (h hz).1)
  obtain ⟨c,hc⟩ := (reps t ht x).1 f (contMDiffAt_iff_contDiffAt.mp hf).analyticAt
  refine ⟨c,eq_mul_iff.mpr ?_⟩
  filter_upwards [hu.eventually_nhds,ef.eventually_nhds,hc.eventually_nhds,
    (π.anHolOs x g).holAt_rep.eventually,(π.anHolOs x v).holAt_rep.eventually,
    (π.anHolOs x c).holAt_rep.eventually] with z hzu hzf hzc hg hv hc'
  apply tendsto_nhds_unique_of_frequently_eq hv.continuousAt.tendsto
    (hg.mul hc').continuousAt.tendsto
  refine (mem_closure_iff_frequently.mp (dense z)).mp ?_
  filter_upwards [hzu,hzf,hzc] with w hw hw' he wR
  exact (hw wR).2.trans (congrArg ((π.anHolOs x g).rep w * ·) ((hw' wR).trans he.symm))

/-- Necessity holds for every algebraic denominator, not just a trace denominator. -/
theorem divisor_of_scalar (hd : ∀ y : X, IsDomain (X.Os y))
    (hs : ScalarRemovable coords (Reg π)) (x : π.An s₀) : DivisorTest x := by
  intro a _ b hp
  obtain ⟨c,hc⟩ := divide_of_scalar t ht hd hs _ _ hp
  refine ⟨π.anOs x a * c,by rw [map_mul,hc],?_⟩
  intro p hpr _ _ _
  exact ⟨1,hpr.one_notMem,by rw [map_one,one_mul]; exact dvd_mul_right _ _⟩

end Fractions

#print axioms divisor_of_scalar

/-! ## A finite algebra supplies an algebraic denominator

Use an algebraic kernel on pairs of points, rather than the derivative of the
polynomial of the *local* sheets. The latter polynomial need not be algebraic
in the chosen coordinates a priori. The kernel kills off-diagonal pairs in each
fibre. It is a sum of separated terms, so only scalar traces on the smooth base
need to be extended. -/
section Kernel
open Polynomial TensorProduct
variable {R A D : Type} [CommRing R] [CommRing A] [CommRing D]

def pairEval (z w : A →+* D) : A ⊗[ℤ] A →+* D :=
  (Algebra.TensorProduct.lift z.toIntAlgHom w.toIntAlgHom fun _ _ ↦ Commute.all ..).toRingHom

private theorem pair_tmul (z w : A →+* D) (a b : A) :
    pairEval z w (a ⊗ₜ[ℤ] b) = z a * w b := by
  unfold pairEval
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.TensorProduct.lift_tmul]
  rfl

private theorem pair_diag (z : A →+* D) (K : A ⊗[ℤ] A) :
    pairEval z z K = z (pairEval (.id A) (.id A) K) := by
  induction K using TensorProduct.inductionOn with
  | tmul a b => simp only [pair_tmul,RingHom.id_apply,map_mul]
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]

variable [IsDomain A] [CharZero A]

/-- In characteristic zero differentiate the relation until the chosen root
is simple. The coefficients continue to agree on pairs over the same point. -/
private theorem simple_relation (f : R →+* A) (b : A) (p : A[X]) (hp : p ≠ 0)
    (hb : p.eval b = 0) (h : ∀ z w : A →+* ℂ, z.comp f = w.comp f → p.map z = p.map w) :
    ∃ q : A[X], q.eval b = 0 ∧ (derivative q).eval b ≠ 0 ∧
      ∀ z w : A →+* ℂ, z.comp f = w.comp f → q.map z = q.map w := by
  have hd : p.natDegree ≠ 0 := by
    intro he
    have hc := eq_C_of_natDegree_eq_zero he
    rw [hc,eval_C] at hb
    exact hp (hc.trans (hb ▸ map_zero _))
  by_cases he : (derivative p).eval b = 0
  · exact simple_relation f b (derivative p) (mt derivative_eq_zero.mp hd) he
      (fun z w hz ↦ by rw [← derivative_map,← derivative_map,h z w hz])
  exact ⟨p,hb,he,h⟩
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt hd

private theorem one_factor (f : R →+* A) (hf : f.Finite) (b : A) :
    ∃ K : A ⊗[ℤ] A, pairEval (.id A) (.id A) K ≠ 0 ∧
      ∀ z w : A →+* ℂ, z.comp f = w.comp f → z b ≠ w b → pairEval z w K = 0 := by
  let := f.toAlgebra
  obtain ⟨p,hp,hb⟩ := hf.to_isIntegral b
  obtain ⟨q,hq,hd,h⟩ := simple_relation f b (p.map f) (hp.map f).ne_zero
    (by rw [Polynomial.eval_map]; exact hb) (fun z w he ↦ by rw [Polynomial.map_map,Polynomial.map_map,he])
  let Q := q /ₘ (X - C b)
  let l : A →ₐ[ℤ] A ⊗[ℤ] A := Algebra.TensorProduct.includeLeft
  let K := Q.eval₂ l.toRingHom (1 ⊗ₜ[ℤ] b)
  have ev {D : Type} [CommRing D] (z w : A →+* D) :
      pairEval z w K = Q.eval₂ z (w b) := by
    have eq : (pairEval z w).comp l.toRingHom = z := by
      ext a
      change pairEval z w (a ⊗ₜ[ℤ] 1) = _
      rw [pair_tmul,map_one,mul_one]
    unfold K
    rw [hom_eval₂,eq,pair_tmul,map_one,one_mul]
  refine ⟨K,?_,?_⟩
  · rw [ev,eval₂_at_apply,RingHom.id_apply]
    have H := congrArg (Polynomial.eval b)
      (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative q b)
    simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at H
    exact H.symm ▸ hd
  intro z w he hn
  rw [ev]
  have H : (X - C b) * Q = q := by
    rw [show Q = _ from rfl,X_sub_C_mul_divByMonic_eq_sub_modByMonic,
      modByMonic_X_sub_C_eq_C_eval,hq,map_zero,sub_zero]
  have h0 : q.eval₂ z (w b) = 0 := by
    rw [← Polynomial.eval_map,h z w he,Polynomial.eval_map,eval₂_at_apply,hq,map_zero]
  rw [← H,eval₂_mul,eval₂_sub,eval₂_X,eval₂_C] at h0
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hn.symm)

/-- A nonzero diagonal multiplier for a finite algebra in characteristic zero.
No projection flatness, primitive element, or étale hypothesis is required. -/
theorem diagonal_kernel (f : R →+* A) (hf : f.Finite) :
    ∃ K : A ⊗[ℤ] A, pairEval (.id A) (.id A) K ≠ 0 ∧
      ∀ z w : A →+* ℂ, z.comp f = w.comp f → z ≠ w → pairEval z w K = 0 := by
  classical
  let := f.toAlgebra
  have : Module.Finite R A := hf
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := R) (M := A)
  choose K hK eK using fun i ↦ one_factor f hf (s i)
  refine ⟨∏ i, K i,by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hK i,?_⟩
  intro z w e ne
  have diff : ∃ i, z (s i) ≠ w (s i) := by
    by_contra! he
    apply ne
    ext b
    have mem : b ∈ Submodule.span R (Set.range s) := by rw [hs]; trivial
    induction mem using Submodule.span_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha; exact he i
    | zero => rw [map_zero,map_zero]
    | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
    | smul r a _ ha =>
      have er : z (algebraMap R A r) = w (algebraMap R A r) := DFunLike.congr_fun e r
      rw [Algebra.smul_def,map_mul,map_mul,er,ha]
  obtain ⟨i,hi⟩ := diff
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (eK i z w e hi)

end Kernel

#print axioms diagonal_kernel

section Trace
open TensorProduct
variable {T : Type} [TopologicalSpace T] {y : T} {k d : ℕ} {e : T → Cn m} {R : Set T}
  (p : FiniteProjection e R y k d) (he : Continuous e)

include he in
/-- The trace over the sheets converging to `y` extends on the smooth base.
The enumeration need not be continuous. -/
private theorem trace_sum (u : T → ℂ) (C : ℝ)
    (hu : ∀ᶠ z in 𝓝 y, z ∈ R → ‖u z‖ ≤ C ∧ AmbientGerm ℂ e u z) :
    ∃ F : Cn m → ℂ, AnalyticAt ℂ F (e y) ∧ ∀ᶠ z in 𝓝 y, p.cut (p.base (e z)) ≠ 0 →
      F (e z) = ∑ i, u (p.sheet (p.base (e z)) i) := by
  let v (b : Cn k) := ∑ i, u (p.sheet b i)
  have H : ∀ᶠ b in 𝓝 (p.base (e y)), p.cut b ≠ 0 →
      ‖v b‖ ≤ d * C ∧ AnalyticAt ℂ v b := by
    filter_upwards [p.regular,p.shrink _ hu] with b hr hb hn
    obtain ⟨hR,_,ψ,hψ,hperm⟩ := hr hn
    have hv (i) := (hb hn i) (hR i).1
    constructor
    · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ ↦ (hv i).1)).trans_eq (by simp))
    obtain ⟨τ,hτ⟩ := hperm.self_of_nhds
    have ha (i) : AnalyticAt ℂ (u ∘ ψ i) b := by
      have hi : AmbientGerm ℂ e u (ψ i b) := hτ i ▸ (hv (τ i)).2
      obtain ⟨f,hf,ef⟩ := hi
      exact ((contMDiffAt_iff_contDiffAt.mp hf).analyticAt.comp (f := e ∘ ψ i) (hψ i).2).congr
        (ef.symm.comp_tendsto (hψ i).1.tendsto)
    apply (Finset.analyticAt_sum (f := fun i ↦ u ∘ ψ i) Finset.univ (fun i _ ↦ ha i)).congr
    filter_upwards [hperm] with b' h
    obtain ⟨σ,hσ⟩ := h
    simp only [Finset.sum_apply,Function.comp_apply,hσ]
    exact Equiv.sum_comp σ (u ∘ p.sheet b')
  have hc := (p.baseHol.continuousAt.comp he.continuousAt).tendsto
  have hn : ∃ᶠ b in 𝓝 (p.base (e y)), p.cut b ≠ 0 := by
    intro h
    exact mem_closure_iff_frequently.mp p.dense.self_of_nhds (hc.eventually h)
  obtain ⟨f,hf,ef⟩ := exists_analyticAt_of_bounded_off_zero (f := v) (h := p.cut)
    (H.mono fun _ h h' ↦ (h h').1) p.cutHol hn (H.mono fun _ h h' ↦ (h h').2)
  exact ⟨f ∘ p.base,hf.comp p.baseHol,(hc.eventually H).mono fun _ h hn ↦
    ef _ (h hn).2.continuousAt⟩

include he in
private theorem weighted_sum {A : Type} [CommRing A] (ev : T → A →+* ℂ)
    (ha : ∀ a : A, ∃ f : Cn m → ℂ, AnalyticAt ℂ f (e y) ∧ ∀ᶠ z in 𝓝 y, ev z a = f (e z))
    (u : T → ℂ) (C : ℝ) (hu : ∀ᶠ z in 𝓝 y, z ∈ R → ‖u z‖ ≤ C ∧ AmbientGerm ℂ e u z)
    (K : A ⊗[ℤ] A) :
    ∃ F : Cn m → ℂ, AnalyticAt ℂ F (e y) ∧ ∀ᶠ z in 𝓝 y, p.cut (p.base (e z)) ≠ 0 →
      F (e z) = ∑ i, pairEval (ev z) (ev (p.sheet (p.base (e z)) i)) K *
        u (p.sheet (p.base (e z)) i) := by
  induction K using TensorProduct.inductionOn with
  | add a b ia ib =>
    obtain ⟨f,hf,ef⟩ := ia
    obtain ⟨g,hg,eg⟩ := ib
    refine ⟨_,hf.add hg,?_⟩
    filter_upwards [ef,eg] with z h h' hn
    simp only [Pi.add_apply,h hn,h' hn,map_add,add_mul,Finset.sum_add_distrib]
  | tmul a b =>
    obtain ⟨f,hf,ef⟩ := ha a
    obtain ⟨g,hg,eg⟩ := ha b
    let B := ‖g (e y)‖ + 1
    have hb : ∀ᶠ z in 𝓝 y, ‖g (e z)‖ < B :=
      (hg.continuousAt.comp he.continuousAt).norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨v,hv,ev'⟩ := trace_sum p he (fun z ↦ ev z b * u z) (B * C) (by
      filter_upwards [hu,hb,eg.eventually_nhds,he.continuousAt.eventually hg.eventually_analyticAt]
        with z h hB hE hg' hz
      obtain ⟨bound,r,hr,er⟩ := h hz
      refine ⟨?_,fun x ↦ g x * r x,contMDiffAt_iff_contDiffAt.mpr
        (hg'.mul (contMDiffAt_iff_contDiffAt.mp hr).analyticAt).contDiffAt,?_⟩
      · rw [norm_mul,hE.self_of_nhds]
        exact mul_le_mul hB.le bound (norm_nonneg _) ((norm_nonneg _).trans hB.le)
      filter_upwards [er,hE] with w hw hw'
      simp only [hw,hw',Function.comp_apply])
    refine ⟨_,hf.mul hv,?_⟩
    filter_upwards [ef,ev'] with z h h' hn
    simp only [Pi.mul_apply,h' hn,pair_tmul,h,Finset.mul_sum,mul_assoc]

end Trace

section AlgebraicDenominator

private abbrev value (z : X.pt ℂ) : Γ(X, ⊤) →+* ℂ := (X.toSpecΓ.pt z).toRingHom

private theorem value_comp {Y : Scheme.{0}} (g : X ⟶ Y) (z : X.pt ℂ) :
    (value z).comp g.appTop.hom = value (g.pt z) := by
  unfold value
  rw [← Scheme.pt.pt_comp, Scheme.toSpecΓ_naturality, Scheme.pt.pt_comp]
  erw [Sp.map_pt g.appTop.hom,Sp.toRingHom_pt]

private theorem germ_ne_zero [AlgebraicGeometry.IsIntegral X] [IsAffine X]
    {a : Γ(X, ⊤)} (ha : a ≠ 0) (z : X) : X.toSpecΓ.spCoord a z ≠ 0 := by
  rw [Scheme.Hom.spCoord_def,Scheme.Hom.rawMap_apply,Sp.raw_eq_germ]
  apply (map_ne_zero_iff _ (X.toSpecΓ.bijective_mapOs_flat z).1).mpr
  apply (map_ne_zero_iff _ (germ_injective_of_isIntegral (Sp Γ(X, ⊤)) (U := ⊤) (X.toSpecΓ z) trivial)).mpr
  exact (map_ne_zero_iff _ Sp.global.injective).mpr ha

omit [LocallyOfFinitePresentation π] in
private theorem value_rep (a : Γ(X, ⊤)) (x : π.An s₀) :
    ∀ᶠ z in 𝓝 x, (π.anHolOs x (π.anOs x (X.toSpecΓ.spCoord a x.val.support))).rep z =
      value z.val a := by
  have hr := X.toSpecΓ.regAt_spCoord a x.val.support
  rw [← π.anRaw_apply,π.anHolOs_anRaw hr]
  have h : HolAt (fun z : π.An s₀ ↦ z.val.eval (X.toSpecΓ.spCoord a)) x := Scheme.Hom.regAt_eval hr
  filter_upwards [rep_holGerm h] with z hz
  rw [hz,Scheme.Hom.eval_spCoord]

variable (t : X ⟶ Caff m) [IsClosedImmersion t] (ht : t ≫ (Caff m ↘ Sp ℂ) = π)
local notation "coords" => ((E₀ m) ∘ t.an ht)

/-- The same nonzero global algebraic multiplier works for *every* bounded
function on the smooth germs near the chosen point. -/
private theorem integral_denominator [AlgebraicGeometry.IsIntegral X] (x : π.An s₀) :
    ∃ a : Γ(X, ⊤), a ≠ 0 ∧ ∀ (u : π.An s₀ → ℂ) (C : ℝ),
      (∀ᶠ z in 𝓝 x, z ∈ Reg π → ‖u z‖ ≤ C ∧ AmbientGerm ℂ coords u z) →
      ∃ F : Cn m → ℂ, AnalyticAt ℂ F (coords x) ∧ ∀ᶠ z in 𝓝 x,
        ∃ᶠ w in 𝓝 z, w ∈ Reg π ∧ F (coords w) = value w.val a * u w := by
  have : IsAffine X := isAffine_of_isAffineHom t
  have : CharZero Γ(X, ⊤) := (value x.val).charZero
  obtain ⟨k,d,q,hq,fin,p,hw⟩ := LocalSheets.of_integral t ht x
  let g := t ≫ q
  have : IsFinite g := fin
  have he : Continuous coords := (E₀ m).continuous.comp (t.continuous_an ht)
  have agree : ∀ᶠ z in 𝓝 x, g.pt z.val = ((E₀ k).symm (p.base (coords z))).val := by
    filter_upwards [he.continuousAt.eventually hw] with z hz
    rw [hz]
    simp only [Function.comp_apply,Homeomorph.symm_apply_apply]
    exact Scheme.pt.pt_comp t q z.val
  obtain ⟨K,hK,hkill⟩ := diagonal_kernel _ g.finite_appTop
  refine ⟨_,hK,?_⟩
  intro u C hu
  obtain ⟨F,hF,eF⟩ := weighted_sum p he (fun z ↦ value z.val) (by
    intro a
    obtain ⟨f,hf,ef⟩ := (reps t ht x).2 (π.anOs x (X.toSpecΓ.spCoord a x.val.support))
    exact ⟨f,hf,((value_rep a x).and ef).mono fun _ h ↦ h.1.symm.trans h.2⟩) u C hu K
  refine ⟨F,hF,?_⟩
  have hr := (p.baseHol.continuousAt.comp he.continuousAt).tendsto.eventually
    (p.regular.and (p.shrink _ agree))
  filter_upwards [p.dense,eF.eventually_nhds,agree.eventually_nhds,hr.eventually_nhds,
    p.covers.eventually_nhds] with z hz hzF ha hreg hcov
  refine (mem_closure_iff_frequently.mp hz).mp ?_
  filter_upwards [hzF,ha,hreg,hcov] with w hw' hwa hwR hwc hn
  obtain ⟨i,hi⟩ := hwc hn
  obtain ⟨hR,hsep,_⟩ := hwR.1 hn
  refine ⟨hi ▸ (hR i).1,?_⟩
  rw [hw' hn, Finset.sum_eq_single i]
  · rw [hi,pair_diag]
  · intro j _ hji
    let v := p.sheet (p.base (coords w)) j
    have eq : g.pt w.val = g.pt v.val := by
      refine hwa.trans ((congrArg (fun a ↦ ((E₀ k).symm a).val) (hR j).2.symm).trans
        (hwR.2 hn j).symm)
    have ne : value w.val ≠ value v.val := by
      intro hm
      have eq' : w = v := Subtype.ext (X.toSpecΓ.pt_injective (Sp.ptEquiv.injective hm))
      exact hji (hsep (congrArg (fun a ↦ p.sep (coords a)) (hi.trans eq').symm))
    rw [hkill _ _ (by rw [value_comp,value_comp,eq]) ne,zero_mul]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim


/-- A uniform denominator works simultaneously for all bounds and all
functions, in the given coordinates. It need not be a local equation for
the singular locus. -/
def Clears (x : π.An s₀) (a : X.Os x.val.support) : Prop :=
  ∀ (u : π.An s₀ → ℂ) (C : ℝ),
    (∀ᶠ z in 𝓝 x, z ∈ Reg π → ‖u z‖ ≤ C ∧ AmbientGerm ℂ coords u z) →
    ∃ b : π.AOs x, ∀ᶠ z in 𝓝 x, ∃ᶠ w in 𝓝 z, w ∈ Reg π ∧
      (π.anHolOs x b).rep w = (π.anHolOs x (π.anOs x a)).rep w * u w

/-- A single nonzero algebraic germ clears all the bounded holomorphic functions
on the smooth locus. It is independent of both the bound and the function.
The proof works componentwise and does not use integral closedness. -/
theorem algebraic_denominator (hd : ∀ y : X, IsDomain (X.Os y)) (x : π.An s₀) :
    ∃ a : X.Os x.val.support, a ≠ 0 ∧ Clears t ht x a := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have hc := Scheme.isClopen_component hd (irreducibleComponent_mem_irreducibleComponents x.val.support)
  let U : X.Opens := ⟨irreducibleComponent x.val.support,hc.isOpen⟩
  have : IsClosedImmersion U.ι := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [U.range_ι]
    exact hc.isClosed
  have : IrreducibleSpace U := isIrreducible_iff_irreducibleSpace.mp
    (isIrreducible_irreducibleComponent (x := x.val.support))
  have : AlgebraicGeometry.IsIntegral U.toScheme := by
    apply Scheme.isIntegral_of_domain
    intro z
    have := hd (U.ι z)
    exact (RingEquiv.ofBijective _ (U.ι.bijective_mapOs_flat z)).symm.injective.isDomain _
  let j := U.ι.an (s := s₀) (π' := π) rfl
  have hj : IsOpenEmbedding j := U.ι.isOpenEmbedding_an rfl
  obtain ⟨y,hy⟩ : x ∈ range j := by
    rw [show range j = _ from U.ι.range_an_support (s := s₀) (π' := π) rfl,U.range_ι]
    exact mem_irreducibleComponent
  have ht' : (U.ι ≫ t) ≫ (Caff m ↘ Sp ℂ) = U.ι ≫ π := by rw [Category.assoc,ht]
  have he : coords ∘ j = (E₀ m) ∘ (U.ι ≫ t).an ht' := by
    funext z
    exact congrArg (E₀ m) (Subtype.ext (Scheme.pt.pt_comp U.ι t z.val).symm)
  have hr : j ⁻¹' Reg π = Reg (U.ι ≫ π) := by
    unfold Q478.Res.Glue.locus
    rw [π.smoothLocus.range_ι,(U.ι ≫ π).smoothLocus.range_ι,← Scheme.Hom.preimage_smoothLocus_eq]
    rfl
  have : IsAffine X := isAffine_of_isAffineHom t
  have : IsAffine U.toScheme := isAffine_of_isAffineHom U.ι
  obtain ⟨a,ha,h⟩ := integral_denominator _ ht' y
  obtain ⟨a',ea⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine U.ι).2 a
  have hc' : X.toSpecΓ.spCoord a' x.val.support ≠ 0 := by
    have hne := germ_ne_zero ha y.val.support
    rw [← ea] at hne
    have hraw : U.ι.rawMap (X.toSpecΓ.spCoord a') = U.toScheme.toSpecΓ.spCoord (U.ι.appTop a') := by
      rw [← Scheme.Hom.comp_spCoord, Scheme.toSpecΓ_naturality]
      exact U.toScheme.toSpecΓ.spCoord_comp_map U.ι.appTop.hom a'
    have heq := congrFun hraw y.val.support
    rw [Scheme.Hom.rawMap_apply] at heq
    have hne' := fun hh ↦ hne (heq.symm.trans hh)
    rw [← hy]
    have es : (j y).val.support = U.ι y.val.support := Scheme.pt.support_pt U.ι y.val
    rw [es]
    exact fun e ↦ hne' (by rw [e,map_zero])
  refine ⟨_,hc',?_⟩
  intro u C hu
  rw [← he,← hr] at h
  rw [← hy, ← hj.map_nhds_eq y,eventually_map] at hu
  obtain ⟨F,hF,eF⟩ := h (u ∘ j) C (by
    filter_upwards [hu] with z hz hzr
    obtain ⟨bd,f,hf,ef⟩ := hz hzr
    exact ⟨bd,f,hf,ef.comp_tendsto hj.continuous.continuousAt⟩)
  have hfx : AnalyticAt ℂ F (coords x) := by rw [← hy]; exact hF
  obtain ⟨b,hb⟩ := (reps t ht x).1 F hfx
  refine ⟨b,?_⟩
  have near : ∀ᶠ z in 𝓝 x, ∃ᶠ w in 𝓝 z, w ∈ Reg π ∧ F (coords w) = value w.val a' * u w := by
    rw [← hy, ← hj.map_nhds_eq y,eventually_map]
    filter_upwards [eF] with z hz
    rw [← hj.map_nhds_eq z,frequently_map]
    refine hz.mono fun w hw ↦ ⟨hw.1,?_⟩
    have eq : value (j w).val a' = value w.val a := by
      change value (U.ι.pt w.val) a' = _
      rw [← value_comp, RingHom.comp_apply,show U.ι.appTop.hom a' = a from ea]
    rw [eq]
    exact hw.2
  filter_upwards [near,hb.eventually_nhds,(value_rep a' x).eventually_nhds] with z hz hzb hza
  refine hz.mp ?_
  filter_upwards [hzb,hza] with w hw hw' hf
  exact ⟨hf.1,hw.trans (hf.2.trans (congrArg (· * u w) hw'.symm))⟩

include t ht in
/-- The generic test is automatic, even without normality. -/
theorem generic_of_domains (hd : ∀ y : X, IsDomain (X.Os y)) (x : π.An s₀) : GenericTest x := by
  obtain ⟨a,ha,H⟩ := algebraic_denominator t ht hd x
  intro g v hp
  obtain ⟨u,C,hu⟩ := quotient_on_regular t ht hp
  obtain ⟨b,hb⟩ := H u C (hu.mono fun _ h hz ↦ (h hz).1)
  refine ⟨a,ha,b,mul_eq_iff.mpr ?_⟩
  filter_upwards [hb, hu.eventually_nhds,(π.anHolOs x (π.anOs x a)).holAt_rep.eventually,
    (π.anHolOs x v).holAt_rep.eventually,(π.anHolOs x g).holAt_rep.eventually,
    (π.anHolOs x b).holAt_rep.eventually] with z hz hz' hza hzv hzg hzb
  apply tendsto_nhds_unique_of_frequently_eq (hza.mul hzv).continuousAt.tendsto
    (hzg.mul hzb).continuousAt.tendsto
  refine (hz.and_eventually hz').mono fun w hw ↦ ?_
  rw [(hw.2 hw.1.1).2,hw.1.2,mul_left_comm]

/-- A single fixed denominator at each singular point suffices. The witnesses
`a` and `Clears` here can be chosen *before* any removal problem is given. -/
theorem scalar_of_fixed (hn : ∀ y : X, IsDomain (X.Os y) ∧ IsIntegrallyClosed (X.Os y))
    (h : ∀ x ∉ Reg π, ∃ a, a ≠ 0 ∧ Clears t ht x a ∧ DivisorAt x a) :
    ScalarRemovable coords (Reg π) := by
  intro x u C hu
  by_cases hx : x ∈ Reg π
  · obtain ⟨v,hv,ev⟩ := (hu.self_of_nhds hx).2
    exact ⟨v,hv,ev.mono fun _ hz _ ↦ hz⟩
  obtain ⟨a,ha,H,htest⟩ := h x hx
  obtain ⟨b,hb⟩ := H u C hu
  let g := π.anHolOs x (π.anOs x a)
  have hd : ∀ᶠ z in 𝓝 x, ∃ᶠ w in 𝓝 z, g.rep w ≠ 0 :=
    dense_eval_anOs (fun y ↦ (hn y).1) ha
  have key : ∀ᶠ z in 𝓝 x, ∃ᶠ w in 𝓝 z, g.rep w ≠ 0 ∧
      (π.anHolOs x b).rep w = g.rep w * u w ∧ ‖u w‖ ≤ C := by
    filter_upwards [hd,hb.eventually_nhds,g.holAt_rep.eventually.eventually_nhds,
      hu.eventually_nhds.eventually_nhds] with z hz hzb hzg hzu
    apply frequently_frequently_nhds.mp
    refine hz.mp ?_
    filter_upwards [hzb,hzg,hzu] with w hw hg hw' hn
    refine hw.mp ?_
    filter_upwards [hg.continuousAt.eventually_ne hn,hw'] with v hv hv' hreg
    exact ⟨hv,hreg.2,(hv' hreg.1).1⟩
  have hp : BoundedPair g (π.anHolOs x b) := by
    refine ⟨hd,C,?_⟩
    filter_upwards [key,g.holAt_rep.eventually,(π.anHolOs x b).holAt_rep.eventually]
      with z hz hza hzb
    apply le_of_tendsto_of_tendsto_of_frequently hzb.continuousAt.norm.tendsto
      (tendsto_const_nhds.mul hza.continuousAt.norm.tendsto)
    refine hz.mono fun w hw ↦ ?_
    change ‖(π.anHolOs x b).rep w‖ ≤ C * ‖g.rep w‖
    rw [hw.2.1,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hw.2.2 (norm_nonneg _)
  obtain ⟨c,hc⟩ := divide_algebraic hn ha htest hp
  obtain ⟨f,hf,ef⟩ := (reps t ht x).2 c
  refine ⟨f,contMDiffAt_iff_contDiffAt.mpr hf.contDiffAt,?_⟩
  have he : Continuous coords := (E₀ m).continuous.comp (t.continuous_an ht)
  filter_upwards [key,hu,ef,(eq_mul_iff.mp hc).eventually_nhds,
    (π.anHolOs x c).holAt_rep.eventually] with z hz hzu hef hzc hcont hzR
  obtain ⟨r,hr,er⟩ := (hzu hzR).2
  have huc : ContinuousAt u z := (hr.continuousAt.comp he.continuousAt).congr er.symm
  refine Eq.trans ?_ hef
  apply tendsto_nhds_unique_of_frequently_eq huc.tendsto hcont.continuousAt.tendsto
  exact (hz.and_eventually hzc).mono fun _ hw ↦ mul_left_cancel₀ hw.1.1
    (hw.1.2.1.symm.trans hw.2)

/-- Only height-one primes containing the algebraic denominator need be tested. -/
theorem scalar_iff_divisor (hn : ∀ y : X, IsDomain (X.Os y) ∧ IsIntegrallyClosed (X.Os y)) :
    ScalarRemovable coords (Reg π) ↔ ∀ x ∉ Reg π, DivisorTest x := by
  refine ⟨fun hs x _ ↦ divisor_of_scalar t ht (fun y ↦ (hn y).1) hs x,?_⟩
  intro h
  apply scalar_of_fixed t ht hn
  intro x hx
  obtain ⟨a,ha,hc⟩ := algebraic_denominator t ht (fun y ↦ (hn y).1) x
  exact ⟨a,ha,hc,h x hx a ha⟩

end AlgebraicDenominator

#print axioms algebraic_denominator
#print axioms generic_of_domains
#print axioms scalar_of_fixed
#print axioms scalar_iff_divisor
/-! ## Reduction to *reduced* prime divisors

If `b` fails to be divisible by `a`, a minimal prime of the multiplier ideal
in codimension one is an annihilator `J : c`. Multiplication by a uniformizer
therefore produces a quotient `v` with a nonzero class on the reduced divisor.
This strips off arbitrary multiplicities without any analytic differentiation.
-/
section Residue
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]

omit [IsNoetherianRing A] [IsIntegrallyClosed A] in
private theorem minimal_of_height_one {a : A} {J p : Ideal A} [hp : p.IsPrime]
    (ha : a ≠ 0) (haJ : a ∈ J) (hJ : J ≤ p) (ht : p.height = 1) : p ∈ J.minimalPrimes := by
  refine ⟨⟨hp,hJ⟩,?_⟩
  rintro q ⟨hq,hJq⟩ hqp
  by_contra hne
  have htq := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge hqp hne)
  have he : q.height ≤ 0 := (ENat.add_le_add_iff_right (k := 1) (by simp)).mp
    (by rw [zero_add]; exact htq.trans_eq ht)
  exact ha ((Ideal.height_eq_zero_iff_eq_bot.mp (bot_unique he)).le (hJq haJ))

/-- The only primes inspected by `DivisorAt`. -/
def factors (a : A) : Set (Ideal A) := {p | p.IsPrime ∧ p.height = 1 ∧ a ∈ p}

omit [IsIntegrallyClosed A] in
theorem finite_factors {a : A} (ha : a ≠ 0) : (factors a).Finite := by
  apply (Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {a})).subset
  rintro p ⟨hp,ht,hm⟩
  exact minimal_of_height_one ha (Ideal.mem_span_singleton_self a)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)) ht

private theorem uniformizer (p : Ideal A) [p.IsPrime] (ht : p.height = 1) :
    ∃ r ∈ p, r ≠ 0 ∧ ∀ u ∈ p, ∃ s ∉ p, r ∣ s * u := by
  let L := Localization.AtPrime p
  have : Ring.KrullDimLE 1 L := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height p, ht]
    simp
  have : Ring.DimensionLEOne L :=
    ⟨fun {q} ↦ Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹_› q⟩
  have : IsIntegrallyClosed L := isIntegrallyClosed_of_isLocalization L _
    p.primeCompl_le_nonZeroDivisors
  have : IsDedekindRing L := ⟨⟩
  have : IsDedekindDomain L := ⟨⟩
  have := IsDedekindDomain.isPrincipalIdealRing L
  let f := algebraMap A L
  obtain ⟨z,hz⟩ := Submodule.IsPrincipal.principal (p.map f)
  have hm : z ∈ p.map f := hz.symm ▸ Ideal.mem_span_singleton_self z
  obtain ⟨⟨r,t⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl L).mp hm
  have hd (u : A) (hu : u ∈ p) : f r ∣ f u := by
    have h : z ∣ f u := by
      rw [← Ideal.mem_span_singleton]
      change f u ∈ L ∙ z
      rw [← hz]
      exact Ideal.mem_map_of_mem f hu
    change z * f t = f r at he
    rw [← he]
    obtain ⟨v,hv⟩ := h
    exact (IsLocalization.map_units L t).dvd_mul_right.mp
      (by change z * f t ∣ f u * f t; rw [hv,mul_right_comm]; exact dvd_mul_right _ _)
  refine ⟨r,r.property,?_,?_⟩
  · intro h0
    apply Ideal.ne_bot_of_height_eq_one ht
    apply bot_unique
    intro u hu
    have h := hd u hu
    rw [h0,map_zero,zero_dvd_iff] at h
    exact (map_eq_zero_iff _ (IsLocalization.injective L p.primeCompl_le_nonZeroDivisors)).mp h
  intro u hu
  have h : f u ∈ (Ideal.span {(r : A)}).map f := by
    rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
    exact hd u hu
  obtain ⟨s,hs,hsu⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl L _ _).mp h
  exact ⟨s,hs,Ideal.mem_span_singleton.mp hsu⟩

omit [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] in
private theorem clear_prime (p : Ideal A) [hp : p.IsPrime] (r : A)
    (hr : ∀ u ∈ p, ∃ s ∉ p, r ∣ s * u) {v : B} (hv : v ∈ p.map (algebraMap A B)) :
    ∃ s ∉ p, algebraMap A B r ∣ algebraMap A B s * v := by
  let f := algebraMap A B
  let I : Ideal B := {
    carrier := {z | ∃ s ∉ p, f r ∣ f s * z}
    zero_mem' := ⟨1,hp.one_notMem,by simp⟩
    add_mem' := by
      rintro u w ⟨s,hs,hu⟩ ⟨t,ht,hw⟩
      refine ⟨s*t,hp.mul_notMem hs ht,?_⟩
      rw [map_mul,mul_add,mul_assoc,mul_assoc,mul_left_comm (f s) (f t) u]
      exact dvd_add (hu.mul_left _) (hw.mul_left _)
    smul_mem' := by
      rintro c u ⟨s,hs,hu⟩
      refine ⟨s,hs,?_⟩
      rw [smul_eq_mul,mul_left_comm]
      exact hu.mul_left _ }
  have h : p.map f ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro u hu
    obtain ⟨s,hs,h⟩ := hr u hu
    exact ⟨s,hs,by rw [← map_mul]; exact map_dvd f h⟩
  exact h hv

/-- A failure of division by an algebraic element yields a nonzero residue
on a *reduced* height-one slice. The multiplier `t` vanishes on that slice. -/
theorem residue_of_not_dvd [Module.Flat A B] {a : A} (ha : a ≠ 0) {b : B}
    (h : ¬ algebraMap A B a ∣ b) :
    ∃ p : Ideal A, p.IsPrime ∧ p.height = 1 ∧ a ∈ p ∧
      ∃ t ∈ p, t ≠ 0 ∧ ∃ v : B, algebraMap A B t * b = algebraMap A B a * v ∧
        v ∉ p.map (algebraMap A B) := by
  let f := algebraMap A B
  let J := ((Ideal.span {f a}).restrictScalars A).colon {b}
  have mem (s : A) : s ∈ J ↔ f a ∣ f s * b := by
    rw [Submodule.mem_colon_singleton,Submodule.restrictScalars_mem,Ideal.mem_span_singleton,
      Algebra.smul_def]
  have haJ : a ∈ J := (mem a).mpr (dvd_mul_right _ _)
  have reg : IsLeftRegular (f a) := by
    intro _ _ eq
    apply (smul_right_inj ha).mp
    rwa [Algebra.smul_def,Algebra.smul_def]
  rw [dvd_iff_height_one (A := A) reg] at h
  push Not at h
  obtain ⟨p,hp,ht,hn⟩ := h
  have hJ : J ≤ p := fun s hs ↦ by
    by_contra hsp
    exact hn s hsp (by rw [Algebra.smul_def]; exact (mem s).mp hs)
  have hap := hJ haJ
  have ht' : p.height = 1 := ht.antisymm (Order.one_le_iff_ne_zero.mpr
    fun he ↦ ha ((Ideal.height_eq_zero_iff_eq_bot.mp he).le hap))
  have hmin : p ∈ (J.colon {(1 : A)}).minimalPrimes := by
    have e : J.colon {(1 : A)} = J := by ext; simp [Submodule.mem_colon_singleton]
    rw [e]
    exact minimal_of_height_one ha haJ hJ ht'
  obtain ⟨c,hc⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes hmin
  have colon (s : A) : s ∈ p ↔ s * c ∈ J := by rw [hc,Submodule.mem_colon_singleton]; rfl
  have hc0 : c ≠ 0 := fun he ↦ hp.one_notMem ((colon 1).mpr (by simp [he]))
  obtain ⟨r,hr,hr0,hd⟩ := uniformizer p ht'
  obtain ⟨v,hv⟩ := (mem _).mp ((colon r).mp hr)
  refine ⟨p,hp,ht',hap,r*c,p.mul_mem_right c hr,mul_ne_zero hr0 hc0,v,hv,?_⟩
  intro hmem
  obtain ⟨s,hs,w,hw⟩ := clear_prime p r hd hmem
  apply hs
  apply (colon s).mpr
  refine (mem _).mpr ⟨w,?_⟩
  apply (smul_right_inj hr0).mp
  rw [Algebra.smul_def,Algebra.smul_def]
  change f r * (f (s * c) * b) = f r * (f a * w)
  change f s * v = f r * w at hw
  calc
    _ = f s * (f (r * c) * b) := by rw [map_mul,map_mul]; ring
    _ = _ := by rw [hv,mul_left_comm (f s) (f a),hw,mul_left_comm]

end Residue

#print axioms residue_of_not_dvd

section Slices

/-- Only one closed model for the specified prime germ is needed. -/
def FaithfulAlong (x : π.An s₀) (p : Ideal (X.Os x.val.support)) : Prop :=
  ∃ (Y : Scheme.{0}) (f : Y ⟶ X), IsClosedImmersion f ∧
    ∃ y : (f ≫ π).An s₀, f.an rfl y = x ∧ f.ker.stalk x.val.support = p ∧
      Function.Injective ((f ≫ π).anHolOs y)

/-- Faithfulness of pointwise evaluation on singular *prime divisor germs*.
The ambient analytic stalk is not among the hypotheses. The section to be
tested is an ordinary analytic germ on the slice, with no growth, division,
extension, or normality requirement on the slice. -/
def SliceFaithful (x : π.An s₀) : Prop :=
  ∀ {Y : Scheme.{0}} (i : Y ⟶ X), [IsClosedImmersion i] → ∀ y : (i ≫ π).An s₀,
    i.an rfl y = x → IsDomain (Y.Os y.val.support) →
    (RingHom.ker (i.mapOs y.val.support)).height = 1 → ¬ (i ≫ π).SmoothAt y.val.support →
    Function.Injective ((i ≫ π).anHolOs y)

omit [LocallyOfFinitePresentation π] in
private theorem restrict_rep {Y : Scheme.{0}} (i : Y ⟶ X) (y : (i ≫ π).An s₀)
    (b : π.AOs (i.an rfl y)) :
    (i ≫ π).anHolOs y (i.anMapOs rfl y b) =
      holGerm y ((π.anHolOs (i.an rfl y) b).rep ∘ i.an rfl) := by
  let g := i.an (π' := π) (s := s₀) rfl
  have hg : HolAt g y := i.regAt_an rfl y
  have eq : (i ≫ π).anHolOs y (i.anMapOs rfl y b) =
      HolOs.pull g hg (π.anHolOs (g y) b) :=
    DFunLike.congr_fun (i.anHolOs_naturality (ρ := π) (𝟙 _) (Category.comp_id _).symm
      (Scheme.pt.pt_id s₀) y) b
  rw [eq,← HolOs.pull_holGerm g hg (π.anHolOs (g y) b).holAt_rep,HolOs.holGerm_rep]

omit [LocallyOfFinitePresentation π] in
private theorem restrict_zero {Y : Scheme.{0}} (i : Y ⟶ X) (y : (i ≫ π).An s₀)
    {d v : π.AOs (i.an rfl y)} (h : BoundedPair (π.anHolOs _ d) (π.anHolOs _ v))
    (hd : i.anMapOs rfl y d = 0) : (i ≫ π).anHolOs y (i.anMapOs rfl y v) = 0 := by
  let g := i.an (π' := π) (s := s₀) rfl
  have hg : HolAt g y := i.regAt_an rfl y
  have hz := restrict_rep i y d
  rw [hd,map_zero,eq_comm,holGerm_eq_zero_iff ((π.anHolOs _ d).holAt_rep.comp hg)] at hz
  rw [restrict_rep,holGerm_eq_zero_iff ((π.anHolOs _ v).holAt_rep.comp hg)]
  obtain ⟨C,hC⟩ := h.2
  filter_upwards [hz,hg.continuousAt.eventually hC] with w hw hb
  change (π.anHolOs _ d).rep (g w) = 0 at hw
  rw [hw,norm_zero,mul_zero,norm_le_zero_iff] at hb
  exact hb

omit [LocallyOfFinitePresentation π] in
/-- Supply a closed model of an arbitrary prime divisor using the algebraic
stalk, and discharge the smooth case by the smooth comparison theorem. -/
theorem SliceFaithful.along [QuasiSeparatedSpace X] (hf : SliceFaithful x)
    (p : Ideal (X.Os x.val.support)) [hp : p.IsPrime] (ht : p.height = 1) :
    FaithfulAlong x p := by
  obtain ⟨J,hJ⟩ := Scheme.IdealSheafData.exists_stalk_qs _ p
  have he : J.eval x.val = ⊥ := (Ideal.eq_bot_or_top _).resolve_right (by
    rw [← Ne.eq_def,J.eval_ne_top_iff,J.mem_support_iff_stalk_le,hJ]
    exact IsLocalRing.le_maximalIdeal hp.ne_top)
  obtain ⟨w,ew⟩ := (J.eval_eq_bot_iff_exists _).mp he
  let i := J.subschemeι
  let z : (i ≫ π).An s₀ := ⟨w,(Scheme.pt.pt_comp _ _ _).trans (by rw [ew]; exact x.property)⟩
  obtain ⟨Y,f,hi,y,rfl,hker⟩ : ∃ (Y : Scheme.{0}) (f : Y ⟶ X), IsClosedImmersion f ∧
      ∃ y : (f ≫ π).An s₀, f.an rfl y = x ∧ f.ker.stalk x.val.support = p :=
    ⟨_,i,inferInstance,z,Subtype.ext ew,by unfold i; rwa [J.ker_subschemeι]⟩
  have hk : RingHom.ker (f.mapOs y.val.support) = p := (f.stalk_ker _).symm.trans hker
  have hs : Function.Surjective (f.mapOs y.val.support) := f.stalkMap_surjective _
  have hk' : (RingHom.ker (f.mapOs y.val.support)).IsPrime := hk.symm ▸ hp
  have dom : IsDomain (Y.Os y.val.support) :=
    (RingHom.quotientKerEquivOfSurjective hs).symm.injective.isDomain _
  have inj : Function.Injective ((f ≫ π).anHolOs y) := by
    by_cases hsm : (f ≫ π).SmoothAt y.val.support
    · exact hsm.bijective_anHolOs.1
    exact hf f y rfl dom (by rw [hk]; exact ht) hsm
  exact ⟨Y,f,hi,y,rfl,hker,inj⟩

omit [LocallyOfFinitePresentation π] in
/-- On a reduced prime slice, vanishing of the restricted function implies
membership in the extended prime, if evaluation is faithful on the slice. -/
theorem mem_map_of_bounded {p : Ideal (X.Os x.val.support)} (hf : FaithfulAlong x p)
    {t : X.Os x.val.support} (hm : t ∈ p) {v : π.AOs x}
    (h : BoundedPair (π.anHolOs x (π.anOs x t)) (π.anHolOs x v)) :
    v ∈ p.map (π.anOs x) := by
  obtain ⟨Y,f,hi,y,rfl,hker,inj⟩ := hf
  have hk : RingHom.ker (f.mapOs y.val.support) = p := (f.stalk_ker _).symm.trans hker
  have hs : Function.Surjective (f.mapOs y.val.support) := f.stalkMap_surjective _
  have hv := restrict_zero f y h (by
    have he : f.mapOs y.val.support t = 0 := by rw [← RingHom.mem_ker,hk]; exact hm
    rw [f.anMapOs_anOs,he,map_zero])
  rw [← hk, ← f.anMapOs_ker rfl y hs, RingHom.mem_ker]
  exact inj (hv.trans (map_zero _).symm)

/-- Under the slice criterion one obtains actual division in the analytic
local ring, not just division after evaluation. -/
theorem dvd_of_faithfulAlong
    (hn : ∀ y : X, IsDomain (X.Os y) ∧ IsIntegrallyClosed (X.Os y))
    {a : X.Os x.val.support} (ha : a ≠ 0) (hf : ∀ p ∈ factors a, FaithfulAlong x p)
    {b : π.AOs x}
    (h : BoundedPair (π.anHolOs x (π.anOs x a)) (π.anHolOs x b)) : π.anOs x a ∣ b := by
  obtain ⟨_,_⟩ := hn x.val.support
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  let := (π.anOs x).toAlgebra
  have : Module.Flat (X.Os x.val.support) (π.AOs x) := π.flat_anOs x
  by_contra hne
  obtain ⟨p,hp,ht,hap,t,hm,ht0,v,hv,hv'⟩ := residue_of_not_dvd (b := b) ha hne
  apply hv'
  apply mem_map_of_bounded (hf p ⟨hp,ht,hap⟩) hm
  apply h.change_fraction (dense_eval_anOs (fun z ↦ (hn z).1) ht0)
  rw [← map_mul,← map_mul]
  exact congrArg (π.anHolOs x) hv

theorem divisorAt_of_faithfulAlong
    (hn : ∀ y : X, IsDomain (X.Os y) ∧ IsIntegrallyClosed (X.Os y))
    {a : X.Os x.val.support} (ha : a ≠ 0) (hf : ∀ p ∈ factors a, FaithfulAlong x p) :
    DivisorAt x a := by
  intro b h
  refine ⟨b,rfl,?_⟩
  intro p hp _ _ _
  exact ⟨1,hp.one_notMem,by rw [map_one,one_mul]; exact dvd_of_faithfulAlong hn ha hf h⟩

theorem divisor_of_sliceFaithful [QuasiSeparatedSpace X]
    (hn : ∀ y : X, IsDomain (X.Os y) ∧ IsIntegrallyClosed (X.Os y))
    (hf : SliceFaithful x) : DivisorTest x := by
  intro a ha
  apply divisorAt_of_faithfulAlong hn ha
  rintro p ⟨hp,ht,_⟩
  exact hf.along p ht

variable (t : X ⟶ Caff m) [IsClosedImmersion t] (ht : t ≫ (Caff m ↘ Sp ℂ) = π)
local notation "coords" => ((E₀ m) ∘ t.an ht)

/-- There is one fixed nonzero algebraic denominator per point. For each
singular point, only its finitely many prime factors are tested. The middle
clause is an equivalence; the last, about evaluation on reduced slices,
is only a sufficient condition. Neither criterion uses a completion. -/
theorem finite_divisor_criterion
    (hn : ∀ y : X, IsDomain (X.Os y) ∧ IsIntegrallyClosed (X.Os y)) :
    ∃ a : ∀ x : π.An s₀, X.Os x.val.support,
      (∀ x, a x ≠ 0 ∧ Clears t ht x (a x) ∧ (factors (a x)).Finite) ∧
      (ScalarRemovable coords (Reg π) ↔ ∀ x ∉ Reg π, DivisorAt x (a x)) ∧
      ((∀ x ∉ Reg π, ∀ p ∈ factors (a x), FaithfulAlong x p) →
        ScalarRemovable coords (Reg π)) := by
  choose a ha hc using algebraic_denominator t ht (fun y ↦ (hn y).1)
  have H : ScalarRemovable coords (Reg π) ↔ ∀ x ∉ Reg π, DivisorAt x (a x) := by
    refine ⟨fun hs x hx ↦ (scalar_iff_divisor t ht hn).mp hs x hx _ (ha x),?_⟩
    exact fun h ↦ scalar_of_fixed t ht hn fun x hx ↦ ⟨a x,ha x,hc x,h x hx⟩
  refine ⟨a,?_,H,fun hf ↦ H.mpr fun x hx ↦ divisorAt_of_faithfulAlong hn (ha x) (hf x hx)⟩
  intro x
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have := (hn x.val.support).1
  exact ⟨ha x,hc x,finite_factors (ha x)⟩

end Slices

#print axioms finite_factors
#print axioms SliceFaithful.along
#print axioms mem_map_of_bounded
#print axioms dvd_of_faithfulAlong
#print axioms divisorAt_of_faithfulAlong
#print axioms divisor_of_sliceFaithful
#print axioms finite_divisor_criterion

section Applications
variable {R : Atlas (Sp ℂ)} {Z : Scheme.{0}}

/-- The original §6 removal statement, on the given (possibly smaller) dense
smooth open, from the height-one criterion. No hypothesis on completions. -/
theorem removal_of_divisor (I : ComplexAtlas R) [IsAffine R.U]
    {j : Z ⟶ I.obj.X} [IsOpenImmersion j] (hj : Smooth (j ≫ I.obj.π)) (hd : DenseRange j)
    (hn : ∀ y : I.obj.X, IsDomain (I.obj.X.Os y) ∧ IsIntegrallyClosed (I.obj.X.Os y))
    (hv : ∀ x ∉ Isolated.regular I, DivisorTest (π := I.obj.π) x) :
    ∃ (m : ℕ) (e : I.obj.ratPt → Cn m),
      Ambient e (locus j I.obj.π s₀) ∧ ScalarRemovable e (locus j I.obj.π s₀) := by
  have : IsSFT I.obj.π := I.objFT
  have : LocallyOfFinitePresentation I.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨m,t,ht,_⟩ := Isolated.affine_coordinates I
  have sm : Smooth (I.obj.π.smoothLocus.ι ≫ I.obj.π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  exact ⟨m,_,removable_of_smoothLocus hj hd (affine_ambient sm t ht)
    ((scalar_iff_divisor t ht hn).mpr hv)⟩

/-- A sufficient input purely about evaluation of ordinary analytic functions
on singular prime divisors through singular points of the atlas. -/
theorem removal_of_sliceFaithful (I : ComplexAtlas R) [IsAffine R.U]
    {j : Z ⟶ I.obj.X} [IsOpenImmersion j] (hj : Smooth (j ≫ I.obj.π)) (hd : DenseRange j)
    (hn : ∀ y : I.obj.X, IsDomain (I.obj.X.Os y) ∧ IsIntegrallyClosed (I.obj.X.Os y))
    (hf : ∀ x ∉ Isolated.regular I, SliceFaithful (π := I.obj.π) x) :
    ∃ (m : ℕ) (e : I.obj.ratPt → Cn m),
      Ambient e (locus j I.obj.π s₀) ∧ ScalarRemovable e (locus j I.obj.π s₀) := by
  have : IsSFT I.obj.π := I.objFT
  have : LocallyOfFinitePresentation I.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsAffine I.obj.X := ‹IsAffine R.U›
  exact removal_of_divisor I hj hd hn fun x hx ↦ divisor_of_sliceFaithful hn (hf x hx)

end Applications

#print axioms removal_of_divisor
#print axioms removal_of_sliceFaithful

end Positive.TheoremSix.LocalAnalytic
