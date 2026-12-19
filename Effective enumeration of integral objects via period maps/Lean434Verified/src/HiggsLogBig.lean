import HiggsLogPullback
import BigPeriod
import FamilyImmersion
import SelectedFrame
import OAI.NumberTheory.Transcendence.Geo.An.Affine

/-! # Local period coordinates and bigness on a single logarithmic model

All geometric data in this file live on one smooth compactification. The
passage to other models is the independent logarithmic pullback theorem.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
namespace Higgs
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {X : Type} [TopologicalSpace X] [Plots X] {A : Set X} {q : X → Flag M}
  {n : ℕ} {T : SchFT ℂ} {D : Set T.X} {liesOver : X → T.X.pt ℂ → Prop}

/-- Full differential rank gives an actual neighbourhood of injectivity,
including when the target of the differential has larger dimension. -/
private theorem local_inj {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] {f : Cn n → P} {z : Cn n}
    (ha : AnalyticAt ℂ f z) (hi : Function.Injective (fderiv ℂ f z)) :
    ∃ W : Set (Cn n), IsOpen W ∧ z ∈ W ∧ Set.InjOn f W := by
  obtain ⟨L,hL⟩ := imm_inverse (fderiv ℂ f z)
  have hc : ContDiffAt ℂ 1 (L ∘ f) z := L.contDiff.contDiffAt.comp z ha.contDiffAt
  have hd : HasFDerivAt (L ∘ f) (ContinuousLinearEquiv.refl ℂ (Cn n) : Cn n →L[ℂ] Cn n) z := by
    have he : L.comp (fderiv ℂ f z) = ContinuousLinearMap.id ℂ (Cn n) := by
      exact ContinuousLinearMap.ext fun v => hi (hL v)
    have hcomp := L.hasFDerivAt.comp z ha.differentiableAt.hasFDerivAt
    rw [he] at hcomp
    exact hcomp
  let e := hc.toOpenPartialHomeomorph (L ∘ f) hd one_ne_zero
  refine ⟨e.source,e.open_source,hc.mem_toOpenPartialHomeomorph_source hd one_ne_zero,?_⟩
  intro x hx y hy he
  exact e.injOn hx hy (congrArg L he)

/-- In every nonempty coordinate open in the horizontal immersion locus
there is a nonempty open on which the actual period flags separate points. -/
theorem exists_injOn_flags (hh : ChartHorizontal A q) (hi : ChartImmersion A q)
    (c : Analytic.Chart X (Cn n)) {U : Set (Cn n)} (ho : IsOpen U) (hne : U.Nonempty)
    (hu : U ⊆ c.target ∩ c.symm ⁻¹' A) :
    ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧ Set.InjOn (q ∘ c.symm) W := by
  obtain ⟨y,hy⟩ := hne
  obtain ⟨z,hz,hc,hz'⟩ := mem_closure_iff.mp ((hi c).2 (hu hy)) U ho hy
  let F := q ∘ c.symm
  have h : Horizontal (fun w => (F w).fil) z := hh c z hc.1 hc.2
  have hi' : Function.Injective (fderiv ℂ (fun w => (F z).chart (F w)) z) := by
    intro v u hv
    have hmem := (h.invisible_iff (F z).mem_hood (v-u)).mpr (by rw [map_sub,hv,sub_self])
    change invisible (fun w => (F w).fil) z = ⊥ at hz'
    rw [hz',Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  obtain ⟨W,hw,hzW,hin⟩ := local_inj (h.analyticAt_chart (F z).mem_hood) hi'
  exact ⟨U ∩ W,Set.inter_subset_left,ho.inter hw,⟨z,hz,hzW⟩,
    fun _ hx _ hy he => hin hx.2 hy.2 (congrArg (F z).chart he)⟩

/-- Only the flag values of local fibres are required to form a countable set.
This allows, in particular, a different countable orbit at every point. -/
def FlagFibres {P : Type} (F : Cn n → Flag M) (g : Cn n → P) (U : Set (Cn n)) : Prop :=
  ∀ x ∈ U, ∃ W ∈ 𝓝 x, (F '' {y | y ∈ U ∩ W ∧ g y = g x}).Countable

theorem exists_inj_deriv_of_flags {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] {g : Cn n → P} (hh : ChartHorizontal A q) (hi : ChartImmersion A q)
    {c : Analytic.Chart X (Cn n)} {U : Set (Cn n)} (ho : IsOpen U) (hne : U.Nonempty)
    (hu : U ⊆ c.target ∩ c.symm ⁻¹' A) (ha : ∀ x ∈ U, AnalyticAt ℂ g x)
    (hf : FlagFibres (q ∘ c.symm) g U) : ∃ x ∈ U, Function.Injective (fderiv ℂ g x) := by
  obtain ⟨W,hw,ow,nw,hin⟩ := exists_injOn_flags hh hi c ho hne hu
  have hl : ∀ x ∈ W, Light.At g x := by
    intro x hx
    obtain ⟨R,hr,hct⟩ := hf x (hw hx)
    refine ⟨W ∩ R,inter_mem (ow.mem_nhds hx) hr,Set.Countable.isTotallyDisconnected ?_⟩
    refine Set.MapsTo.countable_of_injOn (f := q ∘ c.symm) ?_ ?_ hct
    · intro y hy
      exact ⟨y,⟨⟨hw hy.1.1,hy.1.2⟩,hy.2⟩,rfl⟩
    · exact hin.mono (fun _ hy => hy.1.1)
  obtain ⟨x,hx,hg⟩ := Light.immersion_exists ow nw (fun x hx => (ha x (hw hx)).contDiffAt) hl
  exact ⟨x,hw hx,hg⟩

/-- Sections of a single power on the selected compactification, evaluated
on a chart of the given period map. No differential test on ratios. -/
def FlagRatios (A : Set X) (q : X → Flag M) (T : SchFT ℂ) (H : T.X.Line)
    (liesOver : X → T.X.pt ℂ → Prop) : Prop :=
  ∃ (d : ℕ) (_ : 0 < d) (s : T.X.Raw) (_ : (H ^ d).Reg s) (m : ℕ) (t : Fin m → T.X.Raw)
    (_ : ∀ i, (H ^ d).Reg (t i)) (c : Analytic.Chart X (Cn (dim T.X)))
    (U : Set (Cn (dim T.X))) (u : Cn (dim T.X) → T.ratPt),
    IsOpen U ∧ U.Nonempty ∧ U ⊆ c.target ∩ c.symm ⁻¹' A ∧
    (∀ z ∈ U, liesOver (c.symm z) (u z).val ∧ (u z).val.eval s ≠ 0) ∧
    (∀ z ∈ U, AnalyticAt ℂ (fun y i => (u y).val.eval (t i) / (u y).val.eval s) z) ∧
    FlagFibres (q ∘ c.symm) (fun y i => (u y).val.eval (t i) / (u y).val.eval s) U

section Columns
variable {Z : Scheme.{0}} {P N : ModSh.{0,0,0} Z.𝒪} {ω : P.Hom N} {x : Z.pt ℂ}
    {k : ℕ} {b : Basis (Fin n) (Z.Os x.support) (N x.support)}
    {a : Fin k → P x.support} {R : Fin k → V →ₗ[ℂ] V}
    {F : Cn n → Flag M} {z : Cn n}

/-- Among the *specified* columns in the period comparison there is a
basis over the local ring at each immersive point. No freeness of the
source, bound on its rank, or spanning assumption on the columns. -/
theorem GraphFormula.basis (hf : GraphFormula F z x ω b a R)
    (hh : Horizontal (fun w => (F w).fil) z) (hi : invisible (fun w => (F w).fil) z = ⊥) :
    ∃ (j : Fin n → Fin k) (e : Basis (Fin n) (Z.Os x.support) (N x.support)),
      Function.Injective j ∧ ∀ i, e i = ω x.support (a (j i)) := by
  let := x.evalOs.toAlgebra
  have : IsLocalHom (algebraMap (Z.Os x.support) ℂ) := inferInstanceAs (IsLocalHom x.evalOs)
  let := Module.Finite.of_basis b
  let := Module.Free.of_basis b
  let := Module.finitePresentation_of_projective (Z.Os x.support) (N x.support)
  obtain ⟨T,hT,_⟩ := exists_degreeLift hh (univ_mem : (Set.univ : Set (Cn n)) ∈ 𝓝 z)
  have hspan : Submodule.span (Z.Os x.support) (Set.range (ω x.support ∘ a)) = ⊤ := by
    apply IsLocalRing.span_eq_top_of_dual_field (A := Z.Os x.support) (K := ℂ)
    intro δ hd
    let u : Cn n := fun j => δ (b j)
    have hu : u ∈ invisible (fun w => (F w).fil) z := by
      apply hT.invisible_of_derivative hh
      intro p v hv
      have he := (hf.degreeFormula hh hT).apply u p v hv
      have h0 (i : Fin k) : readForm (N := N) x b (ω x.support (a i)) u = 0 := by
        have ht := hd i
        change δ (ω x.support (a i)) = 0 at ht
        rw [← ht]
        let m := ω x.support (a i)
        change readForm (N := N) x b m u = δ m
        conv => rhs; rw [← b.sum_repr m,map_sum]
        exact Finset.sum_congr rfl fun j _ => (map_smul δ _ _).symm
      simpa only [h0,zero_smul,Finset.sum_const_zero,sub_zero] using he
    rw [hi,Submodule.mem_bot] at hu
    exact b.ext fun j => congrFun hu j
  obtain ⟨ι,t,c,hc⟩ := Module.exists_basis_of_span_of_flat _ hspan
  let e := b.indexEquiv c
  refine ⟨t ∘ e,c.reindex e.symm,?_,?_⟩
  · intro i j hij
    apply e.injective
    exact c.injective ((hc _).trans ((congrArg (ω x.support ∘ a) hij).trans (hc _).symm))
  · intro i
    simpa only [Basis.reindex_apply,Equiv.symm_symm,Function.comp_apply] using hc (e i)

/-- A frame selected by the period differential gives a unit maximal minor.
The columns chosen in this way need not generate the source. -/
theorem GraphFormula.unit_minor (hf : GraphFormula F z x ω b a R)
    (hh : Horizontal (fun w => (F w).fil) z) (hi : invisible (fun w => (F w).fil) z = ⊥)
    (hn : N.VBOfRank n) : ∃ j : Fin n → Fin k, Function.Injective j ∧
      IsUnit (hn.volume x.support (fun i => ω x.support (a (j i)))) := by
  obtain ⟨j,e,hj,he⟩ := hf.basis hh hi
  refine ⟨j,hj,?_⟩
  rw [← funext he]
  exact hn.isUnit_volume_basis e

end Columns

variable [IsIntegral T.X]

theorem FlagRatios.big [IsProjective T.π] {H : T.X.Line} (hr : FlagRatios A q T H liesOver)
    (hh : ChartHorizontal A q) (hi : ChartImmersion A q) : Big H := by
  obtain ⟨d,hd,s,hs,m,t,ht,c,U,u,ho,hn,hu,he,ha,hf⟩ := hr
  let g := fun (y : Cn (dim T.X)) i => (u y).val.eval (t i) / (u y).val.eval s
  obtain ⟨z,hz,hj⟩ := exists_inj_deriv_of_flags (g := g) hh hi (c := c) ho hn hu ha hf
  obtain ⟨j,_,hsur⟩ := project_minor (show finrank ℂ (Cn (dim T.X)) = dim T.X by
    rw [Module.finrank_pi,Fintype.card_fin]) (fderiv ℂ g z).toLinearMap hj
  let P : (Fin m → ℂ) →L[ℂ] (Fin (dim T.X) → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (j i)
  have hag : AnalyticAt ℂ g z := ha z hz
  have := IsProjective.isProper T.π
  refine big_from_chart T.π H d hd s hs (t ∘ j) (fun i => ht _) (fun y => (u y).val) z ?_ ?_ ?_
  · filter_upwards [ho.mem_nhds hz] with y hy using ⟨(u y).property,(he y hy).2⟩
  · exact (P.analyticAt _).comp hag
  · change Function.Surjective (fderiv ℂ (P ∘ g) z)
    rw [(P.hasFDerivAt.comp z hag.differentiableAt.hasFDerivAt).fderiv]
    exact hsur

variable {E : ModSh.{0,0,0} T.X.𝒪} {C : Grading (logCotangent T.π D) E}

/-- A single nonzero form on the kernel with strictly smaller exponent in the Hodge
weight suffices. No rank bound or comparison exponent across models. -/
theorem ChartComparison.big_log_of_form [Smooth T.π] (hD : SNC T.π D)
    (hf : ChartComparison A q (dim T.X) C.contraction liesOver)
    (hh : ChartHorizontal A q) (hi : ChartImmersion A q)
    {d b : ℕ} (hb : b < d)
    (φ : KernelForm C.contraction.ker.mod (C.rank - dim T.X) d (C.weight ^ b))
    {x : T.X} (hx : φ x ≠ 0) (hW : Big C.weight) : Big (logCanonical T.π D) := by
  have hn := sncn_of_dim hD
  have hr := hf.residual T.π hh hi hn.logCot φ (φ.generic_of_stalk hx)
  let N := logCotangent T.π D
  have he : Eff (N.detLine ^ d / C.weight ^ (d-b)) := by
    rw [show C.weight ^ d = C.weight ^ b * C.weight ^ (d-b) by
      rw [← pow_add,Nat.add_sub_of_le hb.le], div_mul_eq_div_div, ← mul_div_assoc,
      ← mul_div_assoc, mul_div_cancel_left] at hr
    exact hr
  apply hn.logCanonical_iso.big_iff.mpr
  apply (big_pow_iff (show 0 < d by omega)).mp
  simpa only [mul_div_cancel] using (hW.pow (Nat.sub_pos_of_lt hb)).mul_eff he

/-- With a full-dimensional bundle of selected Higgs columns the kernel
and all slope estimates disappear. -/
theorem ChartComparison.big_log_of_columns (hD : SNC T.π D)
    {U : ModSh.{0,0,0} T.X.𝒪} {ψ : U.Hom (logCotangent T.π D)}
    (hf : ChartComparison A q (dim T.X) ψ liesOver)
    (hh : ChartHorizontal A q) (hi : ChartImmersion A q)
    (hu : U.VBOfRank (dim T.X)) (hw : Big U.detLine) : Big (logCanonical T.π D) := by
  have hn := sncn_of_dim hD
  have inj : Function.Injective (ψ (genericPoint T.X)) :=
    ChartComparison.injective (ψ := ModSh.Hom.id _) (φ := ψ) hf hh hi hu hn.logCot
  exact LogDifferential.big_logCanonical_of_injective hn hu ψ inj hw

section Minors
variable {k : ℕ} {F : Cn (dim T.X) → Flag M} {z : Cn (dim T.X)} {x : T.X.pt ℂ}
  {b : Basis (Fin (dim T.X)) (T.X.Os x.support) (logCotangent T.π D x.support)}
  {R : Fin k → V →ₗ[ℂ] V}

/-- The columns may have different coefficient lines. A single immersed point
selects a product of them admitting a nonzero map to the log canonical line. -/
theorem GraphFormula.eff_log_minor (hD : SNC T.π D) {L : Fin k → T.X.Line}
    {a : ∀ i, (L i).toMod.Hom C.source}
    (hf : GraphFormula F z x C.contraction b (fun i => ModSh.lineCoeff (a i) x.support) R)
    (hh : Horizontal (fun w => (F w).fil) z) (hi : invisible (fun w => (F w).fil) z = ⊥) :
    ∃ j : Fin (dim T.X) → Fin k, Function.Injective j ∧
      Eff (logCanonical T.π D / ∏ i, L (j i)) := by
  obtain ⟨j,e,hj,he⟩ := hf.basis hh hi
  let ω := fun i => C.contraction.comp (a i)
  have hn := sncn_of_dim hD
  have hi' : LinearIndependent (T.X.Os x.support)
      (fun i => ModSh.lineCoeff (ω (j i)) x.support) := by
    have hq : (⇑e) = (fun i => ModSh.lineCoeff (ω (j i)) x.support) := funext he
    rw [← hq]
    exact e.linearIndependent
  have ha := LogDifferential.eff_det_of_forms hn.logCot (L := fun i => L (j i))
    (fun i => ω (j i)) hi'
  refine ⟨j,hj,?_⟩
  rw [div_eq_mul_inv] at ha ⊢
  exact (hn.logCanonical_iso.mul (.refl _)).eff_iff.mpr ha

variable {H : T.X.Line}

/-- The full system of maximal minors of a family of Higgs columns. -/
def Grading.minor (C : Grading (logCotangent T.π D) E) (hD : SNC T.π D)
    (a : Fin k → H.toMod.Hom C.source) (j : Fin (dim T.X) → Fin k) : T.X.Raw :=
  fun y => (sncn_of_dim hD).logCot.volume y
    (fun i => ModSh.lineCoeff (C.contraction.comp (a (j i))) y)

theorem Grading.reg_minor (C : Grading (logCotangent T.π D) E) (hD : SNC T.π D)
    (a : Fin k → H.toMod.Hom C.source) (j : Fin (dim T.X) → Fin k) :
    ((logCotangent T.π D).detLine / H ^ dim T.X).Reg (C.minor hD a j) := by
  have hr := LogDifferential.reg_wedge (sncn_of_dim hD).logCot (L := fun _ => H)
    (fun i => C.contraction.comp (a (j i)))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hr
  exact hr

theorem GraphFormula.exists_minor (hD : SNC T.π D) {a : Fin k → H.toMod.Hom C.source}
    (hf : GraphFormula F z x C.contraction b (fun i => ModSh.lineCoeff (a i) x.support) R)
    (hh : Horizontal (fun w => (F w).fil) z) (hi : invisible (fun w => (F w).fil) z = ⊥) :
    ∃ j : Fin (dim T.X) → Fin k, Function.Injective j ∧ x.eval (C.minor hD a j) ≠ 0 := by
  obtain ⟨j,hj,hv⟩ := hf.unit_minor hh hi (sncn_of_dim hD).logCot
  exact ⟨j,hj,isUnit_iff_ne_zero.mp (hv.map x.evalOs)⟩

end Minors

section Ratios
variable {Z : Scheme.{0}} {L : Z.Line} {s t : Z.Raw} {u : Cn n → Z.pt ℂ} {z : Cn n}

/-- Moving a local frame changes all the coefficients by a unit. Thus a
regular denominator nonzero at the centre stays nonzero near it. -/
theorem eventually_eval_ne {B : Type} [TopologicalSpace B] {u : B → Z.pt ℂ} {z : B}
    (hs : L.Reg s) (hu : ContinuousAt u z) (hz : (u z).eval s ≠ 0) :
    ∀ᶠ y in 𝓝 z, (u y).eval s ≠ 0 := by
  have he (y : B) : IsUnit (s (u y).support) ↔ (u y).eval s ≠ 0 := by
    rw [← isUnit_map_iff (u y).evalOs, ← (u y).eval_def, isUnit_iff_ne_zero]
  have hc : ContinuousAt (fun y => (u y).support) z := Scheme.pt.continuous_support.continuousAt.comp hu
  exact (hc.tendsto.eventually ((hs _).eventually_isUnit ((he z).mpr hz))).mono fun y hy => (he y).mp hy

/-- Regular sections of the same line have holomorphic ratios along any
holomorphic plot, without a choice of holomorphic trivialization. -/
theorem analyticAt_eval_ratio (hs : L.Reg s) (ht : L.Reg t) (hu : HolAt u z)
    (hz : (u z).eval s ≠ 0) : AnalyticAt ℂ (fun y => (u y).eval t / (u y).eval s) z := by
  have h : IsUnit (s (u z).support) := by
    rwa [← isUnit_map_iff (u z).evalOs, ← (u z).eval_def, isUnit_iff_ne_zero]
  obtain ⟨a,ha,hsa⟩ := (hs _).exists_inv h
  have hta := (ht _).mul ha
  rw [mul_inv_cancel] at hta
  have hc : ContinuousAt (fun y => (u y).support) z :=
    Scheme.pt.continuous_support.continuousAt.comp hu.continuousAt
  apply (hta.scheme.holAt_eval.comp hu).analyticAt.congr
  filter_upwards [hc.tendsto.eventually hsa,eventually_eval_ne hs hu.continuousAt hz] with y hy hne
  let v : Z.Raw := a
  change (u y).evalOs (t (u y).support * v (u y).support) = (u y).eval t / (u y).eval s
  have he : (u y).eval s * (u y).eval v = 1 := by
    rw [Scheme.pt.eval_def,Scheme.pt.eval_def,← map_mul]
    exact (congrArg (u y).evalOs hy).trans (map_one _)
  rw [map_mul,← (u y).eval_def t,← (u y).eval_def v,
    eq_div_iff hne,mul_assoc,mul_comm ((u y).eval v),he,mul_one]

end Ratios

/-- Countability only on fibres in projective space, off the common zero locus. -/
def ProjectiveFlags {ι : Type} (F : Cn n → Flag M) (P : Cn n → ι → ℂ) (U : Set (Cn n)) : Prop :=
  ∀ x ∈ U, (∃ i, P x i ≠ 0) → ∃ W ∈ 𝓝 x,
    (F '' {y | y ∈ U ∩ W ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ i, P y i = c * P x i}).Countable

omit [FiniteDimensional ℂ V] [IsIntegral T.X] in
/-- A single nonzero value suffices. We find a chart, a denominator with
no zeros there, and the analytic ratios of the given global sections. -/
theorem FlagRatios.of_sections {ι : Type} [Fintype ι] {H : T.X.Line} {d : ℕ} (hd : 0 < d)
    {t : ι → T.X.Raw} (ht : ∀ i, (H ^ d).Reg (t i)) {c : Analytic.Chart X (Cn (dim T.X))}
    {U : Set (Cn (dim T.X))} {u : Cn (dim T.X) → T.ratPt} (ho : IsOpen U)
    (hc : U ⊆ c.target ∩ c.symm ⁻¹' A) (hu : ∀ z ∈ U, HolAt u z ∧ liesOver (c.symm z) (u z).val)
    {z : Cn (dim T.X)} (hz : z ∈ U) {i : ι} (hne : (u z).val.eval (t i) ≠ 0)
    (hp : ProjectiveFlags (q ∘ c.symm) (fun y j => (u y).val.eval (t j)) U) :
    FlagRatios A q T H liesOver := by
  have ha (y) (hy : y ∈ U) : HolAt (fun w => (u w).val) y := regAt_subtype_val.comp (hu y hy).1
  obtain ⟨W,hw,ow,hz'⟩ := mem_nhds_iff.mp (eventually_eval_ne (ht i) (ha z hz).continuousAt hne)
  let e := (Fintype.equivFin ι).symm
  refine ⟨d,hd,t i,ht i,_,t ∘ e,fun j => ht _,c,U ∩ W,u,ho.inter ow,⟨z,hz,hz'⟩,
    Set.inter_subset_left.trans hc,fun y hy => ⟨(hu y hy.1).2,hw hy.2⟩,?_,?_⟩
  · intro y hy
    exact analyticAt_pi_iff.mpr fun j => analyticAt_eval_ratio (ht i) (ht _) (ha y hy.1) (hw hy.2)
  · intro x hx
    obtain ⟨R,hr,hr'⟩ := hp x hx.1 ⟨i,hw hx.2⟩
    refine ⟨R,hr,hr'.mono (Set.image_mono ?_)⟩
    intro y hy
    have hx' : (u x).val.eval (t i) ≠ 0 := hw hx.2
    have hy' : (u y).val.eval (t i) ≠ 0 := hw hy.1.1.2
    refine ⟨⟨hy.1.1.1,hy.1.2⟩,_,div_ne_zero hy' hx',fun j => ?_⟩
    have he := congrFun hy.2 (e.symm j)
    simp only [Function.comp_apply,Equiv.apply_symm_apply] at he
    rw [div_eq_div_iff hy' hx'] at he
    change (u y).val.eval (t j) = _
    rw [div_mul_eq_mul_div,eq_div_iff hx',he,mul_comm]

section Gauss
variable {k : ℕ} {H : T.X.Line} {a : Fin k → H.toMod.Hom C.source}
  {c : Analytic.Chart X (Cn (dim T.X))} {U : Set (Cn (dim T.X))} {u : Cn (dim T.X) → T.ratPt}

/-- The comparison is needed at a single immersive point. It supplies the
nonzero Plücker coordinate of the algebraic quotient by the Higgs kernel. -/
theorem big_log_of_minors [IsProjective T.π] (hD : SNC T.π D)
    (hh : ChartHorizontal A q) (hi : ChartImmersion A q) (ho : IsOpen U)
    (hc : U ⊆ c.target ∩ c.symm ⁻¹' A) (hu : ∀ z ∈ U, HolAt u z)
    {z : Cn (dim T.X)} (hz : z ∈ U)
    (hz' : invisible (fun y => (q (c.symm y)).fil) z = ⊥)
    {b : Basis (Fin (dim T.X)) (T.X.Os (u z).val.support) (logCotangent T.π D (u z).val.support)}
    {R : Fin k → V →ₗ[ℂ] V}
    (hf : GraphFormula (q ∘ c.symm) z (u z).val C.contraction b
      (fun i => ModSh.lineCoeff (a i) (u z).val.support) R)
    (hp : ProjectiveFlags (q ∘ c.symm) (fun y j => (u y).val.eval (C.minor hD a j)) U)
    (hH : QEff H) : Big (logCanonical T.π D) := by
  obtain ⟨j,_,hj⟩ := hf.exists_minor (a := a) hD (hh c z (hc hz).1 (hc hz).2) hz'
  let K := (logCotangent T.π D).detLine / H ^ dim T.X
  have ht (i) : (K ^ 1).Reg (C.minor hD a i) := by rw [pow_one]; exact C.reg_minor hD a i
  have hr := FlagRatios.of_sections (liesOver := fun _ _ => True) (u := u) (c := c)
    (q := q) (i := j) Nat.one_pos ht ho hc (fun y hy => ⟨hu y hy,trivial⟩) hz hj hp
  apply (sncn_of_dim hD).logCanonical_iso.big_iff.mpr
  simpa only [K,div_mul_cancel] using (hr.big hh hi).mul_qEff (hH.pow (dim T.X))

/-- No prescribed immersion point, separate section system or positivity
assumption on a determinant. For untwisted columns use `eff_one.qEff`. -/
theorem big_log_of_gauss [IsProjective T.π] (hD : SNC T.π D)
    (hh : ChartHorizontal A q) (hi : ChartImmersion A q) (ho : IsOpen U) (hn : U.Nonempty)
    (hc : U ⊆ c.target ∩ c.symm ⁻¹' A) (hu : ∀ z ∈ U, HolAt u z)
    (hf : ∀ z ∈ U, ∃ (b : Basis (Fin (dim T.X)) (T.X.Os (u z).val.support)
        (logCotangent T.π D (u z).val.support)) (R : Fin k → V →ₗ[ℂ] V),
      GraphFormula (q ∘ c.symm) z (u z).val C.contraction b
        (fun i => ModSh.lineCoeff (a i) (u z).val.support) R)
    (hp : ProjectiveFlags (q ∘ c.symm) (fun y j => (u y).val.eval (C.minor hD a j)) U)
    (hH : QEff H) : Big (logCanonical T.π D) := by
  obtain ⟨y,hy⟩ := hn
  obtain ⟨z,hz,_,hi'⟩ := mem_closure_iff.mp ((hi c).2 (hc hy)) U ho hy
  obtain ⟨b,R,hR⟩ := hf z hz
  exact big_log_of_minors (a := a) hD hh hi ho hc hu hz hi' hR hp hH

end Gauss

#print axioms big_log_of_gauss
#print axioms analyticAt_eval_ratio
#print axioms FlagRatios.of_sections
#print axioms GraphFormula.eff_log_minor
#print axioms Grading.reg_minor
#print axioms GraphFormula.exists_minor
#print axioms ChartComparison.big_log_of_form
#print axioms ChartComparison.big_log_of_columns
#print axioms exists_injOn_flags
#print axioms exists_inj_deriv_of_flags
#print axioms FlagRatios.big
#print axioms GraphFormula.basis
#print axioms GraphFormula.unit_minor
end Higgs

section SingleModel
variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R} {O T : SchFT ℂ}
  {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E}
  {B : Window J.source J.target X O.ratPt} {hf : IsCoveringMap f} {h : J.Laws f L}
  [Smooth T.π] [IsIntegral T.X] [IsProjective T.π] {j : O ⟶ T} [IsOpenImmersion j.hom]
  {D : Set T.X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {A : Set J.obj.ratPt} {q : J.obj.ratPt → Flag M}
  {W : ModSh.{0,0,0} T.X.𝒪} {C : Higgs.Grading (logCotangent T.π D) W}

/-- The chart point and the model point have the same image on the selected open. -/
def overOpen (B : Window J.source J.target X O.ratPt) (j : O ⟶ T)
    (r : J.obj.ratPt) (x : T.X.pt ℂ) : Prop :=
  ∃ s : X, B.obj s = r ∧ (j.pt (B.base s)).val = x

/-- A single horizontal period map controls both the Hodge weight and the
contraction. All cover and model quantifiers are discharged by log pullback. -/
theorem RankSections.of_flag_form (hd : DenseRange j.hom)
    (hD : SNC T.π D) (hoff : D ⊆ (Set.range j.hom)ᶜ) (test : DiscTest B hf h j D)
    (hh : ChartHorizontal A q) (hi : ChartImmersion A q)
    (hc : Higgs.ChartComparison A q (dim T.X) C.contraction (overOpen B j))
    (hr : Higgs.FlagRatios A q T C.weight (overOpen B j)) {d b : ℕ} (hb : b < d)
    (φ : Higgs.KernelForm C.contraction.ker.mod (C.rank - dim T.X) d (C.weight ^ b))
    {x : T.X} (hx : φ x ≠ 0) : RankSections B hf h :=
  .of_big_log_model hd hD.nc hoff test (hc.big_log_of_form hD hh hi hb φ hx (hr.big hh hi))

/-- The selected columns may map to a much larger grading. -/
theorem RankSections.of_flag_columns (hd : DenseRange j.hom)
    (hD : SNC T.π D) (hoff : D ⊆ (Set.range j.hom)ᶜ) (test : DiscTest B hf h j D)
    (hh : ChartHorizontal A q) (hi : ChartImmersion A q) {U : ModSh.{0,0,0} T.X.𝒪}
    {ψ : U.Hom C.source} (hu : U.VBOfRank (dim T.X))
    (hc : Higgs.ChartComparison A q (dim T.X) (C.contraction.comp ψ) (overOpen B j))
    (hr : Higgs.FlagRatios A q T U.detLine (overOpen B j)) : RankSections B hf h :=
  .of_big_log_model hd hD.nc hoff test (hc.big_log_of_columns hD hh hi hu (hr.big hh hi))

#print axioms RankSections.of_flag_form
#print axioms RankSections.of_flag_columns
end SingleModel

namespace SelectedFrame
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 170000
open Set TopologicalSpace Q478.Twelve.PeriodFrames
attribute [local instance] FinitePatch.inc FinitePatch.affT FinitePatch.et FinitePatch.onto
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)

/-- Countability of the fibres on the actual affine quotient. Only the local
lifts have discrete fibres. The group is allowed to have accumulating orbits. -/
theorem countable_period_fibre (p : Quotient (MulAction.orbitRel G (Flag M))) :
    (F.period ⁻¹' {p}).Countable := by
  have : SecondCountableTopology P.T.ratPt := by
    obtain ⟨n,hn,i,w,hi⟩ := exists_isClosedImmersion_affineSpace P.T.π
    exact ((AffineSpace.anHomeomorph n (Sp.pt (.id ℂ))).isEmbedding.comp
      (i.isEmbedding_an w)).secondCountableTopology
  let U (i : J.obj.ratPt) := P.v.pt ⁻¹' F.A i
  have hc : (univ : Set P.T.ratPt) ⊆ ⋃ i, U i := fun y _ => mem_iUnion.mpr ⟨_,F.mem (P.v.pt y)⟩
  obtain ⟨r,hr,hcov⟩ := (HereditarilyLindelofSpace.isLindelof _).elim_countable_subcover
    U (fun i => (F.opened i).preimage (P.v.continuous_pt _)) hc
  obtain ⟨v,rfl⟩ := Quotient.exists_rep p
  let B (i : J.obj.ratPt) (g : G) := P.v.pt ⁻¹' (F.A i ∩ F.q i ⁻¹' {g • v})
  have hb (i) (g : G) : (B i g).Countable :=
    (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      ((F.discrete i _).preimage (P.v.continuous_pt _).continuousOn (P.v.isEmbedding_pt _).injective)
  refine ((hr.biUnion fun i _ => countable_iUnion (hb i)).image F.B.base).mono ?_
  intro y hy
  obtain ⟨x,rfl⟩ := F.B.onto y
  obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
  have he := F.lift i x (by rw [F.obj]; exact hix)
  rw [F.obj] at he
  have he' : Quotient.mk (MulAction.orbitRel G (Flag M)) (F.q i (P.v.pt x)) = Quotient.mk _ v :=
    he.trans hy
  rw [Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff] at he'
  obtain ⟨g,hg⟩ := he'
  exact ⟨x,mem_iUnion₂.mpr ⟨i,hi,mem_iUnion.mpr ⟨g,hix,hg.symm⟩⟩,rfl⟩

/-- On the actual quotient every set with countably many period values
is itself countable. This also applies to sets with nonclosed image. -/
theorem countable_of_period {A : Set P.O.ratPt} (ha : (F.period '' A).Countable) :
    A.Countable := by
  refine (ha.biUnion fun p _ => F.countable_period_fibre p).mono ?_
  intro x hx
  exact mem_iUnion₂.mpr ⟨F.period x,⟨x,hx,rfl⟩,rfl⟩

variable {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X] [IsProjective T.π]
  {j : P.O ⟶ T} [IsOpenImmersion j.hom]

omit [IsProjective T.π] in
/-- Analytic coordinates on the given open with the dimension of the compactification. -/
private theorem coords (j : P.O ⟶ T) [IsOpenImmersion j.hom]
    {W : Set P.O.ratPt} (hw : IsOpen W) {x : P.O.ratPt} (hx : x ∈ W) :
    ∃ (u : Cn (dim T.X) → P.O.ratPt) (U : Set (Cn (dim T.X))),
      IsOpen U ∧ U.Nonempty ∧ MapsTo u U W ∧ InjOn u U ∧ ∀ z ∈ U, HolAt u z := by
  obtain ⟨b,hb,hbj,hbs⟩ := (j.holIsoAt_pt x).exists_chart_subset (hw.mem_nhds hx)
  have hd : T.π.rdim (b x).val.support = dim T.X := by
    unfold dim
    rw [← T.π.rdim_eq_dim (b x).val.support]
    simp
  have he := T.π.hasDim_an (y := Sp.pt (.id ℂ)) (b x)
  rw [hd] at he
  obtain ⟨e,he⟩ := he
  let U := e.target ∩ e.symm ⁻¹' b.target
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun z hz => inter_mem
    (e.open_target.mem_nhds hz.1) ((e.symm_regAt hz.1).continuousAt.preimage_mem_nhds
      (b.open_target.mem_nhds hz.2))
  refine ⟨b.symm ∘ e.symm,U,ho,⟨e (b x),e.map_source he,?_⟩,?_,?_,?_⟩
  · change e.symm (e (b x)) ∈ b.target
    rw [e.left_inv he]
    exact b.map_source hb
  · exact fun _ h => hbs (b.map_target h.2)
  · exact fun _ hx _ hy eq => e.symm.injOn hx.1 hy.1 (b.symm.injOn hx.2 hy.2 eq)
  · exact fun _ h => (b.symm_regAt h.2).comp (e.symm_regAt h.1)

/-- Period variation on connected subsets of the open, tested only where some
coordinate is nonzero. Different components of one fibre may vary arbitrarily. -/
def PeriodTest {ι : Type} (W : Set P.O.ratPt) (t : P.O.ratPt → ι → ℂ) : Prop :=
  ∀ A ⊆ W, IsPreconnected A → (∀ x ∈ A, ∃ i, t x i ≠ 0) →
    (∀ x ∈ A, ∀ y ∈ A, ∃ c : ℂ, c ≠ 0 ∧ ∀ i, t x i = c * t y i) →
    (F.period '' A).Countable

/-- Any family of sections on the single model, with a single nonzero
value and the connected period test, yields a finite immersive projection.
The coordinate chart and analyticity of the ratios are consequences. -/
theorem big_of_period_test {K : T.X.Line} {ι : Type} {t : ι → T.X.Raw} (ht : ∀ i, K.Reg (t i))
    {W : Set P.O.ratPt} (hw : IsOpen W) {x : P.O.ratPt} (hx : x ∈ W)
    {i : ι} (hn : (j.pt x).val.eval (t i) ≠ 0)
    (hp : F.PeriodTest W (fun y l => (j.pt y).val.eval (t l))) : Big K := by
  have hs (y : P.O.ratPt) : ContinuousAt (fun z => (j.pt z).val) y :=
    continuousAt_subtype_val.comp (j.continuous_pt _).continuousAt
  obtain ⟨R,hr,or',hxr⟩ := mem_nhds_iff.mp (Higgs.eventually_eval_ne (ht i) (hs x) hn)
  obtain ⟨u,U,ho,nu,hu,inj,hhol⟩ := coords j (hw.inter or') (show x ∈ W ∩ R from ⟨hx,hxr⟩)
  let v (z) := (j.pt (u z)).val
  let g (z) (l) := (v z).eval (t l) / (v z).eval (t i)
  have hn' (z) (hz : z ∈ U) : (v z).eval (t i) ≠ 0 := hr (hu hz).2
  have ha (z) (hz : z ∈ U) (l) : AnalyticAt ℂ (fun y => g y l) z := by
    have hh : HolAt v z := regAt_subtype_val.comp ((j.regAt_pt _).comp (hhol z hz))
    exact Higgs.analyticAt_eval_ratio (ht i) (ht l) hh (hn' z hz)
  have hl (z) (hz : z ∈ U) : Light.At g z := by
    refine ⟨U,ho.mem_nhds hz,?_⟩
    intro S hS hconn
    have su : S ⊆ U := fun _ h => (hS h).1
    have hct : (u '' S).Countable := by
      refine F.countable_of_period (hp _ (image_subset_iff.mpr (fun y hy => (hu (su hy)).1))
        (hconn.image u (fun y hy => (hhol y (su hy)).continuousAt.continuousWithinAt)) ?_ ?_)
      · rintro _ ⟨y,hy,rfl⟩
        exact ⟨i,hn' _ (su hy)⟩
      · rintro _ ⟨y,hy,rfl⟩ _ ⟨w,hw',rfl⟩
        have a := hn' y (su hy)
        have b := hn' w (su hw')
        refine ⟨_,div_ne_zero a b,fun l => ?_⟩
        have he := congrFun ((hS hy).2.trans (hS hw').2.symm) l
        change (v y).eval (t l) / (v y).eval (t i) = (v w).eval (t l) / (v w).eval (t i) at he
        change (v y).eval (t l) = _ * (v w).eval (t l)
        rw [div_mul_eq_mul_div,eq_div_iff b,(div_eq_div_iff a b).mp he,mul_comm]
    exact (countable_of_injective_of_countable_image (inj.mono su) hct).isTotallyDisconnected
      _ (Subset.refl S) hconn
  obtain ⟨z,hz,m,a,hi⟩ := Light.finite_immersion ho nu g (fun y hy l => (ha y hy l).contDiffAt) hl
  let f' := fun y (l : Fin m) => g y (a l)
  obtain ⟨l,_,hsur⟩ := project_minor (show finrank ℂ (Cn (dim T.X)) = dim T.X by
    rw [Module.finrank_pi,Fintype.card_fin]) (fderiv ℂ f' z).toLinearMap hi
  let Q : (Fin m → ℂ) →L[ℂ] (Fin (dim T.X) → ℂ) :=
    ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj (l r)
  have hf : AnalyticAt ℂ f' z := analyticAt_pi_iff.mpr fun _ => ha z hz _
  have := IsProjective.isProper T.π
  refine big_from_chart T.π K 1 Nat.one_pos (t i) (by rw [pow_one]; exact ht i)
    (t ∘ a ∘ l) (fun r => by rw [pow_one]; exact ht _) v z ?_ ?_ ?_
  · filter_upwards [ho.mem_nhds hz] with y hy using ⟨(j.pt (u y)).property,hn' y hy⟩
  · exact (Q.analyticAt _).comp hf
  · change Function.Surjective (fderiv ℂ (Q ∘ f') z)
    rw [(Q.hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt).fderiv]
    exact hsur

#print axioms big_of_period_test
#print axioms countable_period_fibre
end SelectedFrame
end Positive.Active
end
