import PolarizedFrames
import WindowGerms
import HiggsMinor

/-!
# The graded derivative on real polarized period frames

At a positive flag, differentiate the holomorphic graph coordinates while
keeping the centre fixed. Projection onto the next homogeneous component gives
a map on the associated graded. For the real centralizer the arrow of degree
zero already detects the infinitesimal period map.
-/
noncomputable section
open Filter Topology Set Module
open scoped TensorProduct
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Hodge.PeriodTransport
open Positive.HodgeAdapter Positive.PeriodDifferential
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
namespace Q478.Twelve.PolarizedDifferential
open PeriodFrames PolarizedFrames

set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}

section HiggsField
variable {F : E → Flag M} {x : E}

/-- A single adjacent arrow, linear in the tangent and the graded argument. -/
def theta (F : E → Flag M) (x : E) (p : ℤ) :
    E →ₗ[ℂ] ((F x).grade p →ₗ[ℂ] (F x).grade (p-1)) where
  toFun u := LinearMap.codRestrict _ (((F x).Q (p-1)).toLinearMap.comp
    (((fderiv ℂ (fun y ↦ (F x).graph (F y) p) x u).toLinearMap).comp
      ((F x).grade p).subtype)) (fun _ ↦ (F x).Q_mem _ _)
  map_add' u v := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      map_add, add_apply, LinearMap.add_apply, Submodule.coe_add]
  map_smul' a u := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      map_smul, smul_apply, LinearMap.smul_apply, Submodule.coe_smul,
      RingHom.id_apply]

private theorem Q_prev (A : Flag M) {p : ℤ} {v : V} (hv : v ∈ A.fil p) : A.Q (p-1) v = 0 := by
  change A.P (p-1) v - A.P (p-1+1) v = 0
  rw [sub_add_cancel, A.P_eq hv, A.P_eq (A.pos.anti (show p-1 ≤ p by omega) hv), sub_self]

private theorem Q_graph (h : Horizontal (fun y ↦ (F y).fil) x) {p : ℤ} {s : E → V}
    (hs : IsSection (fun y ↦ (F y).fil) x p s) (u : E) :
    (F x).Q (p-1) (fderiv ℂ (fun y ↦ (F x).graph (F y) p) x u (s x)) =
      (F x).Q (p-1) (fderiv ℂ s x u) := by
  rw [h.fderiv_graph_of_section (F x).mem_hood hs u (s x) rfl, map_sub,
    Q_prev _ ((F x).graph_mem _ _ _), sub_zero]

/-- The value of the Higgs field is the next graded component of the derivative
of *any* local holomorphic section with the specified leading component. -/
theorem theta_section (h : Horizontal (fun y ↦ (F y).fil) x) {p : ℤ} {s : E → V}
    (hs : IsSection (fun y ↦ (F y).fil) x p s) (u : E) :
    (theta F x p u ⟨(F x).Q p (s x), (F x).Q_mem _ _⟩).val =
      (F x).Q (p-1) (fderiv ℂ s x u) := by
  obtain ⟨t,ht,he,hd⟩ := h.lift (p+1) _ ((F x).P_mem (p+1) (s x))
  have ht' : IsSection (fun y ↦ (F y).fil) x p t := ⟨ht.hol, ht.mem.mono fun y hy ↦
    (F y).pos.anti (show p ≤ p+1 by omega) hy⟩
  have hu : fderiv ℂ t x u ∈ (F x).fil p := by simpa using hd u
  change (F x).Q (p-1) (fderiv ℂ (fun y ↦ (F x).graph (F y) p) x u
    ((F x).P p (s x) - (F x).P (p+1) (s x))) = _
  rw [(F x).P_eq hs.mem.self_of_nhds, ← he, map_sub, map_sub, Q_graph h hs,
    Q_graph h ht', Q_prev _ hu, sub_zero]

/-- The kernel of one arrow is exactly the section test at its source step. -/
theorem theta_zero_iff (h : Horizontal (fun y ↦ (F y).fil) x) (p : ℤ) (u : E) :
    theta F x p u = 0 ↔ ∀ s : E → V, AnalyticAt ℂ s x →
      (∀ᶠ y in 𝓝 x, s y ∈ (F y).fil p) → fderiv ℂ s x u ∈ (F x).fil p := by
  constructor
  · intro hu s ha hm
    have hs : IsSection (fun y ↦ (F y).fil) x p s := ⟨ha,hm⟩
    have hd := all_sections h u p s ha hm
    have he := theta_section h hs u
    rw [hu, LinearMap.zero_apply, Submodule.coe_zero] at he
    change 0 = (F x).P (p-1) (fderiv ℂ s x u) - (F x).P (p-1+1) (fderiv ℂ s x u) at he
    rw [sub_add_cancel, (F x).P_eq hd, eq_comm, sub_eq_zero] at he
    exact he.symm ▸ (F x).P_mem p (fderiv ℂ s x u)
  · intro ht
    apply LinearMap.ext
    intro v
    obtain ⟨s,hs,he,_⟩ := h.lift p _ v.property.1
    have hv : (⟨(F x).Q p (s x), (F x).Q_mem _ _⟩ : (F x).grade p) = v := by
      apply Subtype.ext
      change (F x).Q p (s x) = v.val
      rw [he, Q_on_grade _ _ v.property, ite_eq_left rfl]
    apply Subtype.ext
    rw [← hv, theta_section h hs, Q_prev _ (ht s hs.hol hs.mem)]
    rfl

private theorem derivative_section (h : ∀ᶠ y in 𝓝 x, Horizontal (fun z ↦ (F z).fil) y)
    {p : ℤ} {s : E → V} (hs : IsSection (fun y ↦ (F y).fil) x p s) (u : E) :
    IsSection (fun y ↦ (F y).fil) x (p-1) (fun y ↦ fderiv ℂ s y u) := by
  refine ⟨((ContinuousLinearMap.apply ℂ V u).analyticAt _).comp hs.hol.fderiv, ?_⟩
  filter_upwards [h, hs.hol.eventually_analyticAt, hs.mem.eventually_nhds] with y hy ha hm
  exact all_sections hy u p s ha hm

/-- Griffiths transversality on a neighbourhood implies the Higgs equation
`θ ∧ θ = 0` on every pair of consecutive arrows. -/
theorem theta_integrable (h : ∀ᶠ y in 𝓝 x, Horizontal (fun z ↦ (F z).fil) y)
    (p : ℤ) (u v : E) :
    (theta F x (p-1) u).comp (theta F x p v) =
      (theta F x (p-1) v).comp (theta F x p u) := by
  have hx := h.self_of_nhds
  apply LinearMap.ext
  intro w
  obtain ⟨s,hs,he,_⟩ := hx.lift p _ w.property.1
  have hw (a : E) : theta F x p a w =
      ⟨(F x).Q (p-1) (fderiv ℂ s x a), (F x).Q_mem _ _⟩ := by
    have e : (⟨(F x).Q p (s x), (F x).Q_mem _ _⟩ : (F x).grade p) = w := by
      apply Subtype.ext
      change (F x).Q p (s x) = w.val
      rw [he, Q_on_grade _ _ w.property, ite_eq_left rfl]
    exact Subtype.ext (by rw [← e]; exact theta_section hx hs a)
  have hd (a c : E) : fderiv ℂ (fun y ↦ fderiv ℂ s y a) x c =
      fderiv ℂ (fderiv ℂ s) x c a := by
    have e := ((ContinuousLinearMap.apply ℂ V a).hasFDerivAt.comp x
      hs.hol.fderiv.differentiableAt.hasFDerivAt).fderiv
    exact DFunLike.congr_fun e c
  apply Subtype.ext
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hw, hw,
    theta_section hx (derivative_section h hs v), theta_section hx (derivative_section h hs u),
    hd, hd, (hs.hol.contDiffAt.isSymmSndFDerivAt_of_omega u v)]

/-- Assemble all adjacent graded derivatives on the original polarized space.
Only the splitting at the centre enters the source projections. -/
def lowering (F : E → Flag M) (x : E) : E →ₗ[ℂ] End ℂ V where
  toFun u := ∑ p ∈ M.steps, ((F x).grade (p-1)).subtype.comp
    ((theta F x p u).comp (LinearMap.codRestrict _ ((F x).Q p).toLinearMap
      ((F x).Q_mem p)))
  map_add' u v := by
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [map_smul, RingHom.id_apply, LinearMap.smul_comp, LinearMap.comp_smul,
      Finset.smul_sum]

/-- Restriction to each actual Hodge summand, including an index outside the
model bounds, recovers exactly the corresponding graded derivative. -/
theorem lowering_on_grade (u : E) {p : ℤ} {v : V} (hv : v ∈ (F x).grade p) :
    lowering F x u v = (theta F x p u ⟨v,hv⟩).val := by
  let q (i : ℤ) : (F x).grade i := ⟨(F x).Q i v, (F x).Q_mem i v⟩
  change (∑ i ∈ M.steps, ((F x).grade (i-1)).subtype.comp
    ((theta F x i u).comp (LinearMap.codRestrict _ ((F x).Q i).toLinearMap
      ((F x).Q_mem i)))) v = _
  rw [LinearMap.sum_apply]
  change ∑ i ∈ M.steps, (theta F x i u (q i)).val = _
  rw [Finset.sum_eq_single p]
  · have he : q p = ⟨v,hv⟩ := Subtype.ext (by
      change (F x).Q p v = v
      rw [Q_on_grade _ _ hv, ite_eq_left rfl])
    rw [he]
  · intro i _ hi
    have he : q i = 0 := Subtype.ext (by
      change (F x).Q i v = 0
      rw [Q_on_grade _ _ hv, ite_eq_right hi])
    rw [he, map_zero, Submodule.coe_zero]
  · intro hp
    have he := (F x).sum_Q v
    simp only [fun j ↦ Q_on_grade (F x) j hv, Finset.sum_ite_eq', ite_eq_right hp] at he
    have hz : q p = 0 := Subtype.ext (by change (F x).Q p v = 0; rw [← he, map_zero])
    rw [hz, map_zero, Submodule.coe_zero]

theorem lowering_degree (F : E → Flag M) (x u : E) (p : ℤ) (v : V)
    (hv : v ∈ (grading (F x)).piece p) :
    lowering F x u v ∈ (grading (F x)).piece (p-1) := by
  rw [lowering_on_grade u (p := p) hv]
  exact Subtype.property _

/-- The action on a leading component is the next grade of the derivative
of an arbitrary lifting section. -/
theorem lowering_section (h : Horizontal (fun y ↦ (F y).fil) x) {p : ℤ} {s : E → V}
    (hs : IsSection (fun y ↦ (F y).fil) x p s) (u : E) :
    lowering F x u ((F x).Q p (s x)) = (F x).Q (p-1) (fderiv ℂ s x u) := by
  rw [lowering_on_grade u ((F x).Q_mem p _), theta_section h hs]

/-- The period differential and its graded Higgs endomorphism have the same
kernel pointwise, including the rank-drop locus. -/
theorem lowering_ker (h : Horizontal (fun y ↦ (F y).fil) x) :
    LinearMap.ker (lowering F x) = invisible (fun y ↦ (F y).fil) x := by
  ext u
  rw [LinearMap.mem_ker]
  constructor
  · intro hu p s hs
    have he : theta F x p u = 0 := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      exact (lowering_on_grade u v.property).symm.trans (DFunLike.congr_fun hu v.val)
    exact (theta_zero_iff h p u).mp he s hs.hol hs.mem
  · intro hu
    apply (grading (F x)).ext_on_pieces
    intro p v hv
    have he := (theta_zero_iff h p u).mpr fun s ha hm ↦ hu p s ⟨ha,hm⟩
    rw [lowering_on_grade u (p := p) hv, he, LinearMap.zero_apply, Submodule.coe_zero,
      LinearMap.zero_apply]

theorem lowering_injective_iff (h : Horizontal (fun y ↦ (F y).fil) x) {B : Flag M}
    (hx : F x ∈ B.hood) : Function.Injective (lowering F x) ↔
      Function.Injective (fderiv ℂ (fun y ↦ B.chart (F y)) x) := by
  rw [← LinearMap.ker_eq_bot, lowering_ker h, ← chart_ker h hx, LinearMap.ker_eq_bot]
  rfl

/-- Evaluation at the grading operator recovers the original field. -/
theorem lowering_recover (F : E → Flag M) (x u : E) :
    (lowering F x u).comp (grading (F x)).degree -
      (grading (F x)).degree.comp (lowering F x u) = lowering F x u :=
  (grading (F x)).recover (lowering_degree F x u)

end HiggsField

open Positive.TransportAdapter
variable {W G Y Z B : Type} [AddCommGroup W] [Module ℝ W] [Group G] [MulAction G Y]
  [DistribMulAction G W] [SMulCommClass G ℝ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} (D : Datum b G Y M)
  {L : PeriodLocal.Model E G Y Z B} {S : Set E} (P : Patches L S)

/-- Positive flags on the complexified real centralizer, filled outside the patch. -/
def centralFlag (i : S) (y : E) : Flag (chartModel D P i) :=
  ⟨centralFil (toCommutant (operators b P i)) (flags D P i y).fil,
    CentralPolarization.central_positive (toCommutant (operators b P i)) (flags D P i i.val)
      (preserves D P i _) (flags D P i y) (preserves D P i _)⟩

theorem centralFlag_germ (i x : S) (hx : x ∈ P.U i) :
    (fun y ↦ (centralFlag D P i y).fil) =ᶠ[𝓝 x.val] chartFil D P i :=
  ((flags_eq D P i x hx).fun_comp Flag.fil).fun_comp (centralFil (toCommutant (operators b P i)))

/-- One adjacent map of the centralizer detects the entire period differential. -/
theorem theta_ker (i x : S) (hx : x ∈ P.U i) (h : Horizontal (original D P i) x.val) :
    LinearMap.ker (theta (centralFlag D P i) x.val 0) = invisible (original D P i) x.val := by
  let e := toCommutant (operators b P i)
  have he : original D P i =ᶠ[𝓝 x.val] (fun y ↦ (flags D P i y).fil) :=
    (flags_eq D P i x hx).symm.fun_comp Flag.fil
  have hh := h.congr he
  have hc : Horizontal (fun y ↦ (centralFlag D P i y).fil) x.val :=
    central_horizontal e (preserves D P i) hh
  rw [invisible_congr he]
  ext u
  exact (theta_zero_iff hc 0 u).trans (zeroStep_invisible_iff e (preserves D P i) hh)

/-- The real centralizer inherits integrability from the original horizontal
lift, with no differentiability or flatness hypothesis on a second flag. -/
theorem central_integrable (i x : S) (hx : x ∈ P.U i)
    (h : ∀ᶠ y in 𝓝 x.val, Horizontal (original D P i) y) (p : ℤ) (u v : E) :
    let θ := theta (centralFlag D P i) x.val
    (θ (p-1) u).comp (θ p v) = (θ (p-1) v).comp (θ p u) := by
  apply theta_integrable
  have he := ((flags_eq D P i x hx).symm.fun_comp Flag.fil).eventuallyEq_nhds
  filter_upwards [h,he] with y hy ey
  exact central_horizontal (toCommutant (operators b P i)) (preserves D P i) (hy.congr ey)

/-- Rank equality even at points of rank drop. -/
theorem theta_rank (i x : S) (hx : x ∈ P.U i) (h : Horizontal (original D P i) x.val)
    [FiniteDimensional ℂ E] :
    finrank ℂ (LinearMap.range (theta (centralFlag D P i) x.val 0)) +
      finrank ℂ (invisible (original D P i) x.val) = finrank ℂ E := by
  rw [← theta_ker D P i x hx h]
  exact LinearMap.finrank_range_add_finrank_ker _

section Entries
variable {U T : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup T] [Module ℂ T]

/-- Individual graded matrix coefficients, with arbitrary test vectors on both sides. -/
def entries (a : E →ₗ[ℂ] U →ₗ[ℂ] T) : Set (Dual ℂ E) :=
  {φ | ∃ v : U, ∃ l : Dual ℂ T, φ = l.comp (a.flip v)}

private theorem injective_of_arrow_ker {a : E →ₗ[ℂ] U →ₗ[ℂ] T} (ha : LinearMap.ker a = ⊥) :
    Function.Injective a := LinearMap.ker_eq_bot.mp ha

theorem entries_annihilator (a : E →ₗ[ℂ] U →ₗ[ℂ] T) :
    (Submodule.span ℂ (entries a)).dualCoannihilator = LinearMap.ker a := by
  ext u
  rw [Submodule.mem_dualCoannihilator, LinearMap.mem_ker]
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    apply (Module.forall_dual_apply_eq_zero_iff ℂ (a u v)).mp
    intro l
    exact h _ (Submodule.subset_span (show l.comp (a.flip v) ∈ entries a from ⟨v,l,rfl⟩))
  · intro h φ hφ
    have hle : Submodule.span ℂ (entries a) ≤ LinearMap.ker (Dual.eval ℂ E u) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,l,rfl⟩
      change l (a u v) = 0
      rw [h, LinearMap.zero_apply, map_zero]
    exact hle hφ

variable [FiniteDimensional ℂ E]

theorem entries_span (a : E →ₗ[ℂ] U →ₗ[ℂ] T) :
    Submodule.span ℂ (entries a) = (LinearMap.ker a).dualAnnihilator := by
  rw [← entries_annihilator, Subspace.dualCoannihilator_dualAnnihilator_eq]

/-- Choose exactly `dim E` genuine, uncombined entries, also in dimension zero. -/
theorem basis_of_entries {a : E →ₗ[ℂ] U →ₗ[ℂ] T} (ha : LinearMap.ker a = ⊥) :
    ∃ β : Basis (Fin (finrank ℂ E)) ℂ (Dual ℂ E), ∀ j, β j ∈ entries a := by
  have hs : ⊤ ≤ Submodule.span ℂ (entries a) := by
    rw [entries_span, ha, Submodule.dualAnnihilator_bot]
  let β := Basis.ofSpan hs
  let e := β.indexEquiv (Module.finBasisOfFinrankEq ℂ (Dual ℂ E)
    (show finrank ℂ (Dual ℂ E) = finrank ℂ E from Subspace.dual_finrank_eq))
  refine ⟨β.reindex e, fun j ↦ ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.ofSpan_subset hs ⟨_,rfl⟩

end Entries

section GradedComparison
variable {F : E → Flag M} {x : E}

/-- The same map with codomain the family of adjacent Hodge blocks. -/
def adjacent (F : E → Flag M) (x : E) :
    E →ₗ[ℂ] ∀ p : ℤ, ((F x).grade p →ₗ[ℂ] (F x).grade (p-1)) :=
  LinearMap.pi (theta F x)

theorem adjacent_ker (h : Horizontal (fun y ↦ (F y).fil) x) :
    LinearMap.ker (adjacent F x) = invisible (fun y ↦ (F y).fil) x := by
  ext u
  rw [LinearMap.mem_ker]
  constructor
  · intro hu p s hs
    exact (theta_zero_iff h p u).mp (congrFun hu p) s hs.hol hs.mem
  · intro hu
    funext p
    exact (theta_zero_iff h p u).mpr fun s ha hm ↦ hu p s ⟨ha,hm⟩

/-- In fact individual entries of single adjacent blocks suffice. No linear
combinations, or a choice of a grading basis varying with the base, are needed. -/
theorem graded_entries_span [FiniteDimensional ℂ E] (h : Horizontal (fun y ↦ (F y).fil) x) :
    Submodule.span ℂ (⋃ p, entries (theta F x p)) =
      (invisible (fun y ↦ (F y).fil) x).dualAnnihilator := by
  let S := Submodule.span ℂ (⋃ p, entries (theta F x p))
  have he : S.dualCoannihilator = LinearMap.ker (adjacent F x) := by
    ext u
    rw [LinearMap.mem_ker]
    constructor
    · intro hu
      funext p
      change theta F x p u = 0
      rw [← LinearMap.mem_ker, ← entries_annihilator]
      exact Submodule.dualCoannihilator_anti
        (Submodule.span_mono (Set.subset_iUnion (fun j ↦ entries (theta F x j)) p)) hu
    · intro hu
      rw [Submodule.mem_dualCoannihilator]
      have hl : S ≤ LinearMap.ker (Dual.eval ℂ E u) := by
        apply Submodule.span_le.mpr
        intro φ hφ
        obtain ⟨p,v,l,rfl⟩ := Set.mem_iUnion.mp hφ
        have e : theta F x p u = 0 := congrFun hu p
        change l (theta F x p u v) = 0
        rw [e, LinearMap.zero_apply, map_zero]
      exact fun φ hφ ↦ hl hφ
  rw [← adjacent_ker h, ← he, Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem basis_of_graded_entries [FiniteDimensional ℂ E]
    (h : Horizontal (fun y ↦ (F y).fil) x) (hi : Function.Injective (lowering F x)) :
    ∃ β : Basis (Fin (finrank ℂ E)) ℂ (Dual ℂ E), ∀ j, ∃ p, β j ∈ entries (theta F x p) := by
  have hs : ⊤ ≤ Submodule.span ℂ (⋃ p, entries (theta F x p)) := by
    rw [graded_entries_span h, ← lowering_ker h, LinearMap.ker_eq_bot.mpr hi,
      Submodule.dualAnnihilator_bot]
  let β := Basis.ofSpan hs
  let e := β.indexEquiv (Module.finBasisOfFinrankEq ℂ (Dual ℂ E)
    (show finrank ℂ (Dual ℂ E) = finrank ℂ E from Subspace.dual_finrank_eq))
  refine ⟨β.reindex e, fun j ↦ ?_⟩
  rw [Basis.reindex_apply]
  exact Set.mem_iUnion.mp (Basis.ofSpan_subset hs ⟨_,rfl⟩)

end GradedComparison

section Commutator
open CentralPolarization
variable {F : E → Flag M} {x : E} {H : Set (End ℂ V)}

private theorem Q_shift {B : Flag M} {a : End ℂ V} {d : ℤ} (ha : OfDegree B d a)
    (p : ℤ) (v : V) : B.Q (p+d) (a v) = a (B.Q p v) := by
  have he : (B.Q (p+d)).toLinearMap.comp a = a.comp (B.Q p).toLinearMap := by
    apply (grading B).ext_on_pieces
    intro j w hw
    change B.Q (p+d) (a w) = a (B.Q p w)
    rw [Q_on_grade _ _ (ha j w hw), Q_on_grade _ _ (p := j) hw]
    by_cases h : p = j <;> simp [h]
  exact DFunLike.congr_fun he v

/-- The degree `d-1` part of the derivative of an arbitrary lift of a
homogeneous endomorphism is the commutator with the period differential.
The lift only has to preserve the shifted filtration off the centre. -/
theorem commutator_section (h : Horizontal (fun y ↦ (F y).fil) x) {d : ℤ}
    {T : E → V →L[ℂ] V} (ht : AnalyticAt ℂ T x)
    (hm : ∀ᶠ y in 𝓝 x, (T y).toLinearMap ∈ endStep (F y).fil d)
    (hd : OfDegree (F x) d (T x).toLinearMap) (u : E) {p : ℤ} {v : V}
    (hv : v ∈ (F x).grade p) :
    (F x).Q (p+d-1) (fderiv ℂ T x u v) =
      lowering F x u (T x v) - T x (lowering F x u v) := by
  obtain ⟨s,hs,he,_⟩ := h.lift p v hv.1
  have hts : IsSection (fun y ↦ (F y).fil) x (p+d) (fun y ↦ T y (s y)) := by
    refine ⟨((ContinuousLinearMap.id ℂ (V →L[ℂ] V)).analyticAt_bilinear _).comp
      (ht.prod hs.hol), ?_⟩
    exact (hm.and hs.mem).mono fun _ ha ↦ ha.1 p _ ha.2
  have es := lowering_section h hs u
  rw [he, Q_on_grade _ _ hv, ite_eq_left rfl] at es
  have ets := lowering_section h hts u
  have de := (ht.differentiableAt.hasFDerivAt.clm_apply hs.hol.differentiableAt.hasFDerivAt).fderiv
  rw [de] at ets
  change lowering F x u ((F x).Q (p+d) (T x (s x))) =
    (F x).Q (p+d-1) (T x (fderiv ℂ s x u) + fderiv ℂ T x u (s x)) at ets
  have ht0 : T x v ∈ (F x).grade (p+d) := hd p v hv
  have eQ : (F x).Q (p+d-1) (T x (fderiv ℂ s x u)) =
      T x ((F x).Q (p-1) (fderiv ℂ s x u)) := by
    rw [show p+d-1 = p-1+d by omega]
    exact Q_shift hd _ _
  rw [he, Q_on_grade _ _ ht0, ite_eq_left rfl, map_add, eQ, ← es] at ets
  rw [ets, add_sub_cancel_left]

/-- An operator fixing the germ commutes with the differential. Each operator
may fix a different neighbourhood of the point. -/
theorem lowering_mem (h : Horizontal (fun y ↦ (F y).fil) x)
    (hH : H ⊆ germFixing M (fun y ↦ (F y).fil) x) (u : E) :
    lowering F x u ∈ commutant H := by
  intro g hg
  obtain ⟨U,hu,a,rfl,ha,_,hf⟩ := hH hg
  have hd : OfDegree (F x) 0 a.toLinearMap := by
    intro p v hv
    rw [add_zero]
    exact preserves_grade (F x) a ha (hf x (mem_of_mem_nhds hu)) p v hv
  have hm : ∀ᶠ y in 𝓝 x, a.toLinearMap ∈ endStep (F y).fil 0 := by
    filter_upwards [hu] with y hy p v hv
    rw [add_zero]
    exact (hf y hy p v).mpr hv
  apply (grading (F x)).ext_on_pieces
  intro p v hv
  have e := commutator_section h (T := fun _ ↦ a.toLinearMap.toContinuousLinearMap)
    analyticAt_const hm hd u (p := p) hv
  rw [fderiv_fun_const] at e
  change (F x).Q (p+0-1) 0 = lowering F x u (a v) - a (lowering F x u v) at e
  rw [map_zero, eq_comm, sub_eq_zero] at e
  exact e

/-- The period differential with its intrinsic target inside the centralizer. -/
def centralLowering (h : Horizontal (fun y ↦ (F y).fil) x)
    (hH : H ⊆ germFixing M (fun y ↦ (F y).fil) x) :
    E →ₗ[ℂ] (grading (F x)).centralPiece H (-1) :=
  ((lowering F x).codRestrict (commutant H) (lowering_mem h hH)).codRestrict _
    (fun u p v hv ↦ by
      rw [← sub_eq_add_neg]
      exact lowering_degree F x u p v hv)

theorem centralLowering_ker (h : Horizontal (fun y ↦ (F y).fil) x)
    (hH : H ⊆ germFixing M (fun y ↦ (F y).fil) x) :
    LinearMap.ker (centralLowering h hH) = invisible (fun y ↦ (F y).fil) x := by
  rw [← lowering_ker h]
  ext u
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  exact ⟨fun hu ↦ congrArg (fun w ↦ w.val.val) hu, fun hu ↦ Subtype.ext (Subtype.ext hu)⟩

/-- The induced Higgs arrow inside the commutant, in every source degree. -/
def centralArrow (h : Horizontal (fun y ↦ (F y).fil) x)
    (hH : H ⊆ germFixing M (fun y ↦ (F y).fil) x) (d : ℤ) :
    E →ₗ[ℂ] ((grading (F x)).centralPiece H d →ₗ[ℂ] (grading (F x)).centralPiece H (d-1)) where
  toFun u := ((commutator (centralLowering h hH u).val).comp
    ((grading (F x)).centralPiece H d).subtype).codRestrict _ fun T ↦ by
      rw [show d-1 = -1 + d by omega]
      exact (grading (F x)).commutator_degree (centralLowering h hH u).property T.property
  map_add' u v := by
    apply LinearMap.ext
    intro T
    apply Subtype.ext
    apply Subtype.ext
    change (lowering F x (u+v)).comp T.val.val - T.val.val.comp (lowering F x (u+v)) =
      (lowering F x u).comp T.val.val - T.val.val.comp (lowering F x u) +
      ((lowering F x v).comp T.val.val - T.val.val.comp (lowering F x v))
    rw [map_add, LinearMap.add_comp, LinearMap.comp_add, add_sub_add_comm]
  map_smul' a u := by
    apply LinearMap.ext
    intro T
    apply Subtype.ext
    apply Subtype.ext
    change (lowering F x (a • u)).comp T.val.val - T.val.val.comp (lowering F x (a • u)) =
      a • ((lowering F x u).comp T.val.val - T.val.val.comp (lowering F x u))
    rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub]

/-- The zeroth arrow suffices: applying it to the grading operator is a left
inverse for the commutator construction on degree minus one. -/
theorem centralArrow_ker (h : Horizontal (fun y ↦ (F y).fil) x)
    (hH : H ⊆ germFixing M (fun y ↦ (F y).fil) x) :
    LinearMap.ker (centralArrow h hH 0) = invisible (fun y ↦ (F y).fil) x := by
  have hp : ∀ g ∈ H, ∀ p v, v ∈ (grading (F x)).piece p → g v ∈ (grading (F x)).piece p := by
    intro g hg
    obtain ⟨U,hu,a,rfl,ha,_,hf⟩ := hH hg
    exact preserves_grade (F x) a ha (hf x (mem_of_mem_nhds hu))
  let P : (grading (F x)).centralPiece H 0 :=
    ⟨⟨_, (grading (F x)).degree_mem hp⟩, by
      intro p v hv
      change (grading (F x)).degree v ∈ (grading (F x)).piece (p+0)
      rw [add_zero, (grading (F x)).homogeneous p _ hv]
      exact Submodule.smul_mem _ _ hv⟩
  rw [← lowering_ker h]
  ext u
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hu
    have he : (centralArrow h hH 0 u P).val.val = lowering F x u := lowering_recover F x u
    rw [← he, hu]; rfl
  · intro hu
    apply LinearMap.ext
    intro T
    apply Subtype.ext
    apply Subtype.ext
    change (lowering F x u).comp T.val.val - T.val.val.comp (lowering F x u) = 0
    rw [hu, LinearMap.zero_comp, LinearMap.comp_zero, sub_zero]

end Commutator

section SmoothCharts
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive.PathGeneration
variable {X : Type} [TopologicalSpace X] [Plots X] {A : Set X} {q : X → Flag M}

/-- Equality of the immersive loci works on arbitrary subsets of an atlas,
including their rank-drop points. -/
theorem chart_immersion_iff (hh : ChartHorizontal A q) : ChartImmersion A q ↔
    ∀ {n : ℕ} (c : Chart X (Cn n)),
      let s := c.target ∩ c.symm ⁻¹' A
      let good := {z | z ∈ s ∧ Function.Injective (lowering (q ∘ c.symm) z)}
      IsOpen good ∧ s ⊆ closure good := by
  have he {n : ℕ} (c : Chart X (Cn n)) :
      {z | z ∈ c.target ∩ c.symm ⁻¹' A ∧ Function.Injective (lowering (q ∘ c.symm) z)} =
      {z | z ∈ c.target ∩ c.symm ⁻¹' A ∧ invisible (fun w ↦ (q (c.symm w)).fil) z = ⊥} := by
    ext z
    apply and_congr_right
    intro hz
    rw [← LinearMap.ker_eq_bot, lowering_ker (F := q ∘ c.symm) (hh c z hz.1 hz.2)]
    rfl
  constructor
  · intro hi n c
    dsimp only
    rw [he c]
    exact hi c
  · intro hi n c
    dsimp only
    rw [← he c]
    exact hi c

/-- Each smooth coordinate chart has a relatively dense, ambient open locus
with the actual injective degree-minus-one map and its individual blocks. -/
theorem chart_lowering (hh : ChartHorizontal A q) (hi : ChartImmersion A q)
    {n : ℕ} (c : Chart X (Cn n)) :
    let s := c.target ∩ c.symm ⁻¹' A
    let F := q ∘ c.symm
    let good := {z | z ∈ s ∧ Function.Injective (lowering F z)}
    IsOpen good ∧ s ⊆ closure good ∧ ∀ z ∈ good,
      Function.Injective (adjacent F z) ∧
      (∀ u p v, v ∈ (grading (F z)).piece p → lowering F z u v ∈ (grading (F z)).piece (p-1)) ∧
      ∃ β : Basis (Fin n) ℂ (Dual ℂ (Cn n)), ∀ j, ∃ p, β j ∈ entries (theta F z p) := by
  obtain ⟨ho,hd⟩ := (chart_immersion_iff hh).mp hi c
  refine ⟨ho,hd,fun z hz ↦ ?_⟩
  have h : Horizontal (fun w ↦ ((q ∘ c.symm) w).fil) z := hh c z hz.1.1 hz.1.2
  refine ⟨?_, lowering_degree _ _, ?_⟩
  · rw [← LinearMap.ker_eq_bot, adjacent_ker h, ← lowering_ker h, LinearMap.ker_eq_bot]
    exact hz.2
  · have e : finrank ℂ (Cn n) = n := by
      change finrank ℂ (Fin n → ℂ) = n
      rw [Module.finrank_pi, Fintype.card_fin]
    have hb := basis_of_graded_entries h hz.2
    rw [e] at hb
    exact hb

/-- On every nonempty open part of every smooth chart one can take a single
point and a single linear map that works simultaneously for all stabilizers
preserving the Hodge decomposition at that point. -/
theorem exists_chart_lowering (hh : ChartHorizontal A q) (hi : ChartImmersion A q)
    {n : ℕ} (c : Chart X (Cn n)) {t : Set (Cn n)} (ot : IsOpen t) (nt : t.Nonempty)
    (ht : t ⊆ c.target ∩ c.symm ⁻¹' A) :
    ∃ z ∈ t, ∃ a : Cn n →ₗ[ℂ] End ℂ V, a = lowering (q ∘ c.symm) z ∧
      Function.Injective a ∧
      (∀ u p v, v ∈ (q (c.symm z)).grade p → a u v ∈ (q (c.symm z)).grade (p-1)) ∧
      ∀ H : Set (End ℂ V), (∀ g ∈ H, ∀ p v, v ∈ (q (c.symm z)).grade p →
        g v ∈ (q (c.symm z)).grade p) → Function.Injective (fun u ↦ induced H (a u)) := by
  obtain ⟨w,hw⟩ := nt
  obtain ⟨z,hz,_,ha⟩ := mem_closure_iff.mp ((chart_lowering hh hi c).2.1 (ht hw)) t ot hw
  exact ⟨z,hz,_,rfl,ha,lowering_degree (q ∘ c.symm) z,fun _ hp ↦
    (grading (q (c.symm z))).immersion _ hp (lowering_degree (q ∘ c.symm) z) ha⟩

/-- On the very same open dense locus, for *every* family in the germ
stabilizer, both the map to the minus-one piece and the commutator arrow
from degree zero are injective. This includes the entire germ stabilizer. -/
theorem chart_central_lowering (hh : ChartHorizontal A q) (hi : ChartImmersion A q)
    {n : ℕ} (c : Chart X (Cn n)) :
    let s := c.target ∩ c.symm ⁻¹' A
    let F := q ∘ c.symm
    let good := {z | z ∈ s ∧ Function.Injective (lowering F z)}
    IsOpen good ∧ s ⊆ closure good ∧ ∀ z, ∀ hz : z ∈ good,
      ∀ {H : Set (End ℂ V)} (hH : H ⊆ CentralPolarization.germFixing M (fun y ↦ (F y).fil) z),
      let h : Horizontal (fun y ↦ (F y).fil) z := hh c z hz.1.1 hz.1.2
      Function.Injective (centralLowering h hH) ∧ Function.Injective (centralArrow h hH 0) ∧
      ∃ β : Basis (Fin n) ℂ (Dual ℂ (Cn n)), ∀ j, β j ∈ entries
        (U := ↥((grading (F z)).centralPiece H 0))
        (T := ↥((grading (F z)).centralPiece H (0-1))) (centralArrow h hH 0) := by
  obtain ⟨ho,hd⟩ := (chart_immersion_iff hh).mp hi c
  refine ⟨ho,hd,fun z hz H hH ↦ ?_⟩
  have h : Horizontal (fun w ↦ ((q ∘ c.symm) w).fil) z := hh c z hz.1.1 hz.1.2
  have hk := (lowering_ker h).symm.trans (LinearMap.ker_eq_bot.mpr hz.2)
  have ha := (centralArrow_ker h hH).trans hk
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    apply hz.2
    exact congrArg (fun w : (grading (q (c.symm z))).centralPiece H (-1) ↦ w.val.val) huv
  · exact injective_of_arrow_ker (U := ↥((grading (q (c.symm z))).centralPiece H 0))
      (T := ↥((grading (q (c.symm z))).centralPiece H (0-1))) (a := centralArrow h hH 0) ha
  have e : finrank ℂ (Cn n) = n := by
    change finrank ℂ (Fin n → ℂ) = n
    rw [Module.finrank_pi, Fintype.card_fin]
  have hb := basis_of_entries (U := ↥((grading (q (c.symm z))).centralPiece H 0))
    (T := ↥((grading (q (c.symm z))).centralPiece H (0-1))) (a := centralArrow h hH 0) ha
  rw [e] at hb
  exact hb

end SmoothCharts

variable [FiniteDimensional ℂ E]

/-- Discreteness can be checked on any open subdomain of a single patch.
Neither finiteness of the marking group nor an immersive lift is required. -/
theorem theta_open_dense (i : S) {t : Set E} (ot : IsOpen t) (ht : t ⊆ Subtype.val '' P.U i)
    (h : ∀ y ∈ t, Horizontal (original D P i) y)
    (hi : ∀ y ∈ t, ∀ᶠ z in 𝓝 y, D.flag (P.F i z) = D.flag (P.F i y) → z = y) :
    let good := {x | x ∈ t ∧ LinearMap.ker (theta (centralFlag D P i) x 0) = ⊥}
    IsOpen good ∧ t ⊆ closure good := by
  have e : {x | x ∈ t ∧ LinearMap.ker (theta (centralFlag D P i) x 0) = ⊥} =
      {x | x ∈ t ∧ invisible (original D P i) x = ⊥} := by
    ext y
    apply and_congr_right
    intro hy
    obtain ⟨x,hx,rfl⟩ := ht hy
    rw [theta_ker D P i x hx (h _ hy)]
  dsimp only
  rw [e]
  exact immersion_of_discrete_flags (F := fun y ↦ D.flag (P.F i y)) ot h hi

section Cotangent
variable {R A I : Type} [CommRing R] [Algebra R ℂ] [IsLocalRing R]
  [IsLocalHom (algebraMap R ℂ)] [AddCommGroup A] [Module R A] {n : ℕ}

/-- Comparison is only a linear map on a residue fibre. Surjectivity of the
stalk map follows from the rank bound, the comparison of coefficients, and
local algebra. No comparison isomorphism is assumed. -/
theorem stalk_span (bA : Basis (Fin n) R A) (hn : n ≤ finrank ℂ E) (v : I → A)
    (r : (ℂ ⊗[R] A) →ₗ[ℂ] Dual ℂ E)
    (hs : Submodule.span ℂ (Set.range fun i ↦ r (1 ⊗ₜ[R] v i)) = ⊤) :
    Submodule.span R (Set.range v) = ⊤ := by
  let := Module.Finite.of_basis bA
  let := Module.Finite.of_basis (bA.baseChange ℂ)
  have hsur : Function.Surjective r := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  have he : finrank ℂ (ℂ ⊗[R] A) = finrank ℂ (Dual ℂ E) := by
    apply le_antisymm _ (LinearMap.finrank_le_finrank_of_surjective hsur)
    simpa only [finrank_eq_card_basis (bA.baseChange ℂ), Fintype.card_fin,
      Subspace.dual_finrank_eq] using hn
  let e := LinearEquiv.ofBijective r
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hsur,hsur⟩
  apply IsLocalRing.span_eq_top_of_dual_field (A := R) (K := ℂ) (v := v)
  intro δ hd
  let d := (δ.liftBaseChange ℂ).comp e.symm.toLinearMap
  have hk : (⊤ : Submodule ℂ (Dual ℂ E)) ≤ LinearMap.ker d := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change δ.liftBaseChange ℂ (e.symm (e (1 ⊗ₜ[R] v i))) = 0
    rw [e.symm_apply_apply, LinearMap.liftBaseChange_tmul, hd, smul_zero]
  apply LinearMap.ext
  intro w
  have hw := hk (show e (1 ⊗ₜ[R] w) ∈ ⊤ from Submodule.mem_top)
  change δ.liftBaseChange ℂ (e.symm (e (1 ⊗ₜ[R] w))) = 0 at hw
  rwa [e.symm_apply_apply, LinearMap.liftBaseChange_tmul, one_smul] at hw

end Cotangent

section Comparison
open AlgebraicGeometry OAI.NumberTheory.Transcendence Positive.Active.Higgs
variable {X : Scheme.{0}} [IsIntegral X] {A U : ModSh.{0,0,0} X.𝒪} (C : Grading A U)

/-- A complex point determines the scalar action on the cotangent fibre. -/
abbrev Fiber (A : ModSh.{0,0,0} X.𝒪) (x : X.pt ℂ) :=
  letI := x.evalOs.toAlgebra
  ℂ ⊗[X.Os x.support] A x.support

/-- Read the algebraic contraction in analytic coordinates. The reading
map need not come equipped with an inverse. -/
def coefficients (x : X.pt ℂ) (r : Fiber A x →ₗ[ℂ] Dual ℂ E) : Submodule ℂ (Dual ℂ E) :=
  letI := x.evalOs.toAlgebra
  Submodule.span ℂ (Set.range fun z : C.source x.support ↦
    r (1 ⊗ₜ[X.Os x.support] C.contraction x.support z))

/-- It suffices to compare the selected individual entries. Only the stalk of
`A` at the comparison point needs a basis. -/
theorem surjective_of_basis (x : X.pt ℂ) (r : Fiber A x →ₗ[ℂ] Dual ℂ E)
    {n : ℕ} (bA : Basis (Fin n) (X.Os x.support) (A x.support)) (hn : n ≤ finrank ℂ E)
    {ι : Type} (β : Basis ι ℂ (Dual ℂ E)) (hc : ∀ j, β j ∈ coefficients C x r) :
    Function.Surjective (C.contraction x.support) := by
  let := x.evalOs.toAlgebra
  have : IsLocalHom (algebraMap (X.Os x.support) ℂ) := inferInstanceAs (IsLocalHom x.evalOs)
  apply LinearMap.range_eq_top.mp
  rw [← Submodule.span_eq (LinearMap.range (C.contraction x.support))]
  apply stalk_span bA hn (C.contraction x.support) r
  change coefficients C x r = ⊤
  apply top_unique
  rw [← β.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact hc j

/-- Local comparison of first jets. The sections need only generate the source
at the centre, and the functionals need only separate the target grade there.
The family `z` may consist of elementary tensors of just one algebraic arrow. -/
def Jets (F : E → Flag M) (y : E) (p : ℤ) (x : X.pt ℂ)
    (r : Fiber A x →ₗ[ℂ] Dual ℂ E) : Prop :=
  letI := x.evalOs.toAlgebra
  ∃ (I J : Type) (s : I → E → V) (l : J → Dual ℂ ((F y).grade (p-1)))
      (z : I → J → C.source x.support),
    (∀ i, IsSection (fun w ↦ (F w).fil) y p (s i)) ∧
    Submodule.span ℂ (Set.range fun i ↦
      (⟨(F y).Q p (s i y), (F y).Q_mem _ _⟩ : (F y).grade p)) = ⊤ ∧
    (∀ v, (∀ j, l j v = 0) → v = 0) ∧
    ∀ i j u, r (1 ⊗ₜ[X.Os x.support] C.contraction x.support (z i j)) u =
      l j ⟨(F y).Q (p-1) (fderiv ℂ (s i) y u), (F y).Q_mem _ _⟩

variable {C}

/-- The first-jet comparison controls all matrix coefficients, even at a
rank-drop point. This proof does not use an immersion or a stalk rank. -/
theorem Jets.contains {F : E → Flag M} {y : E} {p : ℤ} {x : X.pt ℂ}
    {r : Fiber A x →ₗ[ℂ] Dual ℂ E} (hc : Jets C F y p x r)
    (h : Horizontal (fun w ↦ (F w).fil) y) :
    Submodule.span ℂ (entries (theta F y p)) ≤ coefficients C x r := by
  let := x.evalOs.toAlgebra
  obtain ⟨I,J,s,l,z,hs,hg,hl,hz⟩ := hc
  have hk : (coefficients C x r).dualCoannihilator ≤ LinearMap.ker (theta F y p) := by
    intro u hu
    rw [LinearMap.mem_ker, ← LinearMap.ker_eq_top]
    apply top_unique
    rw [← hg]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    apply hl
    intro j
    have e := (Submodule.mem_dualCoannihilator u).mp hu
      (r (1 ⊗ₜ[X.Os x.support] C.contraction x.support (z i j)))
      (Submodule.subset_span ⟨z i j,rfl⟩)
    rw [hz] at e
    have he : theta F y p u ⟨(F y).Q p (s i y), (F y).Q_mem _ _⟩ =
        ⟨(F y).Q (p-1) (fderiv ℂ (s i) y u), (F y).Q_mem _ _⟩ :=
      Subtype.ext (theta_section h (hs i) u)
    exact (congrArg (l j) he).trans e
  rw [entries_span]
  exact (Submodule.dualAnnihilator_anti hk).trans_eq
    Subspace.dualCoannihilator_dualAnnihilator_eq

/-- A single dense set of jet comparisons suffices on one nonempty open
subdomain. In particular the comparisons need not be at a prescribed point. -/
def ComparedOn (i : S) (t : Set E) (C : Grading A U) : Prop :=
  t ⊆ closure {y | y ∈ t ∧ ∃ (x : X.pt ℂ) (r : Fiber A x →ₗ[ℂ] Dual ℂ E),
    Jets C (centralFlag D P i) y 0 x r}

theorem exists_surjective (i : S) {t : Set E} (ot : IsOpen t) (nt : t.Nonempty)
    (ht : t ⊆ Subtype.val '' P.U i) (h : ∀ y ∈ t, Horizontal (original D P i) y)
    (hi : ∀ y ∈ t, ∀ᶠ z in 𝓝 y, D.flag (P.F i z) = D.flag (P.F i y) → z = y)
    {n : ℕ} (hA : A.VBOfRank n) (hn : n ≤ finrank ℂ E) (hc : ComparedOn D P i t C) :
    ∃ x : X.pt ℂ, Function.Surjective (C.contraction x.support) := by
  obtain ⟨ho,hd⟩ := theta_open_dense D P i ot ht h hi
  obtain ⟨a,ha⟩ := nt
  obtain ⟨b,hb⟩ := (mem_closure_iff_frequently.mp (hd ha)).exists
  obtain ⟨y,⟨hy,x,r,hj⟩,_,hk⟩ := ((mem_closure_iff_frequently.mp (hc hb.1)).and_eventually
    (ho.eventually_mem hb)).exists
  obtain ⟨w,hw,rfl⟩ := ht hy
  have hh := (chart_variation D P i w hw (h _ hy)).2.1.congr (centralFlag_germ D P i w hw).symm
  obtain ⟨β,hβ⟩ := basis_of_entries hk
  obtain ⟨bA⟩ := hA.exists_os_basis x.support
  exact ⟨x, surjective_of_basis C x r bA hn β fun j ↦
    hj.contains hh (Submodule.subset_span (hβ j))⟩

theorem detects_and_separates (i : S) {t : Set E} (ot : IsOpen t) (nt : t.Nonempty)
    (ht : t ⊆ Subtype.val '' P.U i) (h : ∀ y ∈ t, Horizontal (original D P i) y)
    (hi : ∀ y ∈ t, ∀ᶠ z in 𝓝 y, D.flag (P.F i z) = D.flag (P.F i y) → z = y)
    {n : ℕ} (hA : A.VBOfRank n) (hn : n ≤ finrank ℂ E) (hc : ComparedOn D P i t C) :
    (∃ x : X.pt ℂ, C.DetectsAt x) ∧ C.Separates := by
  obtain ⟨x,hx⟩ := exists_surjective D P i ot nt ht h hi hA hn hc
  exact ⟨⟨x,C.detects_of_stalk x hx⟩,C.separates_of_stalk hA hx⟩

end Comparison

end Q478.Twelve.PolarizedDifferential
