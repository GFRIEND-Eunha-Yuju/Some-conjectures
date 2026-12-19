import SixFibreGerms
import SixSliceEvaluation
import ArcSelberg
import PathAlgebraic
import WholeNormalFinite
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

/-!
# §6.1. The finite obstruction on an arbitrary resolution fibre

The deck transformations coming from markings need not act freely, and equality
of evaluated flags is not equality of ambient germs. We keep the full permutation
of germs. Over a constant observed period its image is a subquotient of the
finite stabilizer of a single positive flag. No factorization of the resolution
or local fundamental group comparison enters this assertion.

A finite family of transition labels and a torsion-free refinement give a
finite quotient detecting this obstruction. On a smooth complex resolution
Riemann existence realizes the quotient on the *whole* resolution. We count
connected components of scheme fibres of the resulting composite.

The relative normalization gives a second, local test. A failure of descent
forces a finite surjection from a normal scheme, étale on the original open,
whose fibre is nowhere reduced at an exceptional point.

For each prime divisor of the germ image order we also construct a free cyclic
symmetry on a connected finite étale cover of a resolution component. It descends
to a symmetry with a ramified fixed point on a finite normal cover of the base.
Properness excludes every invariant valuation trait through that point coming
from the original open. Exclusion of these base obstructions suffices for
representatives; it is not proved here that klt implies this exclusion.
-/

noncomputable section
open Set Topology Filter AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm
open Positive.ResolutionGerms Positive.ResolutionAnalytic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.TheoremSix.KltGerm

open private mem_move Patch.horizontal_branch Patch.branch_orbit from ResolutionGerms
open private eval_continuous from SixFibreGerms
open private fibre_image_singleton from ResolutionAnalytic

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V}

section Stabilizer

omit [FiniteDimensional ℂ V] in
private theorem move_one (F : Flag M) : move 1 F = F := by
  apply MumfordTate.H.VHS.Flag.ext
  ext i v
  exact mem_move 1 F i v

omit [FiniteDimensional ℂ V] in
private theorem move_mul (g h : Marking M) (F : Flag M) :
    move (g * h) F = move g (move h F) := by
  apply MumfordTate.H.VHS.Flag.ext
  ext i v
  obtain ⟨w, rfl⟩ := (g * h).val.surjective v
  exact (mem_move (g * h) F i w).trans
    ((mem_move g (move h F) i (h.val w)).trans (mem_move h F i w)).symm

/-- The value stabilizer, not the (potentially much smaller) germ stabilizer. -/
def isotropy (F : Flag M) : Subgroup (Marking M) where
  carrier := {g | move g F = F}
  one_mem' := move_one F
  mul_mem' {g h} hg hh := (move_mul g h F).trans ((congrArg (move g) hh).trans hg)
  inv_mem' {g} hg := by
    change move g⁻¹ F = F
    conv_lhs => arg 2; rw [← show move g F = F from hg]
    rw [← move_mul, inv_mul_cancel, move_one]

/-- Marking invariance of the polarized energy. We work directly with the
project's `Marking` and `move`, as in the VHS action argument. -/
private theorem energy_move (F : Flag M) (g : Marking M) (v : V) :
    (move g F).energy (g.val v) = F.energy v := by
  have P (i : ℤ) : (move g F).P i (g.val v) = g.val (F.P i v) := by
    refine (move g F).eq_of_h ((move g F).P_mem _ _)
      ((mem_move ..).mpr (F.P_mem ..)) ?_
    intro w hw
    rw [(move g F).h_P _ hw]
    obtain ⟨x, rfl⟩ := g.val.surjective w
    rw [g.property.1, g.property.1, F.h_P _ ((mem_move ..).mp hw)]
  simp only [Flag.energy, Flag.mass_stair, Flag.stair, P, g.property.1]

/-- A discrete closed spanning marking suffices. No lattice basis is assumed. -/
theorem finite_isotropy (F : Flag M) : Finite (isotropy F) := by
  obtain ⟨c, hc, h⟩ := (isCompact_sphere (0 : V) 1).exists_forall_le'
    (Flag.continuous_energy (continuous_const (y := F)) continuous_id).continuousOn
    (fun z hz ↦ F.energy_pos (by rintro rfl; simp at hz))
  have bound (v : V) : c * ‖v‖ ^ 2 ≤ F.energy v := by
    by_cases hv : v = 0
    · subst v; simp
    have vn := norm_pos_iff.mpr hv
    have he : c ≤ F.energy (‖v‖⁻¹ • v) := h _ (by simp [norm_smul, vn.ne'])
    rw [F.energy_smul] at he
    field_simp at he
    exact he
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := ℂ) M.Λ).mp (by rw [M.spans]; exact Module.Finite.fg_top)
  let A (v : s) := Metric.closedBall (0 : V) (Real.sqrt (F.energy v.val / c)) ∩ M.Λ
  have fin (v : s) : (A v).Finite :=
    ((isCompact_closedBall ..).inter_right M.closed).finite (M.discrete.mono inter_subset_right)
  have : ∀ v : s, Finite (A v) := fun v ↦ (fin v).to_subtype
  let ev (g : isotropy F) (v : s) : A v := ⟨g.val.val v.val, by
    refine ⟨?_, (g.val.property.2 _).mpr (hs v.property)⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀' hc]
    have he := energy_move F g.val v.val
    rw [show move g.val F = F from g.property] at he
    exact (bound _).trans_eq he⟩
  refine Finite.of_injective ev fun g k e ↦ Subtype.ext (Subtype.ext ?_)
  apply LinearEquiv.toLinearMap_injective
  exact LinearMap.ext_on (hspan.symm.trans M.spans) fun v hv ↦
    congrArg Subtype.val (congrFun e ⟨v, hv⟩)

end Stabilizer

variable {K : Type} [Field K] {R : Scheme.{0}} {ρ : R ⟶ Sp K} {s : (Sp K).pt ℂ}
    {obs : ρ.An s → Set (Fil V)}

/-- Sheets of the ambient, not the fibrewise, horizontal germ covering. -/
abbrev Sheets (M : Model V) (obs : ρ.An s → Set (Fil V)) (y : ρ.An s) :=
  ↥((Point.base : FlagGerm M obs → ρ.An s) ⁻¹' {y})

section Deck

variable {y : ρ.An s}

private def relabel (g : Marking M) (d : FlagGerm M obs) : FlagGerm M obs :=
  ⟨d.base, Germ.map (move g) d.germ, by
    obtain ⟨i,b,hi,hb⟩ := d.represented
    refine ⟨i,g*b,hi,?_⟩
    rw [hb, Germ.map_coe, Germ.coe_eq]
    exact Eventually.of_forall fun z ↦ (move_mul g b (i.flags z)).symm⟩

omit [FiniteDimensional ℂ V] in
private theorem relabel_eq (g : Marking M) (i : Patch M obs) (b : Marking M) (t : i.domain) :
    relabel g (sectionAt _ _ i b t) = sectionAt _ _ i (g*b) t := by
  have he : move g ∘ i.branch b = i.branch (g*b) :=
    funext fun z ↦ (move_mul g b (i.flags z)).symm
  simp only [relabel, sectionAt, Germ.map_coe, he]

omit [FiniteDimensional ℂ V] in
private theorem continuous_relabel (g : Marking M) :
    Continuous (relabel g : FlagGerm M obs → _) := by
  refine continuous_def.mpr fun U hu ↦ LiftGerm.open_iff.mpr fun i b ↦ ?_
  rw [← preimage_comp, show relabel g ∘ sectionAt _ _ i b = sectionAt _ _ i (g*b) from
    funext (relabel_eq g i b)]
  exact LiftGerm.open_iff.mp hu _ _

private def act (g : Marking M) (d : Sheets M obs y) : Sheets M obs y :=
  ⟨relabel g d.val, d.property⟩

omit [FiniteDimensional ℂ V] in
private theorem act_one (d : Sheets M obs y) : act 1 d = d := by
  rcases d with ⟨⟨z,w,⟨i,b,hi,hb⟩⟩,hd⟩
  subst w
  apply Subtype.ext
  exact (relabel_eq 1 i b ⟨z,hi⟩).trans (by rw [one_mul]; rfl)

omit [FiniteDimensional ℂ V] in
private theorem act_mul (g h : Marking M) (d : Sheets M obs y) :
    act (g*h) d = act g (act h d) := by
  rcases d with ⟨⟨z,w,⟨i,b,hi,hb⟩⟩,hd⟩
  subst w
  apply Subtype.ext
  change relabel (g*h) (sectionAt _ _ i b ⟨z,hi⟩) = relabel g (relabel h (sectionAt _ _ i b ⟨z,hi⟩))
  rw [relabel_eq, relabel_eq, relabel_eq, mul_assoc]

omit [FiniteDimensional ℂ V] in
private theorem act_value (g : Marking M) (d : Sheets M obs y) :
    (act g d).val.germ.value = move g d.val.germ.value := by
  obtain ⟨i,b,_,hb⟩ := d.val.represented
  change (Germ.map (move g) d.val.germ).value = _
  rw [hb]; rfl

private theorem transitive (h : LocalLifts M obs) (d e : Sheets M obs y) :
    ∃ g : Marking M, act g d = e := by
  rcases d with ⟨⟨z,w,⟨i,a,hi,ha⟩⟩,hd⟩
  rcases e with ⟨⟨z',w',⟨j,b,hj,hb⟩⟩,he⟩
  change z = y at hd
  change z' = y at he
  subst z z' w w'
  obtain ⟨k,hy,hs⟩ := h.patch y ((i.isOpen.inter j.isOpen).mem_nhds ⟨hi,hj⟩)
  obtain ⟨g,hg⟩ := overlap (F := j.branch b) (G := i.branch a) k.isOpen k.connected
    (fun z hz ↦ Patch.horizontal_branch j b z (hs hz).2)
    (fun z hz ↦ Patch.horizontal_branch i a z (hs hz).1)
    (fun z hz ↦ (Patch.branch_orbit j b z (hs hz).2).trans (Patch.branch_orbit i a z (hs hz).1).symm)
  have hge : Germ.map (move g) (↑(i.branch a) : (𝓝 y).Germ (Flag M)) = ↑(j.branch b) := by
    rw [Germ.map_coe, Germ.coe_eq]
    exact (k.isOpen.eventually_mem hy).mono fun _ hz ↦ (hg hz).symm
  refine ⟨g,Subtype.ext ?_⟩
  simp only [act, relabel, hge]

private theorem commute (h : LocalLifts M obs) (g : Marking M)
    (γ : Path.Homotopic.Quotient y y) (d : Sheets M obs y) :
    h.covering.monodromy γ (act g d) = act g (h.covering.monodromy γ d) := by
  let r : C(FlagGerm M obs, FlagGerm M obs) := ⟨relabel g,continuous_relabel g⟩
  apply h.covering.monodromy_eq_of_map_eq ((h.covering.liftPathQuotient γ d).map r)
  rw [← Path.Homotopic.Quotient.map_comp]
  exact h.covering.map_liftPathQuotient γ d

end Deck

section Image

variable {T : Type} [TopologicalSpace T]

/-- The full permutation representation on the ambient sheets along a map. -/
def mon (h : LocalLifts M obs) (f : C(T, ρ.An s)) (a : T) :
    FundamentalGroup T a →* Equiv.Perm (Sheets M obs (f a)) :=
  (h.covering.monodromyPerm (f a)).comp (FundamentalGroup.map f a)

/-- Along a path of constant observation, the *evaluated* flag does not move. -/
theorem value_transport (h : LocalLifts M obs) (f : C(T, ρ.An s))
    (hc : ∀ u v, obs (f u) = obs (f v)) {a b : T} (γ : Path.Homotopic.Quotient a b)
    (d : Sheets M obs (f a)) :
    (h.covering.monodromy (γ.map f) d).val.germ.value = d.val.germ.value := by
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ =>
    let β := γ.map f.continuous
    have he : β 0 = d.val.base := β.source.trans d.property.symm
    let L := h.covering.liftPath β d.val he
    have hl : ∀ z, (L z).base = β z := congrFun (h.covering.liftPath_lifts β d.val he)
    let B := fun z ↦ (L z).germ.value
    have hB : Continuous B := eval_continuous β.continuous L.continuous hl
    have cnt : (range B).Countable := by
      apply (countable_orbit_fibre M (obs (f a))).mono
      rintro _ ⟨z,rfl⟩
      obtain ⟨i,g,hi,hg⟩ := (L z).represented
      have eq := (Patch.branch_orbit i g _ hi).trans ((congrArg obs (hl z)).trans (hc (γ z) a))
      change M.orbit (L z).germ.value.fil = obs (f a)
      rw [hg]
      exact eq
    have eq := fibre_image_singleton (isCompact_range hB) (isPreconnected_range hB) cnt
      (mem_range_self 1) (mem_range_self 0)
    change B 1 = _
    exact eq.trans (congrArg (fun u : FlagGerm M obs ↦ u.germ.value)
      (h.covering.liftPath_zero β d.val he))

variable {h : LocalLifts M obs} {f : C(T, ρ.An s)} {a : T}

private theorem commutes (r : (mon h f a).range) (g : Marking M) (d : Sheets M obs (f a)) :
    r.val (act g d) = act g (r.val d) := by
  obtain ⟨_,γ,rfl⟩ := r
  exact commute h g (γ.toPath.map f) d

/-- A permutation in the image is determined by its effect on one germ.
This does not assert that the marking action itself is free. -/
theorem image_ext (d : Sheets M obs (f a)) {r t : (mon h f a).range}
    (he : r.val d = t.val d) : r = t := by
  apply Subtype.ext
  apply Equiv.ext
  intro e
  obtain ⟨g,rfl⟩ := transitive h d e
  rw [commutes, commutes, he]

/-- Stabilizer of the whole germ inside the value stabilizer. -/
def inertia {y : ρ.An s} (d : Sheets M obs y) : Subgroup (isotropy d.val.germ.value) where
  carrier := {g | act g.val d = d}
  one_mem' := act_one d
  mul_mem' {g t} hg ht := (act_mul g.val t.val d).trans ((congrArg (act g.val) ht).trans hg)
  inv_mem' {g} hg := by
    change act g.val⁻¹ d = d
    conv_lhs => arg 2; rw [← show act g.val d = d from hg]
    rw [← act_mul, inv_mul_cancel, act_one]

/-- The subgroup of the value stabilizer realized by continuation at `d`.
The inverse compensates for the two commuting left actions. -/
private def realized (h : LocalLifts M obs) (f : C(T, ρ.An s)) (a : T)
    (d : Sheets M obs (f a)) : Subgroup (isotropy d.val.germ.value) where
  carrier := {g | ∃ r : (mon h f a).range, r.val d = act g.val⁻¹ d}
  one_mem' := ⟨1, by change d = act (1 : Marking M)⁻¹ d; rw [inv_one,act_one]⟩
  mul_mem' {g t} hg ht := by
    obtain ⟨r,hr⟩ := hg
    obtain ⟨u,hu⟩ := ht
    refine ⟨r*u,?_⟩
    change r.val (u.val d) = act (g.val * t.val)⁻¹ d
    rw [hu, commutes, hr, mul_inv_rev, act_mul]
  inv_mem' {g} hg := by
    obtain ⟨r,hr⟩ := hg
    refine ⟨r⁻¹,?_⟩
    change r.val.symm d = act g.val⁻¹⁻¹ d
    apply r.val.injective
    rw [Equiv.apply_symm_apply, inv_inv, commutes, hr, ← act_mul, mul_inv_cancel, act_one]

/-- The group of permutations is a **subquotient** of one finite flag
stabilizer, with the kernel explicitly given by its germ stabilizer. -/
theorem subquotient (h : LocalLifts M obs) (f : C(T, ρ.An s))
    (hc : ∀ u v, obs (f u) = obs (f v)) (a : T) (d : Sheets M obs (f a)) :
    ∃ H : Subgroup (isotropy d.val.germ.value), inertia d ≤ H ∧
      ∃ φ : H →* (mon h f a).range, Function.Surjective φ ∧ φ.ker = (inertia d).subgroupOf H := by
  let H := realized h f a d
  have hi : inertia d ≤ H := by
    intro g hg
    exact ⟨1, (show act g.val⁻¹ d = d from (inertia d).inv_mem hg).symm⟩
  choose u hu using fun g : H ↦ show ∃ r : (mon h f a).range, r.val d = act g.val.val⁻¹ d
    from g.property
  let φ : H →* (mon h f a).range := {
    toFun := u
    map_one' := by
      apply image_ext d
      rw [hu]
      change act (1 : Marking M)⁻¹ d = d
      rw [inv_one,act_one]
    map_mul' := by
      intro g k
      apply image_ext d
      change (u (g*k)).val d = (u g).val ((u k).val d)
      rw [hu,hu,commutes,hu]
      change act (g.val.val * k.val.val)⁻¹ d = _
      rw [mul_inv_rev,act_mul] }
  refine ⟨H,hi,φ,?_,?_⟩
  · rintro ⟨_, γ,rfl⟩
    let r := (mon h f a).rangeRestrict γ
    obtain ⟨g,hg⟩ := transitive h d (r.val d)
    have hfix : g ∈ isotropy d.val.germ.value := (act_value g d).symm.trans
      ((congrArg (fun z : Sheets M obs (f a) ↦ z.val.germ.value) hg).trans
        (value_transport h f hc γ.toPath d))
    let k : isotropy d.val.germ.value := ⟨g,hfix⟩
    have hr : r.val d = act k⁻¹.val⁻¹ d := by
      change r.val d = act g⁻¹⁻¹ d
      rw [inv_inv, hg]
    let z : H := ⟨k⁻¹,r,hr⟩
    exact ⟨z,image_ext d ((hu z).trans hr.symm)⟩
  · ext g
    change u g = 1 ↔ g.val ∈ inertia d
    rw [← inv_mem_iff]
    change u g = 1 ↔ act g.val.val⁻¹ d = d
    rw [← hu]
    exact ⟨fun e ↦ by rw [e]; rfl, fun e ↦ image_ext d e⟩

/-- In particular the order divides the *effective* number of branches,
not just the factorial of some bound for an orbit. -/
theorem order_dvd (h : LocalLifts M obs) (f : C(T, ρ.An s))
    (hc : ∀ u v, obs (f u) = obs (f v)) (a : T) (d : Sheets M obs (f a)) :
    Nat.card (mon h f a).range ∣ (inertia d).index := by
  obtain ⟨H,hi,φ,hφ,hk⟩ := subquotient h f hc a d
  have he : Nat.card (mon h f a).range = (inertia d).relIndex H := by
    change _ = ((inertia d).subgroupOf H).index
    rw [← hk, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ, Nat.card_congr
      (Subgroup.topEquiv : (⊤ : Subgroup (mon h f a).range) ≃* _).toEquiv]
  rw [he]
  exact Subgroup.relIndex_dvd_index_of_le hi

/-- Finite local monodromy on **all** ambient germs, even when the space of
sheets is infinite. No connectedness, compactness or smoothness of T is needed. -/
theorem finite_mon (h : LocalLifts M obs) (f : C(T, ρ.An s))
    (hc : ∀ u v, obs (f u) = obs (f v)) (a : T) : Finite (mon h f a).range := by
  obtain ⟨i,hi,_⟩ := h.patch (f a) univ_mem
  let d : Sheets M obs (f a) := ⟨sectionAt _ _ i 1 ⟨f a,hi⟩,rfl⟩
  have := finite_isotropy d.val.germ.value
  exact Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne'
    ((order_dvd h f hc a d).trans (inertia d).index_dvd_card))

end Image

section Realization

open OAI.NumberTheory.Transcendence.Curves

/-- Restricting to a clopen subset of the total space still gives a covering
on a locally connected base. Shrink to a connected trivializing open so that
membership in the clopen is constant on each sheet. -/
private theorem clopen_cover {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    [LocallyConnectedSpace X] {p : E → X} (hp : IsCoveringMap p)
    {C : Set E} (hC : IsClopen C) : IsCoveringMap (p ∘ (Subtype.val : C → E)) := by
  intro x
  obtain ⟨hd,U,hx,ho,_,H,hH⟩ := hp x
  obtain ⟨W,⟨hw,hxw,hwc⟩,hs⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp
    (ho.mem_nhds hx)
  let := isConnected_iff_connectedSpace.mp hwc
  let k : W → U := Set.inclusion hs
  have hk : Continuous k := (IsEmbedding.inclusion hs).continuous
  let J := {i : Pfiber p x | (H.symm (⟨x,hx⟩,i)).val ∈ C}
  let b (z : W) (i : Pfiber p x) := (H.symm (k z,i)).val
  have mem (i : Pfiber p x) (z w : W) (hz : b z i ∈ C) : b w i ∈ C := by
    have c : Continuous (fun u ↦ b u i) := continuous_subtype_val.comp
      (H.symm.continuous.comp (hk.prodMk continuous_const))
    change w ∈ (fun u ↦ b u i) ⁻¹' C
    rw [(hC.preimage c).eq_univ ⟨z,hz⟩]
    exact mem_univ w
  let q := p ∘ (Subtype.val : C → E)
  let j (u : ↥(q ⁻¹' W)) : ↥(p ⁻¹' U) := ⟨u.val.val,hs u.property⟩
  have cj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have ej (u : ↥(q ⁻¹' W)) : H (j u) = (k ⟨q u.val,u.property⟩,(H (j u)).2) :=
    Prod.ext (Subtype.ext (hH _)) rfl
  have bj (u : ↥(q ⁻¹' W)) : b ⟨q u.val,u.property⟩ (H (j u)).2 = u.val.val := by
    unfold b
    rw [← ej, H.symm_apply_apply]
  have proj (z : W) (i : Pfiber p x) : p (b z i) = z.val := by
    have e := (hH (H.symm (k z,i))).symm
    rw [H.apply_symm_apply] at e
    exact e
  have cq : Continuous q := hp.continuous.comp continuous_subtype_val
  let e : ↥(q ⁻¹' W) ≃ₜ W × J := {
    toFun := fun u ↦ (⟨q u.val,u.property⟩,⟨(H (j u)).2,
      mem _ ⟨q u.val,u.property⟩ ⟨x,hxw⟩ (by rw [bj]; exact u.val.property)⟩)
    invFun := fun w ↦ ⟨⟨b w.1 w.2.val,mem _ ⟨x,hxw⟩ w.1 w.2.property⟩,
      show p (b w.1 w.2.val) ∈ W by rw [proj]; exact w.1.property⟩
    left_inv := fun u ↦ Subtype.ext (Subtype.ext (bj u))
    right_inv := by
      intro w
      refine Prod.ext (Subtype.ext (proj _ _)) (Subtype.ext ?_)
      exact congrArg Prod.snd (H.apply_symm_apply (k w.1,w.2.val))
    continuous_toFun := ((cq.comp continuous_subtype_val).subtype_mk _).prodMk
      ((H.continuous.comp cj).snd.subtype_mk _)
    continuous_invFun := ((continuous_subtype_val.comp (H.symm.continuous.comp
      ((hk.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))).subtype_mk
        _).subtype_mk _ }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ↥J)
    ⟨inferInstance, W,hxw,hw,hw.preimage cq,e,fun _ ↦ rfl⟩

/-- The degree of a connected subcover is the order of the *whole* image,
not only the length of some orbit. Here `r` embeds the subcover into the
ambient germs over the given map. -/
private theorem degree_eq {T D : Type} [TopologicalSpace T] [TopologicalSpace D]
    [LocallyPathConnectedSpace T] [ConnectedSpace D]
    (h : LocalLifts M obs) (f : C(T, ρ.An s)) {q : D → T} (hq : IsCoveringMap q)
    (r : C(D, FlagGerm M obs)) (hr : ∀ z, (r z).base = f (q z)) (hi : Function.Injective r)
    (a : T) (v : Pfiber q a) :
    Nat.card (Pfiber q a) = Nat.card (mon h f a).range := by
  let e : Pfiber q a → Sheets M obs (f a) := Covering.fiberMap hr a
  have he : Function.Injective e := fun _ _ eq ↦ Subtype.ext (hi (congrArg Subtype.val eq))
  have hn (γ : FundamentalGroup T a) :
      (mon h f a γ) (e v) = e (hq.monodromy γ.toPath v) :=
    Covering.monodromy_natural hq h.covering f r.continuous hr γ.toPath v
  have hrange (u : (mon h f a).range) : ∃ w : Pfiber q a, e w = u.val (e v) := by
    obtain ⟨_,γ,rfl⟩ := u
    exact ⟨_,(hn γ).symm⟩
  choose l hl using hrange
  symm
  apply Nat.card_eq_of_bijective l
  constructor
  · intro u w eq
    exact image_ext (e v) ((hl u).symm.trans ((congrArg e eq).trans (hl w)))
  · intro z
    obtain ⟨γ,hγ⟩ := ((Covering.connected_iff hq).mp inferInstance).2 a a v z
    let g := FundamentalGroup.fromPath γ
    exact ⟨(mon h f a).rangeRestrict g, he ((hl _).trans ((hn g).trans (congrArg e hγ)))⟩

/-- Actual finite connected topological cover carrying the desired ambient
lift. It is the component of the pullback covering through the prescribed
sheet, not a cover of the smooth part of the fibre. -/
theorem exists_finite_cover (h : LocalLifts M obs) (S : Set (ρ.An s))
    [ConnectedSpace S] [LocallyPathConnectedSpace S]
    (hc : ∀ u v : S, obs u.val = obs v.val) (a : S) (d : Sheets M obs a.val) :
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : ConnectedSpace D) (q : D → S)
      (r : C(D, FlagGerm M obs)), FinCovering q ∧ Function.Surjective q ∧
      Function.Injective r ∧ (∀ z, (r z).base = (q z).val) ∧ d.val ∈ range r ∧
      (∀ z, (r z).germ.value = d.val.germ.value) ∧
      ∀ b : S, Nat.card (Pfiber q b) = Nat.card
        (mon h (⟨Subtype.val,continuous_subtype_val⟩ : C(S,ρ.An s)) b).range := by
  let i : C(S, ρ.An s) := ⟨Subtype.val,continuous_subtype_val⟩
  let E := (Point.base : FlagGerm M obs → ρ.An s) ⁻¹' S
  let p : E → S := S.restrictPreimage Point.base
  have hp : IsCoveringMap p := h.covering.restrictPreimage S
  let := Covering.locallyPath hp
  let u : E := ⟨d.val,show d.val.base ∈ S by rw [show d.val.base = a.val from d.property]; exact a.property⟩
  let C := connectedComponent u
  let q : C → S := p ∘ Subtype.val
  have hq : IsCoveringMap q := clopen_cover hp isClopen_connectedComponent
  let := isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := u))
  let : PathConnectedSpace S := .of_locallyPathConnectedSpace
  let z₀ : C := ⟨u,mem_connectedComponent⟩
  let v : Pfiber q a := ⟨z₀,Subtype.ext d.property⟩
  let r : C(C,FlagGerm M obs) := ⟨fun z ↦ z.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
  have hi : Function.Injective r := fun _ _ eq ↦ Subtype.ext (Subtype.ext eq)
  have hr : ∀ z, (r z).base = i (q z) := fun _ ↦ rfl
  have sur (b : S) : ∃ z, q z = b := by
    obtain ⟨γ⟩ := PathConnectedSpace.joined a b
    exact ⟨_,(hq.monodromy (.mk γ) v).property⟩
  have card (b : S) : Nat.card (Pfiber q b) = Nat.card (mon h i b).range := by
    obtain ⟨w, hw⟩ := sur b
    exact degree_eq h i hq r hr hi b ⟨w,hw⟩
  refine ⟨C,inferInstance,inferInstance,q,r,⟨hq,?_⟩,sur,hi,hr,⟨z₀,rfl⟩,?_,card⟩
  · intro b
    have := finite_mon h i hc b
    exact finite_coe_iff.mp (Nat.finite_of_card_ne_zero ((card b).trans_ne Nat.card_pos.ne'))
  · intro z
    obtain ⟨γ,hγ⟩ := ((Covering.connected_iff hq).mp inferInstance).2 a (q z) v ⟨z,rfl⟩
    have eq := Covering.monodromy_natural hq h.covering i r.continuous hr γ v
    rw [hγ] at eq
    have ev := value_transport h i hc γ (Covering.fiberMap hr a v)
    rw [eq] at ev
    exact ev

end Realization

section ProperDescent

open KltTopology
open private Leaf push leafTopology push_surjective same_leaf in_sheet sheet_open_iff
  push_monodromy from SixFibreStep
attribute [local instance] leafTopology

variable {X : Type} [TopologicalSpace X]

/-- A single section on a connected open splits this particular covering:
change marking to prescribe its value at any chosen point. -/
private theorem prescribe (h : LocalLifts M obs) {T : Set (ρ.An s)}
    (A : C(T, FlagGerm M obs)) (ha : ∀ t, (A t).base = t.val)
    (u : T) (z : Sheets M obs u.val) :
    ∃ B : C(T, FlagGerm M obs), (∀ t, (B t).base = t.val) ∧ B u = z.val := by
  obtain ⟨g,hg⟩ := transitive h ⟨A u,ha u⟩ z
  exact ⟨⟨relabel g ∘ A,(continuous_relabel g).comp A.continuous⟩,
    ha,congrArg Subtype.val hg⟩

/-- Descend just one transitive germ covering. Unlike the endpoint-cover
argument we do not split arbitrary coverings on the neighbourhood. Index
sheets by actual sections, not changes of marking, which may have stabilizers. -/
private theorem descend_germs (f : C(ρ.An s,X)) (h : LocalLifts M obs)
    (hp : IsQuotientMap f) (hc : ∀ x, IsConnected (f ⁻¹' {x}))
    (hs : ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ T : Set (ρ.An s),
      IsOpen T ∧ IsConnected T ∧ f ⁻¹' V ⊆ T ∧
        ∃ A : C(T,FlagGerm M obs), ∀ t, (A t).base = t.val) :
    ∀ y (z : Sheets M obs y), KernelFixes f h.covering z := by
  let q := (Point.base : FlagGerm M obs → ρ.An s)
  let p := (Leaf.base : Leaf f q → X)
  have hd : IsCoveringMap p := by
    intro x
    obtain ⟨V,hv,hx,T,ht,hct,sub,A,ha⟩ := hs x
    let := isConnected_iff_connectedSpace.mp hct
    let I := {B : C(T,FlagGerm M obs) // ∀ t, (B t).base = t.val}
    let _ : TopologicalSpace I := ⊥
    let _ : DiscreteTopology I := ⟨rfl⟩
    let _ : Nonempty I := ⟨⟨A,ha⟩⟩
    let U (i : I) := (push f q ∘ i.val) '' ((f ∘ Subtype.val) ⁻¹' V)
    have proj (i : I) (t : T) : p (push f q (i.val t)) = f t.val := congrArg f (i.property t)
    have op (i : I) {W : Set X} (hw : W ⊆ V) : IsOpen W ↔ IsOpen (p ⁻¹' W ∩ U i) :=
      sheet_open_iff hp h.covering ht sub i.val i.property hw
    have inj (i : I) : InjOn p (U i) := by
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,_,rfl⟩ e
      exact same_leaf hc i.val i.property u v (((proj i u).symm.trans e).trans (proj i v))
        ((preimage_mono (singleton_subset_iff.mpr (show f u.val ∈ V from hu))).trans sub)
    have sur (i : I) : SurjOn p (U i) V := by
      rintro b hb
      obtain ⟨w,rfl⟩ := hp.surjective b
      exact ⟨_,⟨⟨w,sub hb⟩,hb,rfl⟩,proj i ⟨w,sub hb⟩⟩
    have disj : Pairwise (fun i j ↦ Disjoint (U i) (U j)) := by
      intro i j hij
      apply disjoint_left.mpr
      rintro _ ⟨u,hu,rfl⟩ ⟨v,_,e⟩
      obtain ⟨w,hw⟩ := in_sheet h.covering i.val i.property u
        ((preimage_mono (singleton_subset_iff.mpr (show f u.val ∈ V from hu))).trans sub)
        (z := j.val v) e.symm
      have ew : w = v := Subtype.ext (((i.property w).symm.trans (congrArg q hw)).trans (j.property v))
      subst w
      exact hij (Subtype.ext (ContinuousMap.ext fun t ↦ congrFun
        (h.covering.eq_of_comp_eq i.val.continuous j.val.continuous
          (funext fun t ↦ (i.property t).trans (j.property t).symm) v hw) t))
    have ex : p ⁻¹' V ⊆ ⋃ i, U i := by
      intro l hl
      obtain ⟨z,rfl⟩ := push_surjective f q l
      let u : T := ⟨q z,sub hl⟩
      obtain ⟨B,hB,he⟩ := prescribe h A ha u ⟨z,rfl⟩
      exact mem_iUnion.mpr ⟨⟨B,hB⟩,u,hl,congrArg (push f q) he⟩
    have : Nonempty (X → Leaf f q) := ⟨fun _ ↦ push f q (A (Classical.arbitrary T))⟩
    exact IsEvenlyCovered.to_isEvenlyCovered_preimage (.of_trivialization
      (t := hv.trivializationDiscrete (f := p) U V op inj sur disj ex) hx)
  intro y z γ hg
  obtain ⟨V,_,hx,T,_,_,sub,A,ha⟩ := hs (f y)
  let u : T := ⟨y,sub hx⟩
  obtain ⟨B,hB,he⟩ := prescribe h A ha u z
  have eq := push_monodromy f h.covering hd z γ hg
  rw [← he] at eq
  obtain ⟨w,hw⟩ := in_sheet h.covering B hB u
    ((preimage_mono (singleton_subset_iff.mpr hx)).trans sub) eq
  have ew : w = u := Subtype.ext (((hB w).symm.trans (congrArg q hw)).trans
    (h.covering.monodromy γ.toPath z).property)
  subst w
  exact Subtype.ext (hw.symm.trans he)

/-- Proper descent of this covering from the order-one condition on the
actual finite obstruction. Every germ is fixed by the kernel, not merely one
per component. No `π₁` injection or condition on unrelated covers is used. -/
theorem kernelFixes_of_order_one [T2Space (ρ.An s)] [LocallyConnectedSpace (ρ.An s)]
    (f : C(ρ.An s,X)) (h : LocalLifts M obs) (hp : IsProperMap f)
    (hc : ∀ x, IsConnected (f ⁻¹' {x})) (hl : ∀ x, LocallyPathConnectedSpace ↥(f ⁻¹' {x}))
    (ho : ∀ x, ∃ a : ↥(f ⁻¹' {x}), Nat.card (mon h
      (⟨Subtype.val,continuous_subtype_val⟩ : C(↥(f ⁻¹' {x}),ρ.An s)) a).range = 1) :
    ∀ y (z : Sheets M obs y), KernelFixes f h.covering z := by
  apply descend_germs f h (hp.isClosedMap.isQuotientMap f.continuous (fun x ↦ (hc x).nonempty)) hc
  intro x
  obtain ⟨a,ha⟩ := ho x
  let S := f ⁻¹' {x}
  let i : C(S,ρ.An s) := ⟨Subtype.val,continuous_subtype_val⟩
  have := hl x
  let := isConnected_iff_connectedSpace.mp (hc x)
  let : PathConnectedSpace S := .of_locallyPathConnectedSpace
  obtain ⟨j,hj,_⟩ := h.patch a.val univ_mem
  let d : Sheets M obs a.val := ⟨sectionAt _ _ j 1 ⟨a.val,hj⟩,rfl⟩
  have triv : mon h i a = 1 := by
    apply MonoidHom.ker_eq_top_iff.mp
    rw [← Subgroup.index_eq_one, Subgroup.index_ker]
    exact ha
  obtain ⟨A,⟨_,eA⟩,_⟩ := h.covering.existsUnique_continuousMap_lifts_of_range_le
    (f := i) (a₀ := a) (e₀ := d.val) (show d.val.base = i a from rfl) (by
      rintro _ ⟨γ,rfl⟩
      have hm : h.covering.monodromy (γ.toPath.map i) d = d := by
        change (mon h i a γ) d = d
        rw [triv]; rfl
      obtain ⟨δ,hδ⟩ := (Q478.Cover.BoundaryInertia.closedLift_iff h.covering
        (FundamentalGroup.map i a γ) d).mpr hm
      refine ⟨FundamentalGroup.fromPath δ,?_⟩
      rw [FundamentalGroup.mapOfEq_apply]
      change (δ.map ⟨Point.base,h.covering.continuous⟩).cast rfl rfl = (FundamentalGroup.map i a γ).toPath
      rw [hδ,Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_rfl_rfl])
  obtain ⟨W,hw,hsub,t,ct,et,_⟩ := extend_section h.covering.isLocalHomeomorph
    (hp.isCompact_preimage isCompact_singleton) (hc x).nonempty A (fun u ↦ congrFun eA u)
  let T := connectedComponentIn W a.val
  have ht : IsOpen T := hw.connectedComponentIn
  have st : S ⊆ T := (hc x).isPreconnected.subset_connectedComponentIn a.property hsub
  have tw : T ⊆ W := connectedComponentIn_subset W a.val
  obtain ⟨U,hu,hx,su⟩ := shrink_under_closed_map hp.isClosedMap ht st
  exact ⟨U,hu,hx,T,ht,⟨⟨a.val,st a.property⟩,isPreconnected_connectedComponentIn⟩,su,
    ⟨_,continuousOn_iff_continuous_domRestrict.mp (ct.mono tw)⟩,fun z ↦ et z.val (tw z.property)⟩

end ProperDescent

section Criteria

variable {T : Type} [TopologicalSpace T]

/-- The other divisibility is independent of any period assumption. Here the
image of the fundamental group is taken **in the ambient space**. -/
theorem order_dvd_image (h : LocalLifts M obs) (f : C(T, ρ.An s)) (a : T) :
    Nat.card (mon h f a).range ∣ Nat.card (FundamentalGroup.map f a).range := by
  rw [mon, MonoidHom.range_comp]
  exact Subgroup.card_map_dvd _ _

/-- No injectivity on fundamental groups is needed. In particular a finite
nontrivial image of fibre loops of order prime to the effective index is allowed. -/
theorem order_one_of_coprime (h : LocalLifts M obs) (f : C(T, ρ.An s))
    (hc : ∀ u v, obs (f u) = obs (f v)) (a : T) (d : Sheets M obs (f a))
    (hg : Nat.Coprime (Nat.card (FundamentalGroup.map f a).range) (inertia d).index) :
    Nat.card (mon h f a).range = 1 :=
  Nat.eq_one_of_dvd_coprimes hg (order_dvd_image h f a) (order_dvd h f hc a d)

/-- The global monodromy may have infinite order. Only torsion in its image
can be detected on a locus of constant period. -/
theorem order_one_of_no_torsion (h : LocalLifts M obs) (f : C(T, ρ.An s))
    (hc : ∀ u v, obs (f u) = obs (f v)) (a : T)
    (ht : ∀ g ∈ (h.covering.monodromyPerm (f a)).range, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) :
    Nat.card (mon h f a).range = 1 := by
  have := finite_mon h f hc a
  refine Nat.card_eq_one_iff_exists.mpr ⟨1,fun g ↦ Subtype.ext ?_⟩
  apply ht g.val _ (Nat.card (mon h f a).range) Nat.card_pos
  · exact congrArg Subtype.val (pow_card_eq_one' (x := g))
  · obtain ⟨γ,e⟩ := g.property
    exact ⟨FundamentalGroup.map f a γ,e⟩

end Criteria

section Resolution

open KltTopology

variable {X I : Scheme.{0}} {π : X ⟶ Sp K} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    {period : π.An s → Set (Fil V)}

/-- The actual resolution comparison for the horizontal covering: only the
finite obstruction on exceptional fibres remains. In particular no ordinary
point, and only one basepoint on each exceptional fibre, has to be tested. -/
theorem componentFixed_iff (hp : P.Resolves i π p) (hd : DenseRange i)
    (hc : ∀ x : π.An s, _root_.IsConnected (p.an hp.over ⁻¹' {x}))
    (h : LocalLifts M (period ∘ p.an hp.over)) :
    ComponentFixed (⟨p.an hp.over,p.continuous_an hp.over⟩ : C(P.π.An s,π.An s)) h.covering ↔
      ∀ x ∉ locus i π s, ∃ a : ↥(p.an hp.over ⁻¹' {x}), Nat.card (mon h
        (⟨Subtype.val,continuous_subtype_val⟩ : C(↥(p.an hp.over ⁻¹' {x}),P.π.An s)) a).range = 1 := by
  have := hp.projective
  have := IsQuasiProjective.isSeparated P.π
  let := smooth_lpc P.π s
  obtain ⟨_,_,proper,sur,_,_⟩ := analytic_resolution hp s hd
  let f : C(P.π.An s,π.An s) := ⟨p.an hp.over,p.continuous_an hp.over⟩
  constructor
  · intro H x _
    obtain ⟨y,hy⟩ := sur x
    let a : ↥(f ⁻¹' {x}) := ⟨y,hy⟩
    let j : C(↥(f ⁻¹' {x}),P.π.An s) := ⟨Subtype.val,continuous_subtype_val⟩
    obtain ⟨d,hfix⟩ := H.exists_fixed_at proper.isClosedMap hc a.val
    refine ⟨a,Nat.card_eq_one_iff_exists.mpr ⟨1,fun g ↦ image_ext d ?_⟩⟩
    obtain ⟨_,γ,rfl⟩ := g
    exact hfix (FundamentalGroup.map j a γ) (fibre_map_eq_one f a γ)
  · intro H c
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y,rfl⟩ := sur x
    obtain ⟨j,hj,_⟩ := h.patch y univ_mem
    let d : Sheets M (period ∘ p.an hp.over) y := ⟨sectionAt _ _ j 1 ⟨y,hj⟩,rfl⟩
    refine ⟨y,rfl,d,kernelFixes_of_order_one f h proper hc (resolution_fibre_lpc p hp.over) ?_ y d⟩
    intro x
    by_cases hx : x ∈ locus i π s
    · obtain ⟨a,ha⟩ := loops_on_open hp hd hx
      refine ⟨a,?_⟩
      rw [← Subgroup.index_ker, Subgroup.index_eq_one, MonoidHom.ker_eq_top_iff]
      apply MonoidHom.ext
      intro γ
      exact (congrArg (h.covering.monodromyPerm a.val) (ha γ)).trans (map_one _)
    exact H x hx

/-- A numerical sufficient condition at exceptional points, involving the
ambient loop image and the two marking stabilizers, not the germ monodromy. -/
theorem componentFixed_of_coprime (hp : P.Resolves i π p) (hd : DenseRange i)
    (hc : ∀ x : π.An s, _root_.IsConnected (p.an hp.over ⁻¹' {x}))
    (h : LocalLifts M (period ∘ p.an hp.over))
    (hg : ∀ x ∉ locus i π s, ∃ (a : ↥(p.an hp.over ⁻¹' {x}))
      (d : Sheets M (period ∘ p.an hp.over) a.val), Nat.Coprime (Nat.card
        (FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ :
          C(↥(p.an hp.over ⁻¹' {x}),P.π.An s)) a).range) (inertia d).index) :
    ComponentFixed (⟨p.an hp.over,p.continuous_an hp.over⟩ : C(P.π.An s,π.An s)) h.covering := by
  apply (componentFixed_iff hp hd hc h).mpr
  intro x hx
  obtain ⟨a,d,ha⟩ := hg x hx
  refine ⟨a,order_one_of_coprime h _ ?_ a d ha⟩
  exact fun u v ↦ congrArg period ((show p.an hp.over u.val = x from u.property).trans
    (show p.an hp.over v.val = x from v.property).symm)

end Resolution

section Detection

open Positive.PathGeneration Positive.PathGeneration.LocalSystem Q478.Cover
open OAI.NumberTheory.Transcendence.Geo

variable {Y : SchFT ℂ} {F : Y.ratPt → Set (Fil V)} {y : Y.ratPt}

omit [FiniteDimensional ℂ V] in
private theorem relabel_mul (g k : Marking M) (b : FlagGerm M F) :
    relabel (g*k) b = relabel g (relabel k b) :=
  congrArg Subtype.val (act_mul g k (⟨b,rfl⟩ : Sheets M F b.base))

/-- A finite set of transition markings suffices for *representatives* of all
based transports. We do not require unique labels or a free action, and do
not assert that the full marking group is finitely generated. -/
private theorem finite_labels (h : LocalLifts M F) (d : Sheets M F y) :
    ∃ Γ : Subgroup (Marking M), Γ.FG ∧ ∀ γ : FundamentalGroup Y.ratPt y,
      ∃ g : Γ, act g.val d = h.covering.monodromyPerm y γ d := by
  classical
  have := ret_ratPt_locallyPathConnected Y
  let p : FlagGerm M F → Y.ratPt := Point.base
  have sur : Function.Surjective p := by
    intro x
    obtain ⟨j,hj,_⟩ := h.patch x univ_mem
    exact ⟨sectionAt _ _ j 1 ⟨x,hj⟩,rfl⟩
  have tr (x z : FlagGerm M F) (e : p x = p z) : ∃ g : Marking M, relabel g x = z := by
    obtain ⟨g,hg⟩ := transitive h (⟨x,rfl⟩ : Sheets M F (p x)) ⟨z,e.symm⟩
    exact ⟨g,congrArg Subtype.val hg⟩
  obtain ⟨n,U,hU,hc,hpre⟩ := ret_good_cover Y
  obtain ⟨u,cu,pu⟩ := ret_local_sections p h.covering sur U hU.isOpen
    (fun i hi ↦ by have := hc i hi; infer_instance)
  have pre (i j) : IsPreconnected (U i ∩ U j) := by
    by_cases hi : (U i ∩ U j).Nonempty
    · have := hpre i j hi
      exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
    rw [Set.not_nonempty_iff_eq_empty.mp hi]
    exact isPreconnected_empty
  obtain ⟨t,ht⟩ := ret_local_transitions p h.covering U pre u cu pu relabel continuous_relabel
    (fun _ _ ↦ rfl) tr
  obtain ⟨i₀,hi⟩ := hU.cover y
  obtain ⟨c,ec⟩ := tr (u i₀ ⟨y,hi⟩) d.val ((pu ..).trans d.property.symm)
  let S := insert c (range fun q : Fin n × Fin n ↦ t q.1 q.2)
  let Γ := Subgroup.closure S
  have hcΓ : c ∈ Γ := Subgroup.subset_closure (mem_insert _ _)
  have htΓ (i j) : t i j ∈ Γ := Subgroup.subset_closure (Or.inr ⟨(i,j),rfl⟩)
  let A := {b : FlagGerm M F | ∃ i z, ∃ g : Marking M, g ∈ Γ ∧ relabel g (u i z) = b}
  have localize (b : FlagGerm M F) (hb : b ∈ A) (i) (z : U i) (hz : p b = z.val) :
      ∃ g : Marking M, g ∈ Γ ∧ relabel g (u i z) = b := by
    obtain ⟨j,w,k,hk,rfl⟩ := hb
    have ew : w.val = z.val := (pu j w).symm.trans hz
    have hj : z.val ∈ U j := ew ▸ w.property
    refine ⟨k * t i j, Γ.mul_mem hk (htΓ i j),?_⟩
    rw [relabel_mul,ht i j z.val z.property hj,show (⟨z.val,hj⟩ : U j) = w from Subtype.ext ew.symm]
  have op (i) (g : Marking M) : IsOpen (range (relabel g ∘ u i)) := by
    have he : p ∘ (relabel g ∘ u i) = Subtype.val := funext (pu i)
    have hem : IsOpenEmbedding (p ∘ (relabel g ∘ u i)) := by
      rw [he]; exact (hU.isOpen i).isOpenEmbedding_subtypeVal
    exact (h.covering.isLocalHomeomorph.isOpenEmbedding_of_comp hem
      ((continuous_relabel g).comp (cu i))).isOpen_range
  have cl : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro b hb
      obtain ⟨i,hi⟩ := hU.cover (p b)
      let z : U i := ⟨p b,hi⟩
      obtain ⟨g,hg⟩ := tr (u i z) b (pu i z)
      refine Filter.mem_of_superset ((op i g).mem_nhds (show b ∈ range (relabel g ∘ u i) from
        ⟨z,hg⟩)) ?_
      rintro _ ⟨w,rfl⟩ hw
      obtain ⟨k,hk,ek⟩ := localize _ hw i w (pu i w)
      have := hc i ⟨_,hi⟩
      have eq : relabel k ∘ u i = relabel g ∘ u i := h.covering.eq_of_comp_eq
        ((continuous_relabel k).comp (cu i)) ((continuous_relabel g).comp (cu i)) rfl w ek
      exact hb ⟨i,z,k,hk,(congrFun eq z).trans hg⟩
    · apply isOpen_iff_mem_nhds.mpr
      rintro _ ⟨i,z,g,hg,rfl⟩
      refine Filter.mem_of_superset ((op i g).mem_nhds (mem_range_self z)) ?_
      rintro _ ⟨w,rfl⟩
      exact ⟨i,w,g,hg,rfl⟩
  refine ⟨Γ,(Subgroup.fg_iff _).mpr ⟨S,rfl,(finite_range _).insert c⟩,?_⟩
  intro γ
  let b := h.covering.monodromyPerm y γ d
  have hd : d.val ∈ A := ⟨i₀,⟨y,hi⟩,c,hcΓ,ec⟩
  have hj : Joined d.val b.val := by
    obtain ⟨β⟩ := h.covering.liftPathQuotient γ.toPath d
    exact ⟨β⟩
  obtain ⟨g,hg,eg⟩ := localize b.val (cl.connectedComponent_subset hd (pathComponent_subset_component _ hj))
    i₀ ⟨y,hi⟩ b.property
  refine ⟨⟨g*c⁻¹,Γ.mul_mem hg (Γ.inv_mem hcΓ)⟩,Subtype.ext ?_⟩
  change relabel (g*c⁻¹) d.val = b.val
  rw [← ec,← relabel_mul,inv_mul_cancel_right,eg]

/-- Selberg reduction for the *permutation image*, which is not assumed to
be linear. Use the group of pairs of a marking label and its continuation.
Projection has finite kernel by positivity, so the image of the congruence
kernel is again torsion-free. -/
theorem finite_detector (h : LocalLifts M F) (y : Y.ratPt) :
    ∃ q : FiniteImage (h.covering.monodromyPerm y).range, TorsionFreeKernel q := by
  classical
  obtain ⟨i,hi,_⟩ := h.patch y univ_mem
  let d : Sheets M F y := ⟨sectionAt _ _ i 1 ⟨y,hi⟩,rfl⟩
  obtain ⟨Γ,fg,gen⟩ := finite_labels h d
  have : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr fg
  let A : Γ →* (V ≃ₗ[ℝ] V) := {
    toFun := fun g ↦ g.val.val.restrictScalars ℝ
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }
  have ia : Function.Injective A := fun _ _ e ↦
    Subtype.ext (Subtype.ext (LinearEquiv.restrictScalars_injective ℝ e))
  obtain ⟨q,_,free⟩ := torsionFree_refinement ((complexMatrix V).comp A)
    ((complexMatrix_injective V).comp ia) (ofHom (1 : Γ →* Unit))
  let μ := h.covering.monodromyPerm y
  have comm (r : μ.range) (g : Marking M) : r.val (act g d) = act g (r.val d) := by
    obtain ⟨_,γ,rfl⟩ := r
    exact commute h g γ.toPath d
  let R : Subgroup (Γ × μ.range) := {
    carrier := {w | w.2.val d = act w.1.val⁻¹ d}
    one_mem' := by change d = act (1 : Marking M)⁻¹ d; rw [inv_one,act_one]
    mul_mem' := by
      intro v w hv hw
      change v.2.val (w.2.val d) = act (v.1.val * w.1.val)⁻¹ d
      change v.2.val d = act v.1.val⁻¹ d at hv
      change w.2.val d = act w.1.val⁻¹ d at hw
      rw [hw,comm,hv,mul_inv_rev,act_mul]
    inv_mem' := by
      intro w hw
      change w.2.val d = act w.1.val⁻¹ d at hw
      change w.2.val.symm d = act w.1.val⁻¹⁻¹ d
      apply w.2.val.injective
      rw [Equiv.apply_symm_apply,inv_inv,comm,hw,← act_mul,mul_inv_cancel,act_one] }
  let ψ : R →* Γ := (MonoidHom.fst _ _).comp R.subtype
  let φ : R →* μ.range := (MonoidHom.snd _ _).comp R.subtype
  have sur : Function.Surjective φ := by
    rintro ⟨_,γ,rfl⟩
    obtain ⟨g,hg⟩ := gen γ
    refine ⟨⟨(g⁻¹,μ.rangeRestrict γ),?_⟩,rfl⟩
    change μ γ d = act g.val⁻¹⁻¹ d
    rw [inv_inv]; exact hg.symm
  let L := (q.map.comp ψ).ker
  let N := L.map φ
  have : N.Normal := (show L.Normal from inferInstance).map φ sur
  have : N.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective L sur
  refine ⟨ofHom (QuotientGroup.mk' N),?_⟩
  intro r hr hfin
  have mem : r ∈ N := (QuotientGroup.eq_one_iff r).mp (congrArg Subtype.val hr)
  obtain ⟨w,hw,rfl⟩ := mem
  obtain ⟨n,hn,en⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have fact (z : R) : (φ z).val d = act (ψ z).val⁻¹ d := z.property
  have ef := fact (w ^ n)
  rw [map_pow,en] at ef
  have fix : (ψ (w ^ n)).val⁻¹ ∈ isotropy d.val.germ.value :=
    (act_value _ d).symm.trans (congrArg (fun b : Sheets M F y ↦ b.val.germ.value) ef.symm)
  have := finite_isotropy d.val.germ.value
  let k : isotropy d.val.germ.value := ⟨_,(isotropy _).inv_mem_iff.mp fix⟩
  have ek : IsOfFinOrder (ψ w ^ n) := by
    rw [← map_pow]
    obtain ⟨m,hm,em⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite k)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,Subtype.ext ?_⟩
    exact congrArg (fun z : isotropy d.val.germ.value ↦ z.val) em
  have eo := free (ψ w) hw (ek.of_pow hn.ne')
  have ed := fact w
  rw [eo, Subgroup.coe_one, inv_one, act_one] at ed
  apply Subtype.ext
  apply Equiv.ext
  intro e
  obtain ⟨g,rfl⟩ := transitive h d e
  exact (comm (φ w) g).trans (congrArg (act g) ed)

open OAI.NumberTheory.Transcendence.Curves

/-- A based regular frame restricts to a based frame on any subspace. -/
private def restrictFrame {X E G : Type} [TopologicalSpace X] [TopologicalSpace E] [Group G]
    {p : E → X} {hp : IsCoveringMap p} {S : Set X} (a : S)
    {σ : FundamentalGroup X a.val →* G} {Q : FiniteImage G} (B : BasedFrame hp σ Q) :
    BasedFrame (hp.restrictPreimage S)
      (σ.comp (FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ : C(S,X)) a)) Q := by
  let j : C(S,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let r := S.restrictPreimage p
  have hr : ∀ z : ↥(p ⁻¹' S), p z.val = j (r z) := fun _ ↦ rfl
  let e : Pfiber r a ≃ Pfiber p a.val := {
    toFun := Covering.fiberMap hr a
    invFun := fun z ↦ ⟨⟨z.val,show p z.val ∈ S from
      (show p z.val = a.val from z.property).symm ▸ a.property⟩, Subtype.ext z.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  refine ⟨B.coord.trans e.symm,?_⟩
  intro γ z
  apply e.injective
  change e ((hp.restrictPreimage S).monodromy γ.toPath (e.symm (B.coord z))) =
    e (e.symm (B.coord (Q.map (σ (FundamentalGroup.map j a γ)) * z)))
  have eq := Covering.monodromy_natural (hp.restrictPreimage S) hp j continuous_subtype_val hr
    γ.toPath (e.symm (B.coord z))
  change hp.monodromy (γ.toPath.map j) (e (e.symm (B.coord z))) = _ at eq
  rw [e.apply_symm_apply] at eq ⊢
  exact eq.symm.trans (B.follow _ _)

/-- A quotient with torsion-free kernel preserves the order of every finite
restricted image, even when the original group of permutations is infinite. -/
private theorem order_reduction {P G L : Type} [Group P] [Group G] [Group L]
    (μ : P →* G) (u : L →* P) (q : FiniteImage μ.range) (hq : TorsionFreeKernel q)
    [Finite (μ.comp u).range] :
    Nat.card (q.map.comp (μ.rangeRestrict.comp u)).range = Nat.card (μ.comp u).range := by
  rw [← Subgroup.index_ker,← Subgroup.index_ker]
  congr 1
  ext γ
  change q.map (μ.rangeRestrict (u γ)) = 1 ↔ μ (u γ) = 1
  constructor
  · intro e
    have fin : IsOfFinOrder (μ.rangeRestrict (u γ)) := by
      obtain ⟨n,hn,en⟩ := isOfFinOrder_iff_pow_eq_one.mp
        (isOfFinOrder_of_finite ((μ.comp u).rangeRestrict γ))
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext ?_⟩
      exact congrArg (fun z : (μ.comp u).range ↦ z.val) en
    exact congrArg (fun z : μ.range ↦ z.val) (hq _ e fin)
  · intro e
    rw [show μ.rangeRestrict (u γ) = 1 from Subtype.ext e, map_one]

/-- The obstruction is measured by an actual finite étale surjection on the
whole smooth complex scheme. Its degree equals the number of components over
`S` times the order of the full germ action there. The subspace itself need
not be smooth, normal or even algebraic. -/
theorem etale_detector [Smooth Y.π] (h : LocalLifts M F) (S : Set Y.ratPt)
    [ConnectedSpace S] [LocallyPathConnectedSpace S] (a : S)
    (hc : ∀ u v : S, F u.val = F v.val) :
    ∃ (A : SchFT ℂ) (e : A ⟶ Y), IsFinite e.hom ∧ Etale e.hom ∧ Surjective e.hom ∧
      0 < Nat.card ↥(e.pt ⁻¹' {a.val}) ∧
      Nat.card (ConnectedComponents ↥(e.pt ⁻¹' S)) * Nat.card (mon h
        (⟨Subtype.val,continuous_subtype_val⟩ : C(S,Y.ratPt)) a).range =
          Nat.card ↥(e.pt ⁻¹' {a.val}) ∧
      ∀ (y : S) (c : ConnectedComponents ↥(e.pt ⁻¹' S)),
        {w : (S.restrictPreimage e.pt) ⁻¹' {y} | ConnectedComponents.mk w.val = c}.ncard =
          Nat.card (mon h (⟨Subtype.val,continuous_subtype_val⟩ : C(S,Y.ratPt)) a).range := by
  let j : C(S,Y.ratPt) := ⟨Subtype.val,continuous_subtype_val⟩
  let μ := h.covering.monodromyPerm a.val
  obtain ⟨q,hq⟩ := finite_detector h a.val
  obtain ⟨A,e,hf,he,hs,⟨B⟩,deg⟩ := smooth_regular_cover (O := Y) μ.rangeRestrict q
  let b := restrictFrame a B
  have count := (b.branchProfile.component_count b.coord).2
  have fin : Finite (μ.comp (FundamentalGroup.map j a)).range := finite_mon h j hc a
  have ord := order_reduction μ (FundamentalGroup.map j a) q hq
  refine ⟨A,e,hf,he,hs,by rw [deg]; exact Nat.card_pos,?_,?_⟩
  swap
  · intro y c
    exact (b.component_degree y c).trans ord
  change Nat.card (ConnectedComponents ↥(e.pt ⁻¹' S)) *
    Nat.card (μ.comp (FundamentalGroup.map j a)).range = _
  rw [count,← ord,Subgroup.index_mul_card,deg]

end Detection

section Algebraic

open CategoryTheory.Limits Positive.PathGeneration.LocalSystem KltTopology
open OAI.NumberTheory.Transcendence.Geo
local notation "s₀" => Sp.pt (RingHom.id ℂ)

private def componentsEquiv {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) : ConnectedComponents A ≃ ConnectedComponents B where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv := by
    intro c
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk,e.symm_apply_apply]
  right_inv := by
    intro c
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk,e.apply_symm_apply]

private def fibreEquiv {X A : Scheme.{0}} {π : X ⟶ Sp ℂ} {ρ : A ⟶ Sp ℂ}
    (g : A ⟶ X) (w : g ≫ π = ρ) (x : π.An s₀) : ↥(g.an w ⁻¹' {x}) ≃ₜ g.An x.val where
  toFun := fun z ↦ ⟨z.val.val, congrArg Subtype.val (show g.an w z.val = x from z.property)⟩
  invFun := fun z ↦ ⟨⟨z.val, by rw [← w, Scheme.pt.pt_comp, z.property, x.property]⟩,
    Subtype.ext z.property⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Compare components with those of the actual scheme fibre. In particular
no assertion that this fibre is reduced or smooth is needed. -/
private def fibreComponents {X A : Scheme.{0}} {π : X ⟶ Sp ℂ} {ρ : A ⟶ Sp ℂ}
    (g : A ⟶ X) [IsProper g] (w : g ≫ π = ρ) (x : π.An s₀) :
    ConnectedComponents ↥(g.an w ⁻¹' {x}) ≃ _root_.ConnectedComponents ↥(pullback g x.val.hom) := by
  have : IsSFT (pullback.snd g x.val.hom) := ⟨⟩
  let Z : SchFT ℂ := ⟨pullback g x.val.hom,pullback.snd g x.val.hom⟩
  have hx : x.val.hom.pt s₀ = x.val := by
    apply Scheme.pt.ext
    change (Sp.map (RingHom.id ℂ) ≫ x.val.hom : Sp ℂ ⟶ X) = x.val.hom
    rw [Sp.map_id, Category.id_comp]
  let E : Z.ratPt ≃ₜ g.An x.val := (IsPullback.of_hasPullback g x.val.hom).anHomeomorph hx
  exact (componentsEquiv ((fibreEquiv g w x).trans E.symm)).trans (algebraicComponents Z)

variable {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} {i : I ⟶ X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X} {period : π.An s₀ → Set (Fil V)}

omit [IsOpenImmersion i] in
/-- A detector on the resolution itself. Its degree at `a` equals the number
of connected components of the scheme fibre of the composite at `x` times
the order of the germ permutation image. Only this one fibre must be connected. -/
theorem resolution_etale_detector (hp : P.Resolves i π p)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀)
    (hc : _root_.IsConnected (p.an hp.over ⁻¹' {x})) (a : ↥(p.an hp.over ⁻¹' {x})) :
    ∃ (A : Scheme.{0}) (e : A ⟶ P.Y), IsFinite e ∧ Etale e ∧ Surjective e ∧
      0 < Nat.card (e.An a.val.val) ∧
      Nat.card (_root_.ConnectedComponents ↥(pullback (e ≫ p) x.val.hom)) * Nat.card (mon h
        (⟨Subtype.val,continuous_subtype_val⟩ : C(↥(p.an hp.over ⁻¹' {x}),P.π.An s₀)) a).range =
        Nat.card (e.An a.val.val) := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  let Y : SchFT ℂ := ⟨P.Y,P.π⟩
  let S := p.an hp.over ⁻¹' {x}
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hc
  let : LocallyPathConnectedSpace S := resolution_fibre_lpc p hp.over x
  have constF (u v : S) : period (p.an hp.over u.val) = period (p.an hp.over v.val) :=
    congrArg period ((show p.an hp.over u.val = x from u.property).trans
      (show p.an hp.over v.val = x from v.property).symm)
  obtain ⟨A,e,hf,he,hs,pos,count,_⟩ := etale_detector (Y := Y) (F := period ∘ p.an hp.over)
    h S a constF
  have w : (e.hom ≫ p) ≫ π = A.π := by rw [Category.assoc,hp.over]; exact e.over
  have deg := Nat.card_congr (fibreEquiv e.hom e.over a.val).toEquiv
  have cmp := Nat.card_congr (fibreComponents (e.hom ≫ p) w x)
  refine ⟨A.X,e.hom,hf,he,hs,?_,?_⟩
  · rw [← deg]; exact pos
  · rw [← deg,← cmp]; exact count

/-- Strictly more than half the degree in scheme components suffices. The
numerical hypothesis is independent of periods, markings and germ covers. -/
theorem componentFixed_of_etale_components [LocallyOfFiniteType π]
    (hp : P.Resolves i π p) (hd : DenseRange i)
    (hc : ∀ x : π.An s₀, _root_.IsConnected (p.an hp.over ⁻¹' {x}))
    (h : LocalLifts M (period ∘ p.an hp.over))
    (hnum : ∀ x ∉ locus i π s₀, ∃ a : ↥(p.an hp.over ⁻¹' {x}),
      ∀ (A : Scheme.{0}) (e : A ⟶ P.Y), IsFinite e → Etale e → Surjective e →
        Nat.card (e.An a.val.val) <
          2 * Nat.card (_root_.ConnectedComponents ↥(pullback (e ≫ p) x.val.hom))) :
    ComponentFixed (⟨p.an hp.over,p.continuous_an hp.over⟩ : C(P.π.An s₀,π.An s₀)) h.covering := by
  apply (componentFixed_iff hp hd hc h).mpr
  intro x hx
  obtain ⟨a,ha⟩ := hnum x hx
  obtain ⟨A,e,hf,he,hs,hpos,hcount⟩ := resolution_etale_detector hp h x (hc x) a
  have bound := ha A e hf he hs
  refine ⟨a,?_⟩
  rw [← hcount] at hpos bound
  rw [mul_comm] at bound
  have := Nat.lt_of_mul_lt_mul_right bound
  have := Nat.pos_of_mul_pos_left hpos
  omega

open Positive.PathGeneration in
/-- For a proper morphism with smooth source, a point of the relative
normalization is reached from one clopen integral component. Only this
summand is needed to check normality at that point. -/
private theorem normal_affine [IsAffine X] (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π]
    {U : Scheme.{0}} (g : U ⟶ X) [IsProper g] [Smooth (g ≫ π)] :
    nnNormal g.normalization := by
  have : IsSeparated π := by infer_instance
  have : QuasiCompact π := by infer_instance
  have : IsSFT (g ≫ π) := ⟨⟩
  let A : SchFT ℂ := ⟨U,g ≫ π⟩
  have := ret_ratPt_locallyPathConnected A
  have := ret_finite_components A
  have : Finite (_root_.ConnectedComponents U) := Finite.of_equiv (ZerothHomotopy A.ratPt)
    (connectedComponentsEquivZerothHomotopy.symm.trans (algebraicComponents A))
  intro x
  obtain ⟨y,rfl⟩ := g.toNormalization.surjective x
  have ho : IsOpen (connectedComponent y) := by
    have hc := (Set.toFinite ({ConnectedComponents.mk y}ᶜ : Set (_root_.ConnectedComponents U))).isClosed
    have aux := hc.isOpen_compl.preimage ConnectedComponents.continuous_coe
    rw [compl_compl] at aux
    convert aux using 1
    ext z
    exact ConnectedComponents.coe_eq_coe'.symm
  let C : U.Opens := ⟨connectedComponent y,ho⟩
  let D : U.Opens := ⟨(connectedComponent y)ᶜ,isClosed_connectedComponent.isOpen_compl⟩
  have hcd : IsCompl C D := by
    constructor
    · apply disjoint_iff.mpr; ext z; exact and_not_self_iff _
    · apply codisjoint_iff.mpr; ext z; exact iff_true_intro (Classical.em _)
  obtain ⟨d⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl C.ι D.ι (by simpa using hcd)
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (g ≫ π)
  have : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have : Smooth ((C.ι ≫ g) ≫ π) := by rw [Category.assoc]; infer_instance
  have : IsIntegral C := ((C.ι ≫ g) ≫ π).isIntegral_of_smooth
  have hn : nnNormal (C.ι ≫ g).normalization := nn_affine _ (nn_smooth_sections ((C.ι ≫ g) ≫ π))
  let k : (C.ι ≫ g).normalization ⟶ g.normalization := coprod.inl ≫ (g.normalizationCoprodIso d).hom
  let a : C := ⟨y,mem_connectedComponent⟩
  have eq : k ((C.ι ≫ g).toNormalization a) = g.toNormalization y :=
    congrArg (fun l : C.toScheme ⟶ g.normalization ↦ l a)
      (g.toNormalization_inl_normalizationCoprodIso_hom d)
  rw [← eq]
  exact nn_open k hn _

/-- Normality for the relative normalization of a proper map with smooth
complex source. The map need not be a monomorphism, or even generically so. -/
theorem normal_of_proper_smooth (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π]
    {U : Scheme.{0}} (g : U ⟶ X) [IsProper g] [Smooth (g ≫ π)] :
    nnNormal g.normalization := by
  apply nn_local g
  intro O hO
  have : IsAffine O := hO
  have : Smooth (pullback.snd g O.ι ≫ O.ι ≫ π) := by
    rw [← pullback.condition_assoc]; infer_instance
  exact normal_affine (O.ι ≫ π) (pullback.snd g O.ι)

/-- Before imposing any local hypothesis at a singular point, the relative
normalization is finite, surjective, normal, and étale over the given open. -/
theorem normalization_properties [LocallyOfFiniteType π] (hp : P.Resolves i π p)
    (hd : DenseRange i) [IsProper p] {A : Scheme.{0}} (e : A ⟶ P.Y)
    [IsFinite e] [Etale e] [Surjective e] :
    IsFinite (e ≫ p).fromNormalization ∧ Surjective (e ≫ p).fromNormalization ∧
    nnNormal (e ≫ p).normalization ∧ Etale (pullback.snd (e ≫ p).fromNormalization i) := by
  let g := e ≫ p
  have : Smooth (g ≫ π) := by change Smooth ((e ≫ p) ≫ π); rw [Category.assoc,hp.over]; infer_instance
  have ran : Set.range i ⊆ Set.range p := by
    rintro _ ⟨z,rfl⟩
    exact ⟨P.j z,congrArg (fun l : I ⟶ X ↦ l z) hp.comm⟩
  have : Surjective p := ⟨fun x ↦ closure_minimal ran p.isClosedMap.isClosed_range (hd x)⟩
  have : Surjective (g.toNormalization ≫ g.fromNormalization) := by
    rw [g.toNormalization_fromNormalization]; infer_instance
  refine ⟨Positive.Whole.nf_fromNormalization g π,Surjective.of_comp g.toNormalization _,
    normal_of_proper_smooth π g,?_⟩
  have sq := (IsPullback.of_hasPullback e P.j).paste_vert hp.isPullback
  have : IsFinite (pullback.snd g i) := by
    change IsFinite (pullback.snd (e ≫ p) i)
    rw [← sq.isoPullback_inv_snd]; infer_instance
  have : Etale (pullback.snd g i) := by
    change Etale (pullback.snd (e ≫ p) i)
    rw [← sq.isoPullback_inv_snd]; infer_instance
  rwa [← MorphismProperty.cancel_left_of_respectsIso (P := @Etale) (g.normalizationPullback i),
    g.normalizationPullback_snd, ← MorphismProperty.cancel_left_of_respectsIso (P := @Etale)
      (pullback.snd g i).toNormalization, Scheme.Hom.toNormalization_fromNormalization]

/-- Over the true isomorphism locus of the modification the relative
normalization of the composite separates points of the finite cover. -/
private theorem normalization_generic {A : Scheme.{0}} (hp : P.Resolves i π p)
    (e : A ⟶ P.Y) [IsFinite e] [IsProper p] {z z' : A.pt ℂ}
    (hz : ((e ≫ p).pt z).support ∈ Set.range i)
    (heq : (e ≫ p).toNormalization.pt z = (e ≫ p).toNormalization.pt z') : z = z' := by
  let g := e ≫ p
  have sq := (IsPullback.of_hasPullback e P.j).paste_vert hp.isPullback
  have : IsFinite (pullback.snd g i) := by
    change IsFinite (pullback.snd (e ≫ p) i)
    rw [← sq.isoPullback_inv_snd]; infer_instance
  obtain ⟨t,ht⟩ : g.pt z ∈ Set.range (i.pt : I.pt ℂ → X.pt ℂ) := by
    rw [i.range_pt_support]; exact hz
  have eq : g.pt z = g.pt z' := by
    simpa only [g,← Scheme.pt.pt_comp,Scheme.Hom.toNormalization_fromNormalization] using
      congrArg g.fromNormalization.pt heq
  let l := pullback.lift z.hom t.hom (congrArg Scheme.pt.hom ht.symm)
  let r := pullback.lift z'.hom t.hom (congrArg Scheme.pt.hom (ht.trans eq).symm)
  have lr : l = r := by
    apply (cancel_mono ((pullback.snd g i).toNormalization ≫ g.normalizationPullback i)).mp
    apply pullback.hom_ext
    · simp only [Category.assoc,Scheme.Hom.toNormalization_normalizationPullback_fst,
        pullback.lift_fst_assoc,l,r]
      exact congrArg Scheme.pt.hom heq
    · simp [l,r]
  apply Scheme.pt.ext
  simpa [l,r] using congrArg (fun q ↦ q ≫ pullback.fst g i) lr

/-- Two disjoint lifted neighbourhoods cannot coincide in a locally injective
branch: their open images would already collide on the dense good locus. -/
private theorem separate_on_branch {E Y B D : Type} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace Y] [TopologicalSpace B] {f : E → Y} {u : E → B} {p : Y → D} {r : B → D}
    {G : Set Y} (hd : Dense G) (hf : IsOpenMap f) (hu : Continuous u)
    (hw : ∀ z, r (u z) = p (f z))
    (hg : ∀ z w, f z ∈ G → u z = u w → z = w)
    {W : Set B} (ho : IsOpen W) (hi : InjOn r W)
    {z w : E} (hz : u z ∈ W) (hw' : u w ∈ W) (he : f z = f w) : z = w := by
  by_contra hne
  obtain ⟨U,V,hU,hV,hzU,hwV,hdis⟩ := t2_separation hne
  have h₁ := hf.image_mem_nhds ((hU.inter (ho.preimage hu)).mem_nhds ⟨hzU,hz⟩)
  have h₂ := hf.image_mem_nhds ((hV.inter (ho.preimage hu)).mem_nhds ⟨hwV,hw'⟩)
  rw [he] at h₁
  obtain ⟨_,hy,⟨a,⟨ha,hua⟩,rfl⟩,⟨b,⟨hb,hub⟩,eb⟩⟩ := hd.inter_nhds_nonempty (inter_mem h₁ h₂)
  have e := hg a b hy (hi hua hub (by rw [hw,hw,eb]))
  exact Set.disjoint_left.mp hdis ha (e.symm ▸ hb)

section LocalFibre

open IsLocalRing

/-- The local ring of the fibre, without reducing it first. -/
abbrev BranchRing {B : Scheme.{0}} (r : B ⟶ X) (z : B) :=
  B.Os z ⧸ (maximalIdeal (X.Os (r z))).map (r.mapOs z)

/-- A reduced local fibre of a quasi-finite local homomorphism in residue
characteristic zero is a field, and the homomorphism is formally unramified. -/
private theorem unramified_of_reduced {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.EssFiniteType R S] [Algebra.QuasiFinite R S] [CharZero (ResidueField R)]
    (h : _root_.IsReduced (S ⧸ (maximalIdeal R).map (algebraMap R S))) :
    Algebra.FormallyUnramified R S := by
  have : Algebra.QuasiFinite R (ResidueField S) :=
    .of_surjective_algHom (Ideal.Quotient.mkₐ R (maximalIdeal S)) (Ideal.Quotient.mkₐ_surjective _ _)
  have : Algebra.QuasiFinite (ResidueField R) (ResidueField S) := .of_restrictScalars R _ _
  have : Module.Finite (ResidueField R) (ResidueField S) := .of_quasiFinite
  apply Algebra.FormallyUnramified.of_map_maximalIdeal
  have hc := maximalIdeal_comap (algebraMap R S)
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr hc.ge)
  rw [← ((Ideal.isRadical_iff_quotient_reduced _).mpr h).radical,Ideal.radical_eq_sInf]
  apply le_sInf
  rintro Q ⟨hle,hQ⟩
  apply ge_of_eq
  apply Algebra.QuasiFiniteAt.eq_of_le_of_under_eq (R := R) (le_maximalIdeal_of_isPrime _)
  exact ((maximalIdeal.isMaximal R).eq_of_le (Ideal.comap_isPrime _ Q).ne_top
    (Ideal.map_le_iff_le_comap.mp hle)).symm.trans hc.symm

/-- A purely local test, needing no flatness or regularity of the base. -/
theorem unramified_stalk (π : X ⟶ Sp ℂ) {B : Scheme.{0}} (r : B ⟶ X)
    [LocallyOfFiniteType r] [LocallyQuasiFinite r] (z : B)
    (h : _root_.IsReduced (BranchRing r z)) : (r.stalkMap z).hom.FormallyUnramified := by
  let R := X.Os (r z)
  let S := B.Os z
  let φ := (residue R).comp (π.pt (X.ptOs (r z))).toRingHom
  have : CharZero (ResidueField R) := ⟨fun a b eq ↦ Nat.cast_injective (R := ℂ)
    (φ.injective (by rw [map_natCast,map_natCast]; exact eq))⟩
  let : Algebra R S := (r.mapOs z).toAlgebra
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (r.stalkMap z).hom)
  have : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap r z
  have : Algebra.QuasiFinite R S := r.quasiFiniteAt z
  exact unramified_of_reduced (R := R) (S := S) h

/-- Spread the vanishing of the relative cotangent at one stalk to a
principal affine neighbourhood. This uses only the finite type hypothesis. -/
private theorem unramified_open {B : Scheme.{0}} (r : B ⟶ X) [LocallyOfFiniteType r]
    (z : B) (hz : (r.stalkMap z).hom.FormallyUnramified) :
    ∃ W : B.Opens, z ∈ W ∧ FormallyUnramified (W.ι ≫ r) := by
  obtain ⟨U,hU,hu,_⟩ := exists_isAffineOpen_mem_and_subset
    (show r z ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V,hV,hv,l⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ r ⁻¹ᵁ U from hu)
  let := (r.appLE U V l).hom.toAlgebra
  have : Algebra.FiniteType Γ(X,U) Γ(B,V) := r.finiteType_appLE hU hV l
  let p := (hU.primeIdealOf ⟨r z,l hv⟩).asIdeal
  let q := (hV.primeIdealOf ⟨z,hv⟩).asIdeal
  have : q.LiesOver p := ⟨congrArg PrimeSpectrum.asIdeal
    (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV l hv).symm⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime q) :=
    RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
      (IsAffineOpen.arrowStalkMapIso r U hU V hV l hv) |>.mp hz
  have : Algebra.IsUnramifiedAt Γ(X,U) q :=
    Algebra.FormallyUnramified.comp Γ(X,U) (Localization.AtPrime p) (Localization.AtPrime q)
  obtain ⟨a,ha,h⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := Γ(X,U)) q
  let W := B.basicOpen a
  have hw : z ∈ W := by
    have h' : hV.primeIdealOf ⟨z,hv⟩ ∈ hV.fromSpec ⁻¹ᵁ W := by
      rw [hV.fromSpec_preimage_basicOpen]; exact ha
    change hV.fromSpec (hV.primeIdealOf ⟨z,hv⟩) ∈ W at h'
    simpa only [hV.fromSpec_primeIdealOf] using h'
  have k : W ≤ r ⁻¹ᵁ U := (B.basicOpen_le a).trans l
  have hk : (r.appLE U W k).hom.FormallyUnramified := by
    let := hV.isLocalization_basicOpen a
    rw [← RingHom.formallyUnramified_algebraMap] at h
    convert! RingHom.FormallyUnramified.propertyIsLocal.respectsIso.1 _
      (IsLocalization.algEquiv (.powers a) _ Γ(B,W)).toRingEquiv h using 1
    ext b
    dsimp
    rw [IsScalarTower.algebraMap_apply Γ(X,U) Γ(B,V) (Localization.Away a),AlgEquiv.commutes]
    exact congrArg (fun f : Γ(X,U) ⟶ Γ(B,W) ↦ f b)
      (r.appLE_map l (homOfLE (B.basicOpen_le a)).op).symm
  have : IsAffine U := hU
  have : IsAffine W := hV.basicOpen a
  have : FormallyUnramified (r.resLE U W k) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @FormallyUnramified)]
    exact (RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
      (arrowResLEAppIso r U W k)).mpr hk
  refine ⟨W,hw,?_⟩
  rw [← r.resLE_comp_ι k]
  exact MorphismProperty.comp_mem (@FormallyUnramified) _ _ inferInstance inferInstance

/-- In the other direction no quasi-finiteness or residue field hypothesis
is needed. The closed fibre quotient here is the residue field. -/
theorem reduced_of_unramified_stalk {B : Scheme.{0}} (r : B ⟶ X) [LocallyOfFiniteType r]
    (z : B) (h : (r.stalkMap z).hom.FormallyUnramified) : _root_.IsReduced (BranchRing r z) := by
  let R := X.Os (r z)
  let S := B.Os z
  let : Algebra R S := (r.mapOs z).toAlgebra
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (r.stalkMap z).hom)
  have : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap r z
  have : Algebra.FormallyUnramified R S := h
  change _root_.IsReduced (S ⧸ (maximalIdeal R).map (algebraMap R S))
  rw [Algebra.FormallyUnramified.map_maximalIdeal]
  infer_instance

end LocalFibre

/-- On the analytic points, an unramified open in the source supplies an
injective neighbourhood; the target can be singular. -/
private theorem injective_near {B : Scheme.{0}} (r : B ⟶ X) (O : B.Opens)
    [LocallyOfFiniteType (O.ι ≫ r)] [FormallyUnramified (O.ι ≫ r)] (a : O.toScheme.pt ℂ) :
    ∃ W, IsOpen W ∧ O.ι.pt a ∈ W ∧ InjOn r.pt W := by
  obtain ⟨U,hU,hu,hin⟩ := (O.ι ≫ r).isLocallyInjective_pt a
  refine ⟨O.ι.pt '' U,O.ι.isOpenEmbedding_pt.isOpenMap U hU,⟨_,hu,rfl⟩,?_⟩
  rintro _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ he
  exact congrArg O.ι.pt (hin hb hc he)

/-- Relative normalization is surjective on each analytic fibre of a proper
morphism, independently of the existence of an étale branch. -/
private theorem lift_normalization {A : Scheme.{0}} (g : A ⟶ X) [IsProper g]
    (x : X.pt ℂ) (t : g.fromNormalization.An x) :
    ∃ z : g.An x, g.toNormalization.pt z.val = t.val := by
  have : LocallyOfFiniteType (g.toNormalization ≫ g.fromNormalization) := by
    rw [g.toNormalization_fromNormalization]; infer_instance
  have := locallyOfFiniteType_of_comp g.toNormalization g.fromNormalization
  obtain ⟨z,hz⟩ := (g.toNormalization.mem_range_an g.toNormalization_fromNormalization t).mpr
    (g.toNormalization.surjective _)
  exact ⟨z,congrArg Subtype.val hz⟩

variable [LocallyOfFiniteType π]

/-- A single locally injective branch of the normalization gives a component of
sheet degree one over the exceptional fibre. This applies to any finite étale
map on a resolution, before choosing a period or a monodromy representation. -/
theorem sheet_of_injective_branch {A : Scheme.{0}} {ρ : A ⟶ Sp ℂ}
    (hp : P.Resolves i π p) (hd : DenseRange i) [IsProper p]
    (e : A ⟶ P.Y) [IsFinite e] [Etale e] (w : e ≫ P.π = ρ)
    (x : π.An s₀) (t : (e ≫ p).fromNormalization.An x.val)
    (ht : ∃ W, IsOpen W ∧ t.val ∈ W ∧ InjOn (e ≫ p).fromNormalization.pt W) :
    let S := p.an hp.over ⁻¹' {x}
    let E := e.an w ⁻¹' S
    ∃ (y : S) (c : ConnectedComponents ↥E),
      {v : (S.restrictPreimage (e.an w)) ⁻¹' {y} | ConnectedComponents.mk v.val = c}.ncard = 1 := by
  let g := e ≫ p
  let S := p.an hp.over ⁻¹' {x}
  let E := e.an w ⁻¹' S
  let f : ρ.An s₀ → P.π.An s₀ := e.an w
  let u : ρ.An s₀ → g.normalization.pt ℂ := fun v ↦ g.toNormalization.pt v.val
  let r := g.fromNormalization
  have comp : ∀ v, r.pt (u v) = p.pt (f v).val := by
    intro v
    change g.fromNormalization.pt (g.toNormalization.pt v.val) = p.pt (e.pt v.val)
    rw [← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]; rfl
  obtain ⟨W,hW,htW,hi⟩ := ht
  obtain ⟨z₀,hz₀⟩ := lift_normalization g x.val t
  have wg : g ≫ π = ρ := by rw [show g = e ≫ p from rfl, Category.assoc,hp.over,w]
  let z : E := (fibreEquiv g wg x).symm z₀
  have hz : u z.val ∈ W := by change g.toNormalization.pt z₀.val ∈ W; rw [hz₀]; exact htW
  let U : E → r.An x.val := fun v ↦ ⟨u v.val,(comp v.val).trans
    (congrArg Subtype.val (show p.an hp.over (f v.val) = x from v.property))⟩
  have hu : Continuous u := g.toNormalization.continuous_pt.comp continuous_subtype_val
  have hU : Continuous U := (hu.comp continuous_subtype_val).subtype_mk _
  have cl : IsClopen {v : E | u v.val ∈ W} := by
    refine ⟨?_,hW.preimage (hu.comp continuous_subtype_val)⟩
    have eq : {v : E | u v.val ∈ W} = U ⁻¹' {U z} := by
      ext v
      change u v.val ∈ W ↔ U v = U z
      exact ⟨fun hv ↦ Subtype.ext (hi hv hz ((U v).property.trans (U z).property.symm)),
        fun hv ↦ (show u v.val = u z.val from congrArg Subtype.val hv).symm ▸ hz⟩
    rw [eq]; exact isClosed_singleton.preimage hU
  let y := S.restrictPreimage f z
  let d : ↥((S.restrictPreimage f) ⁻¹' {y}) := ⟨z,rfl⟩
  refine ⟨y,ConnectedComponents.mk z,Set.ncard_eq_one.mpr ⟨d,
    Set.eq_singleton_iff_unique_mem.mpr ⟨rfl,?_⟩⟩⟩
  intro v hv
  have hvW : u v.val.val ∈ W := cl.connectedComponent_subset hz (ConnectedComponents.coe_eq_coe'.mp hv)
  have dense := (analytic_resolution hp s₀ hd).2.2.2.2.2
  have := IsQuasiProjective.isSeparated P.π
  have : IsSeparated ρ := by rw [← w]; infer_instance
  have good (a b : ρ.An s₀) (ha : f a ∈ p.an hp.over ⁻¹' locus i π s₀)
      (hab : u a = u b) : a = b :=
    Subtype.ext (normalization_generic hp e (z := a.val) (z' := b.val) ha hab)
  apply Subtype.ext
  apply Subtype.ext
  exact separate_on_branch (p := fun a : P.π.An s₀ ↦ p.pt a.val) dense
    (e.isOpenMap_an w) hu comp good hW hi hvW hz
    (congrArg Subtype.val (show S.restrictPreimage f v.val = y from v.property))

/-- There is a point at which the *scheme-theoretic* fibre is reduced.
This is a local ring test, not a hypothesis on transport, and does not
require flatness of the relative normalization. -/
def HasReducedBranch {A : Scheme.{0}} (g : A ⟶ X) [IsProper g] (x : X) : Prop :=
  ∃ z : g.normalization, g.fromNormalization z = x ∧
    _root_.IsReduced (BranchRing g.fromNormalization z)

/-- The image of the étale locus is contained in the single-branch test. -/
theorem of_etale_branch {A : Scheme.{0}} (g : A ⟶ X) [IsProper g]
    [LocallyOfFiniteType g.fromNormalization] {x : X}
    (hx : x ∈ Set.range (g.fromNormalization.etaleLocus.ι ≫ g.fromNormalization)) :
    HasReducedBranch g x := by
  obtain ⟨t,rfl⟩ := hx
  let r := g.fromNormalization
  let z := r.etaleLocus.ι t
  have ht : r.EtaleAt z := t.property
  exact ⟨z,rfl,reduced_of_unramified_stalk r z ht.formal.formallyUnramified⟩

private theorem branch_point (π : X ⟶ Sp ℂ) {A : Scheme.{0}} (g : A ⟶ X) [IsProper g]
    [IsFinite g.fromNormalization] (x : X.pt ℂ) (h : HasReducedBranch g x.support) :
    ∃ (t : g.fromNormalization.An x) (W : Set (g.normalization.pt ℂ)),
      IsOpen W ∧ t.val ∈ W ∧ InjOn g.fromNormalization.pt W := by
  let r := g.fromNormalization
  obtain ⟨z,hz,hred⟩ := h
  obtain ⟨O,ho,hu⟩ := unramified_open r z (unramified_stalk π r z hred)
  let x' : (𝟙 X : X ⟶ X).An x := ⟨x,by apply Scheme.pt.ext; exact Category.comp_id _⟩
  obtain ⟨a,ha⟩ := ((O.ι ≫ r).mem_range_an (Category.comp_id _) x').mpr ⟨⟨z,ho⟩,hz⟩
  exact ⟨⟨O.ι.pt a.val,congrArg Subtype.val ha⟩,injective_near r O a.val⟩

/-- Failure produces a global finite étale surjection of the resolution.
Its relative normalization is a finite surjection from a normal scheme,
étale over the original open; at one exceptional point its fibre is
nonreduced at *every* point. No comparison for the germ cover is assumed. -/
theorem exists_bad_normalization (hp : P.Resolves i π p) (hd : DenseRange i)
    (hc : ∀ x : π.An s₀, _root_.IsConnected (p.an hp.over ⁻¹' {x}))
    (h : LocalLifts M (period ∘ p.an hp.over))
    (hn : ¬ ComponentFixed (⟨p.an hp.over,p.continuous_an hp.over⟩ :
      C(P.π.An s₀,π.An s₀)) h.covering) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ x ∉ locus i π s₀, ∃ (A : Scheme.{0}) (e : A ⟶ P.Y) (_ : IsFinite e),
      Etale e ∧ Surjective e ∧ IsFinite (e ≫ p).fromNormalization ∧
      Surjective (e ≫ p).fromNormalization ∧ nnNormal (e ≫ p).normalization ∧
      Etale (pullback.snd (e ≫ p).fromNormalization i) ∧
      ¬ HasReducedBranch (e ≫ p) x.val.support := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  let Y : SchFT ℂ := ⟨P.Y,P.π⟩
  rw [componentFixed_iff hp hd hc h] at hn
  push Not at hn
  obtain ⟨x,hx,hbad⟩ := hn
  let S := p.an hp.over ⁻¹' {x}
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp (hc x)
  let : LocallyPathConnectedSpace S := resolution_fibre_lpc p hp.over x
  obtain ⟨a⟩ := (inferInstance : Nonempty S)
  have constF (u v : S) : period (p.an hp.over u.val) = period (p.an hp.over v.val) :=
    congrArg period ((show p.an hp.over u.val = x from u.property).trans
      (show p.an hp.over v.val = x from v.property).symm)
  obtain ⟨A,e,hf,he,hs,_,_,profile⟩ := etale_detector (Y := Y) (F := period ∘ p.an hp.over)
    h S a constF
  obtain ⟨hr,hsr,hnr,her⟩ := normalization_properties hp hd e.hom
  refine ⟨x,hx,A.X,e.hom,hf,he,hs,hr,hsr,hnr,her,fun hgood ↦ ?_⟩
  obtain ⟨t,ht⟩ := branch_point π (e.hom ≫ p) x.val hgood
  obtain ⟨y,c,hc'⟩ := sheet_of_injective_branch hp hd e.hom e.over x t ht
  exact hbad a ((profile y c).symm.trans hc')

/-- A scheme-theoretic sufficient condition for the comparison, with one
reduced point of the normalization fibre for each exceptional point and
each finite étale surjection. -/
theorem componentFixed_of_normalization (hp : P.Resolves i π p) (hd : DenseRange i)
    (hc : ∀ x : π.An s₀, _root_.IsConnected (p.an hp.over ⁻¹' {x}))
    (h : LocalLifts M (period ∘ p.an hp.over))
    (hb : letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
          ∀ x ∉ locus i π s₀, ∀ (A : Scheme.{0}) (e : A ⟶ P.Y) [IsFinite e],
            Etale e → Surjective e → HasReducedBranch (e ≫ p) x.val.support) :
    ComponentFixed (⟨p.an hp.over,p.continuous_an hp.over⟩ : C(P.π.An s₀,π.An s₀)) h.covering := by
  by_contra hn
  obtain ⟨x,hx,A,e,hf,he,hs,_,_,_,_,hbad⟩ := exists_bad_normalization hp hd hc h hn
  exact hbad (hb x hx A e he hs)

/-- Scalar removal supplies connectedness, and finite period fibres are
used only for the final step to atlas lifts. -/
theorem atlasLifts_of_normalization (hp : P.Resolves i π p) (hd : DenseRange i)
    {m : ℕ} {b : π.An s₀ → Cn m} (he : Continuous b)
    (hn : ScalarRemovable b (locus i π s₀))
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (h : LocalLifts M (period ∘ p.an hp.over))
    (hb : letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
          ∀ x ∉ locus i π s₀, ∀ (A : Scheme.{0}) (e : A ⟶ P.Y) [IsFinite e],
            Etale e → Surjective e → HasReducedBranch (e ≫ p) x.val.support) :
    AtlasLifts M period := by
  have hc := resolution_connected hp hd he hn
  exact atlasLifts_of_componentFixed hp hd hc hf h (componentFixed_of_normalization hp hd hc h hb)

end Algebraic

section Cyclic

open CategoryTheory.Limits Positive.PathGeneration Positive.PathGeneration.LocalSystem KltTopology
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Curves Q478.Cover
local notation "s₀" => Sp.pt (RingHom.id ℂ)

/-- A finite relative power of a finite étale morphism. The test objects here
are schemes, not just complex points: reindexing gives genuine morphisms. -/
private theorem relative_power {A Y : Scheme.{0}} (e : A ⟶ Y) [IsFinite e] [Etale e]
    (J : Type) [Finite J] :
    ∃ (B : Scheme.{0}) (r : B ⟶ Y) (v : J → (B ⟶ A)), IsFinite r ∧ Etale r ∧
      (∀ j, v j ≫ e = r) ∧
      ∀ (D : Scheme.{0}) (b : D ⟶ Y) (u : J → (D ⟶ A)), (∀ j, u j ≫ e = b) →
        ∃! t : D ⟶ B, t ≫ r = b ∧ ∀ j, t ≫ v j = u j := by
  induction J using Finite.induction_empty_option with
  | of_equiv a ih =>
    obtain ⟨B,r,v,hf,he,hv,hl⟩ := ih
    refine ⟨B,r,v ∘ a.symm,hf,he,fun j ↦ hv _,fun D b u hu ↦ ?_⟩
    obtain ⟨t,⟨ht,htv⟩,uniq⟩ := hl D b (u ∘ a) (fun _ ↦ hu _)
    refine ⟨t,⟨ht,fun j ↦ by simpa using htv (a.symm j)⟩,fun z hz ↦ uniq z ⟨hz.1,?_⟩⟩
    intro j
    simpa using hz.2 (a j)
  | h_empty =>
    refine ⟨Y,𝟙 _,PEmpty.elim,inferInstance,inferInstance,fun j ↦ j.elim,fun D b u _ ↦ ?_⟩
    exact ⟨b,⟨Category.comp_id _,fun j ↦ j.elim⟩,fun _ h ↦ (Category.comp_id _).symm.trans h.1⟩
  | @h_option J _ ih =>
    obtain ⟨B,r,v,hf,he,hv,hl⟩ := ih
    let w : Option J → (pullback e r ⟶ A)
      | none => pullback.fst e r
      | some j => pullback.snd e r ≫ v j
    refine ⟨pullback e r,pullback.snd e r ≫ r,w,inferInstance,inferInstance,?_,?_⟩
    · rintro (_|j)
      · exact pullback.condition
      · exact (Category.assoc ..).trans (congrArg (pullback.snd e r ≫ ·) (hv j))
    intro D b u hu
    obtain ⟨t,⟨ht,htv⟩,uniq⟩ := hl D b (fun j ↦ u (some j)) (fun _ ↦ hu _)
    refine ⟨pullback.lift (u none) t ((hu none).trans ht.symm),⟨by simpa using ht,?_⟩,?_⟩
    · rintro (_|j)
      · exact pullback.lift_fst ..
      · simp only [w,pullback.lift_snd_assoc,htv]
    · intro z hz
      apply pullback.hom_ext
      · rw [pullback.lift_fst]; exact hz.2 none
      · rw [pullback.lift_snd]
        exact uniq _ ⟨(Category.assoc ..).trans hz.1,fun j ↦ (Category.assoc ..).trans (hz.2 (some j))⟩

/-- Reindex a tuple of distinct sheets by a prime order element of the
restricted monodromy. Its orbit is connected *inside the inverse image of S*.
No algebraization theorem for deck transformations is needed. -/
private theorem cycle_on_power {Y A : SchFT ℂ} (e : A ⟶ Y) [IsFinite e.hom] [Etale e.hom]
    (S : Set Y.ratPt) (a : S) {G : Type} [Group G] [Finite G]
    (b : G ≃ ↥(e.pt ⁻¹' {a.val})) (γ : FundamentalGroup S a) (g : G) (hg : g ≠ 1)
    (n : ℕ) (hn : g ^ n = 1)
    (follow : ∀ j, e.finCovering_pt.covering.monodromy
      (γ.toPath.map (⟨Subtype.val,continuous_subtype_val⟩ : C(S,Y.ratPt))) (b j) = b (g * j)) :
    ∃ (B : SchFT ℂ) (r : B ⟶ Y) (d : End B.X) (z : ↥(r.pt ⁻¹' S)),
      IsFinite r.hom ∧ Etale r.hom ∧ d ≫ r.hom = r.hom ∧ d ^ n = 1 ∧
      d.pt z.val.val ≠ z.val.val ∧ ∃ w : ↥(r.pt ⁻¹' S),
        Joined z w ∧ d.pt z.val.val = w.val.val := by
  obtain ⟨D,q,v,hf,he,hv,hl⟩ := relative_power e.hom G
  have : IsSFT (q ≫ Y.π) := ⟨⟩
  let B : SchFT ℂ := ⟨D,q ≫ Y.π⟩
  let r : B ⟶ Y := ⟨q,rfl⟩
  have ext (T : Scheme.{0}) (s t : T ⟶ D) (hs : s ≫ q = t ≫ q)
      (ht : ∀ j, s ≫ v j = t ≫ v j) : s = t := by
    have h := hl T (t ≫ q) (fun j ↦ t ≫ v j) (by intro j; rw [Category.assoc,hv])
    exact h.unique ⟨hs,ht⟩ ⟨rfl,fun _ ↦ rfl⟩
  obtain ⟨d,⟨dq,dv⟩,_⟩ := hl D q (fun j ↦ v (g*j)) (fun _ ↦ hv _)
  let δ : End D := d
  change δ ≫ q = q at dq
  change ∀ j, δ ≫ v j = v (g*j) at dv
  have dn (k : ℕ) : (δ ^ k) ≫ q = q ∧ ∀ j, (δ ^ k) ≫ v j = v (g^k*j) := by
    induction k with
    | zero => simp [End.one_def]
    | succ k ih =>
      rw [pow_succ',End.mul_def]
      refine ⟨by rw [Category.assoc,dq,ih.1],fun j ↦ ?_⟩
      rw [Category.assoc,dv,ih.2,pow_succ,mul_assoc]
  have ord : δ ^ n = 1 := by
    apply ext D _ _ ((dn n).1.trans (Category.id_comp _).symm)
    intro j
    rw [(dn n).2,hn,one_mul,Category.id_comp]
  obtain ⟨t,⟨tq,tv⟩,_⟩ := hl (Sp ℂ) a.val.val.hom (fun j ↦ (b j).val.val.hom)
    (fun j ↦ congrArg (fun x : Y.ratPt ↦ x.val.hom) (show e.pt (b j).val = a.val from (b j).property))
  let y : B.ratPt := ⟨⟨t⟩,by
    apply Scheme.pt.ext
    exact (Category.assoc t q Y.π).symm.trans ((congrArg (· ≫ Y.π) tq).trans
      (congrArg Scheme.pt.hom (show Y.π.pt a.val.val = s₀ from a.val.property)))⟩
  have hy : r.pt y = a.val := Subtype.ext (Scheme.pt.ext tq)
  let z : ↥(r.pt ⁻¹' S) := ⟨y,show r.pt y ∈ S from hy.symm ▸ a.property⟩
  have : IsFinite r.hom := hf
  have : Etale r.hom := he
  let R := r.finCovering_pt (b := s₀) |>.covering
  let L := R.restrictPreimage S
  let z' : Pfiber (S.restrictPreimage r.pt) a := ⟨z,Subtype.ext hy⟩
  let w := L.monodromy γ.toPath z'
  change d ≫ q = q at dq
  change ∀ j, d ≫ v j = v (g*j) at dv
  refine ⟨B,r,d,z,hf,he,dq,ord,?_,w.val,(Covering.exists_monodromy_eq L z' w).mp ⟨_,rfl⟩,?_⟩
  · intro h
    apply hg
    apply b.injective
    apply Subtype.ext
    apply Subtype.ext
    apply Scheme.pt.ext
    have hd : t ≫ d = t := congrArg Scheme.pt.hom h
    rw [← tv,← tv,← mul_one g,← dv,← Category.assoc,hd]
  · apply Scheme.pt.ext
    change t ≫ d = _
    apply ext
    · rw [Category.assoc,dq,tq]
      exact (congrArg (fun x : Y.ratPt ↦ x.val.hom)
        (congrArg Subtype.val (show S.restrictPreimage r.pt w.val = a from w.property))).symm
    intro j
    let f : B ⟶ A := ⟨v j,by rw [← e.over,← Category.assoc,hv]⟩
    have hcomm (c : ↥(r.pt ⁻¹' S)) : e.pt (f.pt c.val) = (S.restrictPreimage r.pt c).val :=
      Subtype.ext (Scheme.pt.ext ((Category.assoc ..).trans (congrArg (c.val.val.hom ≫ ·) (hv j))))
    have eq := Covering.monodromy_natural L e.finCovering_pt.covering
      (⟨Subtype.val,continuous_subtype_val⟩ : C(S,Y.ratPt))
      ((f.continuous_pt s₀).comp continuous_subtype_val) hcomm γ.toPath z'
    have start : Covering.fiberMap hcomm a z' = b j :=
      Subtype.ext (Subtype.ext (Scheme.pt.ext (tv j)))
    rw [start,follow] at eq
    rw [Category.assoc,dv,tv]
    exact congrArg (fun l : ↥(e.pt ⁻¹' {a.val}) ↦ l.val.val.hom) eq

/-- Keep the connected component through the chosen tuple. On the entire
power the permutation could fix diagonal tuples! On this summand it has no
fixed complex point, by uniqueness of lifts on a connected space. -/
private theorem connected_summand {Y B : SchFT ℂ} (r : B ⟶ Y) [IsFinite r.hom]
    [Etale r.hom] (S : Set Y.ratPt) (d : End B.X) (n : ℕ) (z w : ↥(r.pt ⁻¹' S))
    (dr : d ≫ r.hom = r.hom) (dn : d ^ n = 1) (nz : d.pt z.val.val ≠ z.val.val)
    (join : Joined z w) (dz : d.pt z.val.val = w.val.val) :
    ∃ (A : SchFT ℂ) (e : A ⟶ Y) (δ : End A.X) (a b : ↥(e.pt ⁻¹' S)),
      IsFinite e.hom ∧ Etale e.hom ∧ ConnectedSpace A.X ∧ δ ≫ e.hom = e.hom ∧
      δ ^ n = 1 ∧ (∀ y : A.ratPt, δ.pt y.val ≠ y.val) ∧ Joined a b ∧
      δ.pt a.val.val = b.val.val := by
  let y := z.val.val.support
  have := ret_ratPt_locallyPathConnected B
  have := ret_finite_components B
  have : Finite (_root_.ConnectedComponents B.X) := Finite.of_equiv (ZerothHomotopy B.ratPt)
    (connectedComponentsEquivZerothHomotopy.symm.trans (algebraicComponents B))
  have ho : IsOpen (connectedComponent y) := by
    have hc := (Set.toFinite ({ConnectedComponents.mk y}ᶜ : Set (_root_.ConnectedComponents B.X))).isClosed
    have aux := hc.isOpen_compl.preimage ConnectedComponents.continuous_coe
    rw [compl_compl] at aux
    convert aux using 1
    ext v
    exact ConnectedComponents.coe_eq_coe'.symm
  let U : B.X.Opens := ⟨connectedComponent y,ho⟩
  have : IsClosedImmersion U.ι := (isClosedImmersion_iff _).mpr
    ⟨inferInstance,U.ι.isEmbedding,by rw [U.range_ι]; exact isClosed_connectedComponent⟩
  let L := join.somePath
  let f := fun t : unitInterval ↦ (L t).val
  have cf : Continuous f := continuous_subtype_val.comp L.continuous
  have f0 : f 0 = z.val := congrArg Subtype.val L.source
  have f1 : f 1 = w.val := congrArg Subtype.val L.target
  have mem (t : unitInterval) : (f t).val.support ∈ connectedComponent y := by
    let s := fun t ↦ (f t).val.support
    have cs : Continuous s := Scheme.pt.continuous_support.comp (continuous_subtype_val.comp cf)
    exact (isPreconnected_range cs).subset_connectedComponent
      (show y ∈ range s from ⟨0,congrArg (fun v : B.ratPt ↦ v.val.support) f0⟩) ⟨t,rfl⟩
  let τ : B.X ⟶ B.X := d
  have moved : τ y ∈ connectedComponent y := by
    change τ z.val.val.support ∈ _
    rw [← Scheme.pt.support_pt]; change (d.pt z.val.val).support ∈ _
    rw [dz,← f1]; exact mem _
  have inc : range ⇑(U.ι ≫ d) ⊆ range ⇑U.ι := by
    rw [U.range_ι]
    rintro _ ⟨v,rfl⟩
    change τ v.val ∈ connectedComponent y
    rw [connectedComponent_eq moved]
    exact τ.continuous.mapsTo_connectedComponent y v.property
  let δ : End U.toScheme := IsOpenImmersion.lift U.ι (U.ι ≫ d) inc
  have fac : δ ≫ U.ι = U.ι ≫ d := IsOpenImmersion.lift_fac ..
  have eq (k : ℕ) : (δ ^ k) ≫ U.ι = U.ι ≫ (d ^ k) := by
    induction k with
    | zero => simp [End.one_def]
    | succ k ih => rw [pow_succ',pow_succ',End.mul_def,End.mul_def,Category.assoc,fac,
        ← Category.assoc,ih,Category.assoc]
  have ord : δ ^ n = 1 := by
    apply (cancel_mono U.ι).mp
    rw [eq,dn,End.one_def,End.one_def,Category.id_comp,Category.comp_id]
  have : IsSFT (U.ι ≫ B.π) := ⟨⟩
  let A : SchFT ℂ := ⟨U.toScheme,U.ι ≫ B.π⟩
  let e : A ⟶ Y := ⟨U.ι ≫ r.hom,by rw [Category.assoc,r.over]⟩
  have ef : IsFinite e.hom := show IsFinite (U.ι ≫ r.hom) by infer_instance
  have ee : Etale e.hom := show Etale (U.ι ≫ r.hom) by infer_instance
  have ca : ConnectedSpace A.X := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have := ret_ratPt_connected A
  have de : δ ≫ e.hom = e.hom := by
    change δ ≫ U.ι ≫ r.hom = _
    rw [← Category.assoc,fac,Category.assoc,dr]
  have dw : δ ≫ A.π = A.π := by rw [← e.over,← Category.assoc,de]
  let D : A ⟶ A := ⟨δ,dw⟩
  have lifts (t : unitInterval) : ∃ a : A.ratPt, U.ι.pt a.val = (f t).val := by
    obtain ⟨a,ha⟩ := (Scheme.pt.mem_range_pt_iff U.ι (f t).val).mpr (by rw [U.range_ι]; exact mem t)
    exact ⟨⟨a,by change (U.ι ≫ B.π).pt a = _; rw [Scheme.pt.pt_comp,ha,(f t).property]⟩,ha⟩
  choose u hu using lifts
  have cu : Continuous u := by
    apply continuous_induced_rng.mpr
    apply U.ι.isOpenEmbedding_pt.toIsEmbedding.continuous_iff.mpr
    exact (show U.ι.pt ∘ (Subtype.val ∘ u) = Subtype.val ∘ f from funext hu).symm ▸
      (continuous_subtype_val.comp cf)
  have em (t : unitInterval) : e.pt (u t) = r.pt (f t) :=
    Subtype.ext (congrArg r.hom.pt (hu t))
  let v : unitInterval → ↥(e.pt ⁻¹' S) := fun t ↦ ⟨u t,show e.pt (u t) ∈ S by
    rw [em]; exact (L t).property⟩
  have eqpt (a : A.ratPt) : U.ι.pt (δ.pt a.val) = d.pt (U.ι.pt a.val) := by
    rw [← Scheme.pt.pt_comp,fac,Scheme.pt.pt_comp]
  refine ⟨A,e,δ,v 0,v 1,ef,ee,ca,de,ord,?_,⟨⟨⟨v,cu.subtype_mk _⟩,rfl,rfl⟩⟩,?_⟩
  · intro a ha
    have comm : e.pt ∘ D.pt = e.pt ∘ (id : A.ratPt → A.ratPt) := by
      funext t
      apply Subtype.ext
      exact congrArg (fun m : A.X ⟶ Y.X ↦ m.pt t.val) de
    have idD : D.pt = (id : A.ratPt → A.ratPt) := e.finCovering_pt.covering.eq_of_comp_eq
      (D.continuous_pt s₀) continuous_id comm a (Subtype.ext ha)
    have h0 : δ.pt (u 0).val = (u 0).val := congrArg Subtype.val (congrFun idD (u 0))
    apply nz
    rw [← f0,← hu,← eqpt,h0]
  · apply U.ι.isOpenEmbedding_pt.injective
    change U.ι.pt (δ.pt (u 0).val) = U.ι.pt (u 1).val
    rw [eqpt,hu,hu,f0,f1,dz]

/-- Every prime factor of the restricted germ action is detected by a genuine
prime order deck transformation of a connected finite étale scheme. It has
no fixed complex point, but preserves a path component over `S`. There is no
connectedness assumption on `S` or `Y`, and no surjectivity claim over other
components of `Y`. -/
theorem prime_detector {Y : SchFT ℂ} [Smooth Y.π] {F : Y.ratPt → Set (Fil V)}
    (h : LocalLifts M F) (S : Set Y.ratPt) (a : S) (hc : ∀ u v : S, F u.val = F v.val)
    (n : ℕ) (hn : n.Prime) (hd : n ∣ Nat.card (mon h
      (⟨Subtype.val,continuous_subtype_val⟩ : C(S,Y.ratPt)) a).range) :
    ∃ (A : SchFT ℂ) (e : A ⟶ Y) (δ : End A.X) (z w : ↥(e.pt ⁻¹' S)),
      IsFinite e.hom ∧ Etale e.hom ∧ ConnectedSpace A.X ∧ δ ≫ e.hom = e.hom ∧
      orderOf δ = n ∧ (∀ y : A.ratPt, δ.pt y.val ≠ y.val) ∧ Joined z w ∧
      δ.pt z.val.val = w.val.val := by
  let j : C(S,Y.ratPt) := ⟨Subtype.val,continuous_subtype_val⟩
  let μ := h.covering.monodromyPerm a.val
  obtain ⟨q,hq⟩ := finite_detector h a.val
  obtain ⟨A,e,hf,he,_,⟨B⟩,_⟩ := smooth_regular_cover (O := Y) μ.rangeRestrict q
  let φ := q.map.comp (μ.rangeRestrict.comp (FundamentalGroup.map j a))
  have : Finite (μ.comp (FundamentalGroup.map j a)).range := finite_mon h j hc a
  let := Fintype.ofFinite φ.range
  let : Fact n.Prime := ⟨hn⟩
  have div : n ∣ Fintype.card φ.range := by
    rw [← Nat.card_eq_fintype_card,show Nat.card φ.range = _ from
      order_reduction μ (FundamentalGroup.map j a) q hq]
    exact hd
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card n div
  obtain ⟨pow,ne⟩ := orderOf_eq_prime_iff.mp hg
  obtain ⟨γ,eq⟩ := g.property
  have follow (k) : e.finCovering_pt.covering.monodromy (γ.toPath.map j) (B.coord k) =
      B.coord (g.val * k) := by
    rw [← eq]; exact B.follow (FundamentalGroup.map j a γ) k
  obtain ⟨T,r,d,z,hfr,her,dr,dn,nz,w,join,dz⟩ := cycle_on_power e S a B.coord γ g.val
    (fun en ↦ ne (Subtype.ext en)) n (congrArg (fun t : φ.range ↦ t.val) pow) follow
  obtain ⟨C,t,δ,u,v,ht,het,hc',δt,δn,free,path,δu⟩ := connected_summand r S d n z w dr dn nz join dz
  refine ⟨C,t,δ,u,v,ht,het,hc',δt,orderOf_eq_prime_iff.mpr ⟨δn,?_⟩,free,path,δu⟩
  intro eq
  apply free u.val
  rw [eq,End.one_def]
  exact Scheme.pt.ext (Category.comp_id _)

/-- Descent of an action through relative normalization, including its power
relation. No smoothness or normality of the base is required. -/
theorem descend_power {A X : Scheme.{0}} (g : A ⟶ X) [QuasiCompact g] [QuasiSeparated g]
    (d : End A) (dg : d ≫ g = g) (n : ℕ) (dn : d ^ n = 1) :
    ∃ D : End g.normalization, g.toNormalization ≫ D = d ≫ g.toNormalization ∧
      D ≫ g.fromNormalization = g.fromNormalization ∧ D ^ n = 1 := by
  have comm : g = (d ≫ g.toNormalization) ≫ g.fromNormalization := by
    rw [Category.assoc,g.toNormalization_fromNormalization,dg]
  let D : End g.normalization := g.normalizationDesc _ _ comm
  have l : g.toNormalization ≫ D = d ≫ g.toNormalization := g.toNormalization_normalizationDesc ..
  have r : D ≫ g.fromNormalization = g.fromNormalization := g.normalizationDesc_comp ..
  have pow (k : ℕ) : g.toNormalization ≫ (D ^ k) = (d ^ k) ≫ g.toNormalization ∧
      (D ^ k) ≫ g.fromNormalization = g.fromNormalization := by
    induction k with
    | zero => simp [End.one_def]
    | succ k ih =>
      rw [pow_succ,pow_succ,End.mul_def,End.mul_def]
      constructor
      · rw [← Category.assoc,l,Category.assoc,ih.1,Category.assoc]
      · rw [Category.assoc,ih.2,r]
  refine ⟨D,l,r,Scheme.Hom.normalization.hom_ext g _ _ g.fromNormalization ?_ (pow n).2
    (Category.id_comp _)⟩
  rw [(pow n).1,dn,End.one_def,End.one_def,Category.id_comp,Category.comp_id]

/-- A path in a fibre has constant image in a quasi-finite intermediate
scheme. Use the discrete *scheme* fibre, not an unramifiedness hypothesis. -/
private theorem same_branch {X B A : Scheme.{0}} {π : X ⟶ Sp ℂ} (x : π.An s₀)
    (u : A ⟶ B) (r : B ⟶ X) [LocallyQuasiFinite r] {T : Type} [TopologicalSpace T]
    (f : T → A.pt ℂ) (cf : Continuous f) (hf : ∀ t, (u ≫ r).pt (f t) = x.val)
    {a b : T} (ab : Joined a b) : u.pt (f a) = u.pt (f b) := by
  let v : T → r.An x.val := fun t ↦ ⟨u.pt (f t),hf t⟩
  have cv : Continuous v := (u.continuous_pt.comp cf).subtype_mk _
  let s : T → ↥(r ⁻¹' {x.val.support}) := fun t ↦ ⟨(v t).val.support,by
    change r (v t).val.support = x.val.support
    rw [← Scheme.pt.support_pt,(v t).property]⟩
  have cs : Continuous s := (Scheme.pt.continuous_support.comp
    (continuous_subtype_val.comp cv)).subtype_mk _
  have := (r.isDiscrete_preimage_singleton x.val.support).to_subtype
  have eq : s a = s b := by
    have h := isPreconnected_univ.constant (cs.comp ab.somePath.continuous).continuousOn
      (mem_univ (0 : unitInterval)) (mem_univ (1 : unitInterval))
    simpa only [Function.comp_apply,Path.source,Path.target] using h
  have rat (t : T) : (r ≫ π).pt (v t).val = s₀ := by
    rw [Scheme.pt.pt_comp,(v t).property,x.property]
  exact Scheme.pt.rational_ext (r ≫ π) (rat a) (rat b) (congrArg Subtype.val eq)

end Cyclic

section Traits

open CategoryTheory.Limits
variable {A X I N : Scheme.{0}} {i : I ⟶ X}

/-- A valuation spectrum on the normalization, meeting the original open
generically. Reparametrization is allowed: the trait need not lie in the
fixed locus. No map to the resolution is part of these data. -/
def InvariantTrait (i : I ⟶ X) (r : N ⟶ X) (D : End N) (t : N.pt ℂ) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : ValuationRing R)
    (c : Sp R ⟶ N) (k : Sp ℂ ⟶ Sp R) (σ : End (Sp R)),
    k ≫ c = t.hom ∧ k ≫ σ = k ∧ σ ≫ c = c ≫ D ∧
    ∃ j : Sp (FractionRing R) ⟶ I, j ≫ i = Sp.map (algebraMap R (FractionRing R)) ≫ c ≫ r

/-- The isomorphism over the open, in test-scheme form. In particular it
works for arbitrary fraction fields rather than just complex points. -/
theorem unique_generic [IsOpenImmersion i] (g : A ⟶ X) [QuasiCompact g] [QuasiSeparated g]
    [IsFinite (pullback.snd g i)] {T : Scheme.{0}} (t : T ⟶ g.normalization)
    (j : T ⟶ I) (hj : j ≫ i = t ≫ g.fromNormalization) :
    ∃! a : T ⟶ A, a ≫ g.toNormalization = t := by
  let m := (pullback.snd g i).toNormalization ≫ g.normalizationPullback i
  have : IsIso m := by unfold m; infer_instance
  have mf : m ≫ pullback.fst _ _ = pullback.fst g i ≫ g.toNormalization := by
    unfold m
    rw [Category.assoc,g.toNormalization_normalizationPullback_fst]
  have ms : m ≫ pullback.snd _ _ = pullback.snd g i := by
    unfold m
    rw [Category.assoc,g.normalizationPullback_snd,Scheme.Hom.toNormalization_fromNormalization]
  let l := pullback.lift t j hj.symm ≫ inv m
  have lm : l ≫ m = pullback.lift t j hj.symm := by simp [l]
  refine ⟨l ≫ pullback.fst g i,?_,?_⟩
  · change (l ≫ pullback.fst g i) ≫ g.toNormalization = t
    rw [Category.assoc l,← mf,← Category.assoc,lm,pullback.lift_fst]
  intro a ha
  let k := pullback.lift a j (show a ≫ g = j ≫ i by
    rw [hj,← ha,Category.assoc,g.toNormalization_fromNormalization])
  have kl : k = l := by
    apply (cancel_mono m).mp
    rw [lm]
    apply pullback.hom_ext
    · rw [Category.assoc,mf,← Category.assoc,show k ≫ pullback.fst g i = a from pullback.lift_fst ..,
        ha,pullback.lift_fst]
    · rw [Category.assoc,ms]; exact (pullback.lift_snd ..).trans (pullback.lift_snd ..).symm
  rw [← kl]; exact (pullback.lift_fst ..).symm

/-- Properness lifts an invariant trait, and separatedness forces the lift
to intertwine the actions. The closed point is fixed on the modification.
The argument does not assume the upstairs fibre has a fixed point. -/
theorem fixed_of_trait [IsOpenImmersion i] (g : A ⟶ X) [IsProper g]
    [IsFinite (pullback.snd g i)] (d : End A) (D : End g.normalization)
    (comm : g.toNormalization ≫ D = d ≫ g.toNormalization)
    (base : D ≫ g.fromNormalization = g.fromNormalization) (t : g.normalization.pt ℂ)
    (ht : InvariantTrait i g.fromNormalization D t) :
    ∃ a : A.pt ℂ, g.toNormalization.pt a = t ∧ d.pt a = a := by
  obtain ⟨R,_,_,_,c,k,σ,kc,ks,sc,j,hj⟩ := ht
  let η := Sp.map (algebraMap R (FractionRing R))
  have : IsProper (g.toNormalization ≫ g.fromNormalization) := by
    rw [g.toNormalization_fromNormalization]; infer_instance
  have := IsProper.of_comp g.toNormalization g.fromNormalization
  have hv : ValuativeCriterion g.toNormalization := by
    have h : IsProper g.toNormalization := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  obtain ⟨a,ha,_⟩ := unique_generic (i := i) g (η ≫ c) j (by rw [Category.assoc]; exact hj)
  let Q : ValuativeCommSq g.toNormalization :=
    { R := R, K := FractionRing R, i₁ := a, i₂ := c, commSq := ⟨ha⟩ }
  obtain ⟨l,_,hl⟩ := (hv.existence Q).exists_lift
  change l ≫ g.toNormalization = c at hl
  have u : (σ ≫ l) ≫ g.toNormalization = c ≫ D := by rw [Category.assoc,hl,sc]
  have v : (l ≫ d) ≫ g.toNormalization = c ≫ D := by rw [Category.assoc,← comm,← Category.assoc,hl]
  have gen := unique_generic g (η ≫ c ≫ D) j (by rw [Category.assoc,Category.assoc,base]; exact hj)
  have eq : η ≫ σ ≫ l = η ≫ l ≫ d := gen.unique (by rw [Category.assoc,u]) (by rw [Category.assoc,v])
  let Q' : ValuativeCommSq g.toNormalization :=
    { R := R, K := FractionRing R, i₁ := η ≫ l ≫ d, i₂ := c ≫ D, commSq := ⟨by rw [Category.assoc,v]; rfl⟩ }
  have cmp : σ ≫ l = l ≫ d := congrArg CommSq.LiftStruct.l
    ((hv.uniqueness Q').elim (⟨σ ≫ l,eq,u⟩ : Q'.commSq.LiftStruct) ⟨l ≫ d,rfl,v⟩)
  refine ⟨⟨k ≫ l⟩,Scheme.pt.ext ?_,Scheme.pt.ext ?_⟩
  · exact (Category.assoc ..).trans ((congrArg (k ≫ ·) hl).trans kc)
  · change (k ≫ l) ≫ d = k ≫ l
    rw [Category.assoc,← cmp,← Category.assoc,ks]

end Traits

section Obstruction

open CategoryTheory.Limits KltTopology Positive.PathGeneration
open OAI.NumberTheory.Transcendence.Geo
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} {i : I ⟶ X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X} {period : π.An s₀ → Set (Fil V)}

/-- The obstruction on the base only. There is no quantification over
resolutions, fundamental groups, germs, periods, or lifts of valuations.
The cyclic action is free on complex points over the specified open. -/
def PrimeObstruction (i : I ⟶ X) (π : X ⟶ Sp ℂ) (x : π.An s₀) (n : ℕ) : Prop :=
  ∃ (N : Scheme.{0}) (r : N ⟶ X) (D : End N) (t : r.An x.val),
    AlgebraicGeometry.IsIntegral N ∧ nnNormal N ∧ IsFinite r ∧ Etale (pullback.snd r i) ∧
    D ≫ r = r ∧ orderOf D = n ∧
    (∀ y : (r ≫ π).An s₀, (r.pt y.val).support ∈ range i → D.pt y.val ≠ y.val) ∧
    D.pt t.val = t.val ∧ ¬ _root_.IsReduced (BranchRing r t.val.support) ∧
    ¬ InvariantTrait i r D t.val

variable [LocallyOfFiniteType π]

/-- A fixed point of the descended action cannot be a reduced point of the
scheme fibre. This assertion uses no freeness hypothesis away from the open. -/
private theorem ramified_fixed {A : Scheme.{0}} (hp : P.Resolves i π p) (hd : DenseRange i)
    [IsProper p] (e : A ⟶ P.Y) [IsFinite e] [Etale e] [IsFinite (e ≫ p).fromNormalization]
    (a b : (e ≫ P.π).An s₀) (hab : a.val ≠ b.val) (he : e.pt a.val = e.pt b.val)
    (ht : (e ≫ p).toNormalization.pt a.val = (e ≫ p).toNormalization.pt b.val) :
    ¬ _root_.IsReduced (BranchRing (e ≫ p).fromNormalization
      ((e ≫ p).toNormalization.pt a.val).support) := by
  intro red
  let g := e ≫ p
  let r := g.fromNormalization
  let t := g.toNormalization.pt a.val
  obtain ⟨O,ho,hu⟩ := unramified_open r t.support (unramified_stalk π r t.support red)
  obtain ⟨q,hq⟩ := (Scheme.pt.mem_range_pt_iff O.ι t).mpr ⟨⟨_,ho⟩,rfl⟩
  obtain ⟨W,hW,hw,hi⟩ := injective_near r O q
  rw [hq] at hw
  let f := e.an (π' := P.π) (s := s₀) rfl
  let u : (e ≫ P.π).An s₀ → g.normalization.pt ℂ := fun y ↦ g.toNormalization.pt y.val
  have comp (y) : r.pt (u y) = p.pt (f y).val := by
    change g.fromNormalization.pt (g.toNormalization.pt y.val) = _
    rw [← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]; rfl
  have good (y z : (e ≫ P.π).An s₀) (hy : f y ∈ p.an hp.over ⁻¹' locus i π s₀)
      (eq : u y = u z) : y = z :=
    Subtype.ext (normalization_generic hp e (z := y.val) (z' := z.val) hy eq)
  have := IsQuasiProjective.isSeparated P.π
  have hcon : Continuous u := g.toNormalization.continuous_pt.comp continuous_subtype_val
  have dense := (analytic_resolution hp s₀ hd).2.2.2.2.2
  have hb : u b ∈ W := (show u a = u b from ht) ▸ (show u a ∈ W from hw)
  have ha : u a ∈ W := hw
  exact hab (congrArg Subtype.val (separate_on_branch (p := fun y : P.π.An s₀ ↦ p.pt y.val)
    dense (e.isOpenMap_an rfl) hcon comp good hW hi ha hb (Subtype.ext he)))

/-- For each prime factor, descend the actual deck transformation to the
finite relative normalization. The connected path collapses there, while
the equivariant valuative criterion excludes even a reparametrized trait
through its image coming generically from the open. -/
theorem prime_obstruction (hp : P.Resolves i π p) (hd : DenseRange i)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x}))
    (n : ℕ) (hn : n.Prime) (div : n ∣ Nat.card (mon h
      (⟨Subtype.val,continuous_subtype_val⟩ : C(↥(p.an hp.over ⁻¹' {x}),P.π.An s₀)) a).range) :
    PrimeObstruction i π x n := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  let Y : SchFT ℂ := ⟨P.Y,P.π⟩
  let S := p.an hp.over ⁻¹' {x}
  have constF (u v : S) : period (p.an hp.over u.val) = period (p.an hp.over v.val) :=
    congrArg period ((show p.an hp.over u.val = x from u.property).trans
      (show p.an hp.over v.val = x from v.property).symm)
  obtain ⟨A,e,d,z,w,hf,he,hconn,de,dord,free,path,dz⟩ := prime_detector (Y := Y)
    (F := period ∘ p.an hp.over) h S a constF n hn div
  let g := e.hom ≫ p
  have ge : g ≫ π = A.π := by unfold g; rw [Category.assoc,hp.over]; exact e.over
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : AlgebraicGeometry.IsIntegral A.X := (g ≫ π).isIntegral_of_smooth
  have norm := normal_of_proper_smooth π g
  have : IrreducibleSpace g.normalization := g.toNormalization.surjective.irreducibleSpace
    g.toNormalization.continuous
  have (y : g.normalization) : _root_.IsReduced (g.normalization.presheaf.stalk y) := by
    have : IsDomain (g.normalization.presheaf.stalk y) := (norm y).1
    infer_instance
  have := isReduced_of_isReduced_stalk g.normalization
  have integ := isIntegral_of_irreducibleSpace_of_isReduced g.normalization
  have fin : IsFinite g.fromNormalization := Positive.Whole.nf_fromNormalization g π
  let r := g.fromNormalization
  let u := g.toNormalization
  have sq := (IsPullback.of_hasPullback e.hom P.j).paste_vert hp.isPullback
  have : IsFinite (pullback.snd g i) := by unfold g; rw [← sq.isoPullback_inv_snd]; infer_instance
  have : Etale (pullback.snd g i) := by unfold g; rw [← sq.isoPullback_inv_snd]; infer_instance
  have et : Etale (pullback.snd r i) := by
    unfold r
    rwa [← MorphismProperty.cancel_left_of_respectsIso (P := @Etale) (g.normalizationPullback i),
      g.normalizationPullback_snd, ← MorphismProperty.cancel_left_of_respectsIso (P := @Etale)
        (pullback.snd g i).toNormalization, Scheme.Hom.toNormalization_fromNormalization]
  let : Fact n.Prime := ⟨hn⟩
  obtain ⟨D,comm,base,pow⟩ := descend_power g d (by unfold g; rw [← Category.assoc,de]) n
    (orderOf_eq_prime_iff.mp dord).1
  have fixed (y : A.ratPt) : D.pt (u.pt y.val) = u.pt (d.pt y.val) := by
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp]; exact congrArg (fun l ↦ Scheme.Hom.pt l y.val) comm
  have away (y : A.ratPt) (hy : (g.pt y.val).support ∈ range i) : D.pt (u.pt y.val) ≠ u.pt y.val := by
    intro eq
    apply free y
    apply Eq.symm
    exact normalization_generic hp e.hom hy (eq.symm.trans (fixed y))
  have ord : orderOf D = n := by
    refine orderOf_eq_prime_iff.mpr ⟨pow,?_⟩
    intro idD
    have dense := (analytic_resolution hp s₀ hd).2.2.2.2.2
    obtain ⟨_,hy,y,_,rfl⟩ := dense.inter_nhds_nonempty
      ((e.hom.isOpenMap_an (s := s₀) e.over).image_mem_nhds (univ_mem (α := A.ratPt) (f := 𝓝 z.val)))
    apply away y hy
    rw [idD,End.one_def]; exact Scheme.pt.ext (Category.comp_id _)
  have fibre (y : ↥(e.pt ⁻¹' S)) : (u ≫ r).pt y.val.val = x.val := by
    change (g.toNormalization ≫ g.fromNormalization).pt _ = _
    rw [g.toNormalization_fromNormalization]
    exact congrArg Subtype.val (show p.an hp.over (e.pt y.val) = x from y.property)
  have eq := same_branch x u r (fun y : ↥(e.pt ⁻¹' S) ↦ y.val.val)
    (continuous_subtype_val.comp continuous_subtype_val) fibre path
  let t : r.An x.val := ⟨u.pt z.val.val,fibre z⟩
  refine ⟨g.normalization,r,D,t,integ,norm,fin,et,base,ord,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨b,hb⟩ := lift_normalization g (r.pt y.val) ⟨y.val,rfl⟩
    let c : A.ratPt := ⟨b.val,by rw [← ge,Scheme.pt.pt_comp,b.property]; exact y.property⟩
    have hc : u.pt c.val = y.val := hb
    rw [← hc]
    exact away c (by change (g.pt b.val).support ∈ _; rw [b.property]; exact hy)
  · change D.pt (u.pt z.val.val) = _
    rw [fixed,dz]; exact eq.symm
  · have ez : e.hom.pt z.val.val = e.hom.pt w.val.val := by
      rw [← dz,← Scheme.pt.pt_comp,de]
    let b (y : A.ratPt) : (e.hom ≫ P.π).An s₀ := ⟨y.val,by rw [e.over]; exact y.property⟩
    exact ramified_fixed hp hd e.hom (b z.val) (b w.val)
      (fun hzw ↦ free z.val (dz.trans hzw.symm)) ez eq
  · intro ht
    obtain ⟨b,hb,fix⟩ := fixed_of_trait g d D comm base t.val ht
    have bg : g.pt b = x.val := by
      rw [← g.toNormalization_fromNormalization,Scheme.pt.pt_comp,hb]; exact t.property
    exact free ⟨b,by rw [← ge,Scheme.pt.pt_comp,bg]; exact x.property⟩ fix

/-- At one point and sheet per exceptional fibre, only primes dividing the
index of the germ stabilizer in the flag stabilizer have to be excluded. -/
theorem componentFixed_of_prime_test (hp : P.Resolves i π p) (hd : DenseRange i)
    (hc : ∀ x : π.An s₀, _root_.IsConnected (p.an hp.over ⁻¹' {x}))
    (h : LocalLifts M (period ∘ p.an hp.over))
    (ht : ∀ x ∉ locus i π s₀, ∃ (a : ↥(p.an hp.over ⁻¹' {x}))
      (d : Sheets M (period ∘ p.an hp.over) a.val),
      ∀ n : ℕ, n.Prime → n ∣ (inertia d).index → ¬ PrimeObstruction i π x n) :
    ComponentFixed (⟨p.an hp.over,p.continuous_an hp.over⟩ : C(P.π.An s₀,π.An s₀)) h.covering := by
  apply (componentFixed_iff hp hd hc h).mpr
  intro x hx
  obtain ⟨a,d,good⟩ := ht x hx
  refine ⟨a,?_⟩
  by_contra bad
  obtain ⟨n,hn,div⟩ := Nat.exists_prime_and_dvd bad
  let S := p.an hp.over ⁻¹' {x}
  let f : C(↥S,P.π.An s₀) := ⟨Subtype.val,continuous_subtype_val⟩
  have constF (u v : S) : period (p.an hp.over u.val) = period (p.an hp.over v.val) :=
    congrArg period ((show p.an hp.over u.val = x from u.property).trans
      (show p.an hp.over v.val = x from v.property).symm)
  exact good n hn (div.trans (order_dvd h f constF a d)) (prime_obstruction hp hd h x a n hn div)

/-- A test independent of the period and the resolution: exclude the specified
finite normal covers of the base at exceptional points. -/
theorem componentFixed_of_no_prime_obstruction (hp : P.Resolves i π p) (hd : DenseRange i)
    (hc : ∀ x : π.An s₀, _root_.IsConnected (p.an hp.over ⁻¹' {x}))
    (h : LocalLifts M (period ∘ p.an hp.over))
    (ht : ∀ x ∉ locus i π s₀, ∀ n : ℕ, n.Prime → ¬ PrimeObstruction i π x n) :
    ComponentFixed (⟨p.an hp.over,p.continuous_an hp.over⟩ : C(P.π.An s₀,π.An s₀)) h.covering := by
  apply componentFixed_of_prime_test hp hd hc h
  intro x hx
  obtain ⟨y,hy⟩ := (hc x).nonempty
  obtain ⟨j,hj,_⟩ := h.patch y univ_mem
  exact ⟨⟨y,hy⟩,⟨sectionAt _ _ j 1 ⟨y,hj⟩,rfl⟩,fun n hn _ ↦ ht x hx n hn⟩

end Obstruction

section Application
open Positive.ResolutionArrows Positive.Active Positive.PathGeneration Bridge434.Cech
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {period : J.obj.ratPt → Set (Fil V)}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}

/-- On an affine normal reduced atlas the slice theorem supplies removal
and connected fibres. The remaining comparison test is on the base alone. -/
theorem representatives_of_no_prime_obstruction [IsAffine R.U] (h : Original J period)
    (hd : DenseRange i) (hp : P.Resolves i J.reduced.obj.π p)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
    (hn : ∀ y : J.reduced.obj.X, IsDomain (J.reduced.obj.X.Os y) ∧
      IsIntegrallyClosed (J.reduced.obj.X.Os y))
    (ht : ∀ x ∉ locus i J.reduced.obj.π s₀, ∀ n : ℕ, n.Prime →
      ¬ PrimeObstruction i J.reduced.obj.π x n) : ∃ L, Represents (J := J) M period L := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : LocallyOfFinitePresentation J.reduced.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have hi : Smooth (i ≫ J.reduced.obj.π) := by rw [← P.over]; infer_instance
  obtain ⟨_,_,he,hr⟩ := SliceEvaluation.removal J.reduced hi hd hn
  have hc := resolution_connected hp hd he.embed.continuous hr
  have hfix := componentFixed_of_no_prime_obstruction hp hd hc hl ht
  exact representatives h (atlasLifts_of_componentFixed hp hd hc h.reduction.finite hl hfix)
    (tests_of_removable he (analytic_resolution hp s₀ hd).2.1 hr)

end Application

#print axioms finite_isotropy
#print axioms subquotient
#print axioms order_dvd
#print axioms finite_mon
#print axioms exists_finite_cover
#print axioms kernelFixes_of_order_one
#print axioms componentFixed_iff
#print axioms componentFixed_of_coprime
#print axioms finite_detector
#print axioms etale_detector
#print axioms resolution_etale_detector
#print axioms componentFixed_of_etale_components
#print axioms normal_of_proper_smooth
#print axioms normalization_properties
#print axioms unramified_stalk
#print axioms reduced_of_unramified_stalk
#print axioms sheet_of_injective_branch
#print axioms exists_bad_normalization
#print axioms componentFixed_of_normalization
#print axioms atlasLifts_of_normalization
#print axioms prime_detector
#print axioms descend_power
#print axioms unique_generic
#print axioms fixed_of_trait
#print axioms prime_obstruction
#print axioms componentFixed_of_prime_test
#print axioms componentFixed_of_no_prime_obstruction
#print axioms representatives_of_no_prime_obstruction

end Positive.TheoremSix.KltGerm

end
