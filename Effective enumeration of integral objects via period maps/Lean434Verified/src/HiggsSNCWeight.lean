import HiggsPolydiscGrowth
import DengLogFrame

/-! # §4.3. Removal and the zero-weight module in a single-valued marking

The branch of the logarithm is only used to measure vectors. We first remove
all coordinate hyperplanes simultaneously and glue the resulting vector germs.
Then we descend a marking, not a branch, and identify the actual punctured
stalk by restriction of holomorphic coefficients. On a resolved sheet the
boundary used for growth is the full reduced one; absence of the selected
components is used only for the topological descent of the marking.
-/
noncomputable section
open Filter Topology Metric Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter
namespace PolyDisc
variable {n : ℕ} {A : Finset (Fin n)} {ρ : ℝ} {x : Cn n}

/-- No puncture in the tangential directions, even at their origin. -/
def offAxes (A : Finset (Fin n)) : Set (Cn n) := {t | (∏ i ∈ A, t i) ≠ 0}

theorem offAxes_neBot (A : Finset (Fin n)) (x : Cn n) : (𝓝[offAxes A] x).NeBot := by
  apply frequently_iff_neBot.mp
  exact (Deng.regular_product (s := A) (q := fun i (z : Cn n) ↦ z i)
    (fun i _ ↦ Deng.regular_coordinate x i)).2

theorem eventually_sncBox (A : Finset (Fin n)) (hx : x ∈ interiorBox n ρ) :
    ∀ᶠ t in 𝓝[offAxes A] x, t ∈ sncBox A ρ := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (open_interiorBox.mem_nhds hx),
    self_mem_nhdsWithin] with t ht hn i
  exact ⟨ht i, Finset.prod_ne_zero_iff.mp hn i⟩

theorem sncBox_pathConnected (A : Finset (Fin n)) (hρ : 0 < ρ) :
    PathConnectedSpace (sncBox A ρ) := by
  have he : logProjection A '' logBox A ρ = sncBox A ρ := by
    ext t
    exact ⟨by rintro ⟨z,hz,rfl⟩; exact logProjection_mem hρ hz,
      fun ht ↦ ⟨_,logBranch_mem ht,logProjection_branch ht⟩⟩
  apply isPathConnected_iff_pathConnectedSpace.mp
  rw [← he]
  exact ((logBox_convex A).isPathConnected
    ⟨_,logCenter_mem A (half_pos hρ) (half_lt_self hρ)⟩).image'
      (fun z _ ↦ (logProjection_analytic A z).continuousAt.continuousWithinAt)

end PolyDisc

namespace Higgs.Plucker
open PolyDisc
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {n : ℕ} {A : Finset (Fin n)} {ρ : ℝ} {x : Cn n}
  {q : Cn n → Flag M} {v : Cn n → V}

/-- At any face, including a crossing, one product radius suffices. The
extension is a vector germ on the entire ambient space, not a family of
one-variable extensions. No regularity of the branch itself is needed. -/
theorem slow_snc_iff_analyticAt (hq : ∀ z ∈ logBox A ρ, HAt q z) (hρ : 0 < ρ)
    (hx : x ∈ interiorBox n ρ) (hv : ∀ᶠ t in 𝓝[offAxes A] x, AnalyticAt ℂ v t) :
    Deng.Slow (𝓝[offAxes A] x) (fun t ↦ ∏ i ∈ A, ‖t i‖)
      (fun t ↦ hodgeNorm (q (logBranch A t)) (v t)) ↔
    ∃ g, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[offAxes A] x] v := by
  let := FiniteDimensional.complete ℂ V
  obtain ⟨s,hxs,hsρ⟩ := exists_between ((pi_norm_lt_iff hρ).mpr hx)
  have hs := (norm_nonneg x).trans_lt hxs
  have ht := eventually_sncBox A (show x ∈ interiorBox n s from (pi_norm_lt_iff hs).mp hxs)
  have hb : ∀ᶠ t in 𝓝[offAxes A] x, t ∈ sncSubbox A s :=
    ht.mono fun _ h i ↦ ⟨(h i).1.le,(h i).2⟩
  refine (slow_snc_hodgeNorm_iff hq hs hsρ (p := fun t ↦ t) hb v).trans ?_
  constructor
  · intro h
    obtain ⟨C,_,hC⟩ := h (1/2) (by norm_num)
    apply Deng.removable_snc_of_rpow (s := A) hv (C := C) (ε := 1/2) (by norm_num)
    simp only [norm_prod]
    exact hC
  · rintro ⟨g,hg,he⟩
    have hr (i : ↥A) : ∀ᶠ t in 𝓝[offAxes A] x, 0 < ‖t i.val‖ ∧ ‖t i.val‖ ≤ s :=
      hb.mono fun _ h ↦ ⟨norm_pos_iff.mpr ((h i.val).2 i.property),(h i.val).1⟩
    have eq (t : Cn n) : ∏ i ∈ A, ‖t i‖ = ∏ i : ↥A, ‖t i.val‖ :=
      Finset.prod_subtype A (fun _ ↦ Iff.rfl) (fun i ↦ ‖t i‖)
    simp only [eq]
    refine Deng.Slow.of_log_prod_bound (r := fun (i : ↥A) (t : Cn n) ↦ ‖t i.val‖)
      (R := fun _ ↦ s) (fun _ ↦ 0) hr (A := ‖g x‖ + 1) (by positivity) ?_
    filter_upwards [he,mem_nhdsWithin_of_mem_nhds
      (hg.continuousAt.tendsto.norm.eventually_lt_const (lt_add_one _))] with t ht' hb'
    simpa [← ht'] using hb'.le

omit [FiniteDimensional ℂ V] in
private theorem same_value_offAxes {g f : Cn n → V} (hg : AnalyticAt ℂ g x)
    (hf : AnalyticAt ℂ f x) (he : g =ᶠ[𝓝[offAxes A] x] f) : g x = f x := by
  let := offAxes_neBot A x
  exact tendsto_nhds_unique_of_eventuallyEq
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he

/-- Global removal on a mixed polydisc. Growth is required only at boundary
points. Values outside the box are irrelevant, so uniqueness is `EqOn`. -/
theorem slow_snc_iff_extension (hq : ∀ z ∈ logBox A ρ, HAt q z) (hρ : 0 < ρ)
    (hv : AnalyticOnNhd ℂ v (sncBox A ρ)) :
    (∀ x ∈ interiorBox n ρ, (∏ i ∈ A, x i) = 0 →
      Deng.Slow (𝓝[offAxes A] x) (fun t ↦ ∏ i ∈ A, ‖t i‖)
        (fun t ↦ hodgeNorm (q (logBranch A t)) (v t))) ↔
    ∃ g, AnalyticOnNhd ℂ g (interiorBox n ρ) ∧ Set.EqOn g v (sncBox A ρ) ∧
      ∀ f, AnalyticOnNhd ℂ f (interiorBox n ρ) → Set.EqOn f v (sncBox A ρ) →
        Set.EqOn f g (interiorBox n ρ) := by
  classical
  let := FiniteDimensional.complete ℂ V
  have hreg (x) (hx : x ∈ interiorBox n ρ) := (eventually_sncBox A hx).mono fun t ht ↦ hv t ht
  constructor
  · intro h
    have H (x : Cn n) : ∃ g, x ∈ interiorBox n ρ →
        AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[offAxes A] x] v := by
      by_cases hx : x ∈ interiorBox n ρ
      · by_cases hz : (∏ i ∈ A, x i) = 0
        · obtain ⟨g,hg⟩ := (slow_snc_iff_analyticAt hq hρ hx (hreg x hx)).mp (h x hx hz)
          exact ⟨g,fun _ ↦ hg⟩
        · exact ⟨v,fun _ ↦ ⟨hv x (fun i ↦ ⟨hx i,Finset.prod_ne_zero_iff.mp hz i⟩),.rfl⟩⟩
      · exact ⟨v,fun hx' ↦ (hx hx').elim⟩
    choose g hg using H
    refine ⟨fun x ↦ g x x,?_,?_,?_⟩
    · intro x hx
      obtain ⟨ha,he⟩ := hg x hx
      apply ha.congr
      filter_upwards [open_interiorBox.mem_nhds hx,ha.eventually_analyticAt,
        eventually_nhds_nhdsWithin.mpr he] with t ht hat het
      exact same_value_offAxes hat (hg t ht).1 ((show g x =ᶠ[𝓝[offAxes A] t] v from het).trans
        (hg t ht).2.symm)
    · intro x hx
      have he := (hg x (fun i ↦ (hx i).1)).2
      exact he.eq_of_nhdsWithin (Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hx i).2 hi)
    · intro f hf he x hx
      exact same_value_offAxes (hf _ hx) (hg x hx).1
        ((show f =ᶠ[𝓝[offAxes A] x] v from (eventually_sncBox A hx).mono fun _ ht ↦ he ht).trans
          (hg x hx).2.symm)
  · rintro ⟨g,hg,he,_⟩ x hx _
    exact (slow_snc_iff_analyticAt hq hρ hx (hreg x hx)).mpr
      ⟨g,hg x hx,(eventually_sncBox A hx).mono fun _ ht ↦ he ht⟩

end Higgs.Plucker

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection LogPullback

namespace Deng
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt} {k : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {m : OffOn D U → Cn k →ₗ[ℂ] E}

/-- The standard columns in one fixed marking, not an orthonormal moving frame. -/
def flatColumn (i : Fin k) (_ : OffOn D U) : Cn k := Pi.single i 1

theorem flat_weightMap_apply (hw : ∀ i, WeightNear m y (flatColumn i)) (u : Fin k → HolOs y) :
    (weightMap hw u).val = (↑(fun p : OffOn D U ↦ fun i ↦ (u i).rep p.val.val) :
      Germ (punctOn D y U) (Cn k)) := by
  rw [weightMap_apply]
  apply Germ.coe_eq.mpr
  filter_upwards with p
  ext j
  simp [flatColumn,Finset.sum_apply,Pi.single_apply]

/-- The linear equivalence is the actual restriction map on representatives. -/
def flatWeightEquiv (hw : ∀ i, WeightNear m y (flatColumn i))
    (hb : Function.Bijective (weightMap hw)) :
    (Fin k → HolOs y) ≃ₗ[HolOs y] weightStalk m y := LinearEquiv.ofBijective _ hb

theorem flatWeightEquiv_apply (hw : ∀ i, WeightNear m y (flatColumn i))
    (hb : Function.Bijective (weightMap hw)) (u : Fin k → HolOs y) :
    (flatWeightEquiv hw hb u).val = (↑(fun p : OffOn D U ↦ fun i ↦ (u i).rep p.val.val) :
      Germ (punctOn D y U) (Cn k)) := flat_weightMap_apply hw u

/-- No punctured holomorphy hypothesis on `s` is needed in this equivalence. -/
theorem weightNear_iff_unique_flat (hw : ∀ i, WeightNear m y (flatColumn i))
    (hb : Function.Bijective (weightMap hw)) (s : OffOn D U → Cn k) :
    WeightNear m y s ↔ ∃! u : Fin k → HolOs y,
      ∀ᶠ p in punctOn D y U, (fun i ↦ (u i).rep p.val.val) = s p := by
  have eq (u : Fin k → HolOs y) : (weightMap hw u).val = ↑s ↔
      ∀ᶠ p in punctOn D y U, (fun i ↦ (u i).rep p.val.val) = s p := by
    rw [flat_weightMap_apply, Germ.coe_eq]
    rfl
  rw [← mem_weightStalk_iff]
  constructor
  · intro hs
    obtain ⟨u,hu⟩ := hb.2 ⟨_,hs⟩
    have hu' : (weightMap hw u).val = ↑s := congrArg Subtype.val hu
    exact ⟨u,(eq u).mp hu',fun v hv ↦ hb.1 (Subtype.ext (((eq v).mpr hv).trans hu'.symm))⟩
  · rintro ⟨u,hu,_⟩
    exact (eq u).mpr hu ▸ (weightMap hw u).property

/-- On **every** smaller open, zero weight is exactly the image of restriction
of holomorphic sections. The coefficients are functions on `W` itself, not
representatives modulo a filter. This also handles disconnected and empty `W`. -/
theorem zeroWeight_iff_unique_flat_on (hD : SNC Y.π D) (hU : IsOpen U)
    (hw : ∀ i, ZeroWeight m (flatColumn i))
    (hb : ∀ y, ∀ hy : y ∈ U, Function.Bijective (weightMap (fun i ↦ (hw i).near (hU.mem_nhds hy))))
    {W : Set Y.ratPt} (hW : IsOpen W) (j : W ⊆ U) (s : OffOn D W → Cn k) :
    ZeroWeight (restrictMetric j m) s ↔
      ∃! g : W → Cn k, (∀ x, HolAt g x) ∧ g ∘ OffOn.base = s := by
  let w (x : W) (i : Fin k) := (hw i).near (hU.mem_nhds (j x.property))
  let wr (x : W) (i : Fin k) : WeightNear (restrictMetric j m) x.val (flatColumn i) :=
    (w x i).restrict (hW.mem_nhds x.property) j
  constructor
  · intro hs
    have H (x : W) : ∃! u : Fin k → HolOs x.val,
        ∀ᶠ p in punctOn D x.val W, (fun i ↦ (u i).rep p.val.val) = s p := by
      let e := (flatWeightEquiv (w x) (hb _ (j x.property))).trans
        (weightRestrictEquiv m (hW.mem_nhds x.property) j)
      have he : ⇑(weightMap (wr x)) = ⇑e := funext fun u ↦
        (weightRestrictEquiv_weightMap (hW.mem_nhds x.property) j (w x) u).symm
      exact (weightNear_iff_unique_flat (wr x) (by rw [he]; exact e.bijective) s).mp
        (hs.near (hW.mem_nhds x.property))
    choose u hu using fun x ↦ (H x).exists
    let F (x : W) (y : Y.ratPt) : Cn k := fun i ↦ (u x i).rep y
    let g (x : W) := F x x.val
    have hg (x : W) : HolAt g x := by
      have hf : HolAt (F x) x.val := regAt_pi.mpr fun i ↦ (u x i).holAt_rep
      have he : ∀ᶠ y in 𝓝 x.val, ∀ᶠ p in punctOn D y W, F x p.val.val = s p := by
        have h : ∀ᶠ p in punctOn D x.val W, F x p.val.val = s p := hu x
        simp only [punctOn,punct,comap_comap,away,eventually_comap] at h ⊢
        exact eventually_nhds_nhdsWithin.mpr h
      have ht : HolAt (fun z : W ↦ z.val) x := regAt_subtype_val
      apply (hf.comp ht).congr
      filter_upwards [ht.continuousAt.tendsto.eventually (hf.eventually.and he)] with z hz
      let b (i : Fin k) := holGerm z.val (fun y ↦ F x y i)
      have hr : ∀ᶠ y in 𝓝 z.val, (fun i ↦ (b i).rep y) = F x y := by
        have h (i) : ∀ᶠ y in 𝓝 z.val, (b i).rep y = F x y i :=
          rep_holGerm (regAt_pi.mp hz.1 i)
        exact (eventually_all.mpr h).mono fun _ h' ↦ funext h'
      have eq : b = u z := (H z).unique (by
        filter_upwards [((punct_nhds D z.val).comp (punctOn_val D z.val W)).eventually hr,
          hz.2] with p hp hp' using hp.trans hp') (hu z)
      change F x z.val = fun i ↦ (u z i).rep z.val
      rw [← eq]
      exact hr.self_of_nhds.symm
    have he : g ∘ OffOn.base = s := by
      funext p
      have h := hu (OffOn.base p)
      rw [punctOn,punct,comap_comap,away,eventually_comap,eventually_nhdsWithin_iff] at h
      exact h.self_of_nhds p.val.property p rfl
    exact ⟨g,⟨hg,he⟩,fun f hf ↦ (dense_incl hD.isClosed hD.isCartier hW).equalizer
      (continuous_iff_continuousAt.mpr fun x ↦ (hf.1 x).continuousAt)
      (continuous_iff_continuousAt.mpr fun x ↦ (hg x).continuousAt) (hf.2.trans he.symm)⟩
  · rintro ⟨g,⟨hg,rfl⟩,_⟩
    refine ⟨fun i p ↦ regAt_pi.mp ((hg _).comp (hol_incl p)) i,?_⟩
    intro y hy a
    let m' := restrictMetric j m
    have hr := (punctOn_val D y W).eventually ((punct_val D y).eventually (a.pos hD.isClosed))
    have hs := Slow.combination (V := fun _ : OffOn D W ↦ E)
      (v := fun i p ↦ m' p (flatColumn i p)) (u := fun i p ↦ g (OffOn.base p) i)
      (t := g ⟨y,hy⟩) hr (fun i ↦ (wr ⟨y,hy⟩ i).2.self_of_nhds a)
      (fun i ↦ (regAt_pi.mp (hg _) i).continuousAt.tendsto.comp (punctOn_base D hy))
    apply hs.mono
    filter_upwards with p
    have eq : g (OffOn.base p) = ∑ i, g (OffOn.base p) i • flatColumn i p := by
      ext i
      simp [flatColumn,Finset.sum_apply,Pi.single_apply]
    exact le_of_eq (congrArg norm ((congrArg (m' p) eq).trans (by simp only [map_sum,map_smul])))

/-- Restrict an actual holomorphic section on `W`, not a germ or a choice
of representatives. Neither the domain nor the map involves the metric. -/
def restrictHolVector (D : Set Y.X) (W : Set Y.ratPt) (k : ℕ)
    (g : {f : W → Cn k // ∀ x, HolAt f x}) : OffOn D W → Cn k := g.val ∘ OffOn.base

private theorem restrictHolVector_unique_iff {W : Set Y.ratPt} (s : OffOn D W → Cn k) :
    (∃! g, restrictHolVector D W k g = s) ↔
      ∃! g : W → Cn k, (∀ x, HolAt g x) ∧ g ∘ OffOn.base = s := by
  constructor
  · rintro ⟨g,he,hu⟩
    exact ⟨g.val,⟨g.property,he⟩,fun f hf ↦ congrArg Subtype.val (hu ⟨f,hf.1⟩ hf.2)⟩
  · rintro ⟨g,⟨hg,he⟩,hu⟩
    exact ⟨⟨g,hg⟩,he,fun f hf ↦ Subtype.ext (hu f.val ⟨f.property,hf⟩)⟩

end Deng

namespace Higgs.Plucker
open Deng PolyDisc
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt}
  {n k : ℕ} {N : Model (Cn k)} {A : Finset (Fin n)} {ρ s : ℝ} {q : Cn n → Flag N}

/-- Pointwise Hilbert coordinates for the *actual* Hodge metric. Only the
norm, not the auxiliary Hilbert identification, enters `WeightNear`. -/
def hodgeMeter (Q : Flag N) : Cn k →ₗ[ℂ] EuclideanSpace ℂ (Fin k) :=
  (exists_hodge_coordinates Q (finrank_fin_fun ℂ)).choose.toLinearMap

@[simp] theorem norm_hodgeMeter (Q : Flag N) (v : Cn k) : ‖hodgeMeter Q v‖ = hodgeNorm Q v :=
  (exists_hodge_coordinates Q (finrank_fin_fun ℂ)).choose_spec v

/-- On a common chart the same columns work for **every** centre, including
faces on which some normal coordinates have become units. The only chart
input is the equation of the divisor, not a growth or extension condition. -/
theorem snc_weight_basis (hD : SNC Y.π D) (hU : IsOpen U)
    (hq : ∀ z ∈ logBox A ρ, HAt q z) (hs : 0 < s) (hsρ : s < ρ)
    (t : OffOn D U → Cn n) (ht : ∀ p, t p ∈ sncSubbox A s)
    (he : ∀ y ∈ U, ∃ a : Equation D y, ∀ p : OffOn D U,
      a.radius p.val.val = ∏ i ∈ A, ‖t p i‖) :
    let m := fun p ↦ hodgeMeter (q (logBranch A (t p)))
    ∃ hw : ∀ i, ZeroWeight m (flatColumn i),
      ∀ y, ∀ hy : y ∈ U, Function.Bijective (weightMap (fun i ↦ (hw i).near (hU.mem_nhds hy))) := by
  intro m
  have cmp (y) (hy : y ∈ U) (b : Equation D y) (v : OffOn D U → Cn k) :
      Slow (punctOn D y U) (fun p ↦ b.radius p.val.val) (fun p ↦ ‖m p (v p)‖) ↔
      Slow (punctOn D y U) (fun p ↦ ∏ i ∈ A, ‖t p i‖) (norm ∘ v) := by
    obtain ⟨a,ha⟩ := he y hy
    rw [Slow.offOn_equation_iff hD.isClosed b a]
    simp only [ha,m,norm_hodgeMeter]
    exact slow_snc_hodgeNorm_iff hq hs hsρ (Eventually.of_forall ht) v
  have hw (i : Fin k) : ZeroWeight m (flatColumn i) := by
    refine ⟨fun _ _ ↦ regAt_const,fun y hy b ↦ (cmp y hy b _).mpr ?_⟩
    have eq (p) : ∏ j ∈ A, ‖t p j‖ = ∏ j : ↥A, ‖t p j.val‖ :=
      Finset.prod_subtype A (fun _ ↦ Iff.rfl) (fun j ↦ ‖t p j‖)
    simp only [eq]
    refine Slow.of_log_prod_bound (r := fun (j : ↥A) p ↦ ‖t p j.val‖)
      (R := fun _ ↦ s) (fun _ ↦ 0) ?_ one_pos ?_
    · exact fun j ↦ Eventually.of_forall fun p ↦
        ⟨norm_pos_iff.mpr ((ht p j.val).2 j.property),(ht p j.val).1⟩
    · exact Eventually.of_forall fun p ↦ by simp [flatColumn,Pi.norm_single]
  refine ⟨hw,fun y hy ↦ ?_⟩
  let w := fun i ↦ (hw i).near (hU.mem_nhds hy)
  change Function.Bijective (weightMap w)
  constructor
  · intro u v h
    have heq := congrArg Subtype.val h
    rw [flat_weightMap_apply,flat_weightMap_apply] at heq
    funext i
    apply punctureHom_injective hD hU hy
    exact Germ.coe_eq.mpr ((Germ.coe_eq.mp heq).mono fun _ hp ↦ congrFun hp i)
  · rintro ⟨_,v,hv,rfl⟩
    have hb (b : Equation D y) : Slow (punctOn D y U) (fun p ↦ b.radius p.val.val) (norm ∘ v) := by
      obtain ⟨a,ha⟩ := he y hy
      rw [Slow.offOn_equation_iff hD.isClosed b a]
      simp only [ha]
      exact (cmp y hy b v).mp (hv.2.self_of_nhds b)
    have H (i : Fin k) := Slow.existsUnique_snc (f := fun p ↦ v p i) hD hU hy
      (hv.1.mono fun _ hp ↦ hp i) (fun b ↦ (hb b).mono
        (Eventually.of_forall fun p ↦ norm_le_pi_norm (v p) i))
    choose u hu using fun i ↦ (H i).exists
    refine ⟨u,Subtype.ext ?_⟩
    rw [flat_weightMap_apply]
    exact Germ.coe_eq.mpr ((eventually_all.mpr hu).mono fun _ hp ↦ funext hp)

end Higgs.Plucker

namespace PolyDisc
open Deng

/-- Shrink in the chart, not just in a filter. The product remains a reduced
local generator at all points of the resulting open, with no recentering. -/
theorem exists_snc_weight_open {Z : SchFT ℂ} {E : Set Z.X} {p : Z.ratPt} {n d : ℕ}
    {ρ : ℝ} (hρ : 0 < ρ) {c : OAI.NumberTheory.Transcendence.Analytic.Chart (Cn (n + d)) Z.ratPt}
    (hc : interiorBox (n + d) ρ ⊆ c.source) (h₀ : c 0 = p) (e : Equation E p)
    {w : Fin n → Z.X.Raw} (he : e.a = ∏ i, w i) (hw : ∀ i, Z.X.RegAt p.val.support (w i))
    (hx : ∀ t ∈ interiorBox (n + d) ρ, ∀ i, (c t).val.eval (w i) = t (i.castAdd d))
    {W : Set Z.ratPt} (hW : W ∈ 𝓝 p) :
    ∃ s : ℝ, 0 < s ∧ s < ρ ∧
      let U := c '' interiorBox (n + d) s
      IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
      (∀ y ∈ U, c (c.symm y) = y ∧ c.symm y ∈ interiorBox (n + d) s) ∧
      ∀ y ∈ U, ∃ a : Equation E y, ∀ z ∈ U,
        a.radius z = ∏ i ∈ normalAxes n d, ‖c.symm z i‖ := by
  let f (z : Z.ratPt) (i : Fin n) := z.val.eval (w i)
  have hf : HolAt f p := regAt_pi.mpr fun i ↦ (hw i).holAt_eval.comp regAt_subtype_val
  have hsrc : (0 : Cn (n + d)) ∈ c.source := hc (fun i ↦ by simpa using hρ)
  have hn : c ⁻¹' (W ∩ e.logLocus f) ∈ 𝓝 0 :=
    (c.regAt hsrc).continuousAt.tendsto (by rw [h₀]; exact inter_mem hW (e.logLocus_mem hf))
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨s,hs,h⟩ := exists_between (lt_min hρ hε)
  have hsρ := h.trans_le (min_le_left _ _)
  have hi : interiorBox (n + d) s ⊆ interiorBox (n + d) ρ := fun _ ht i ↦ (ht i).trans hsρ
  let U := c '' interiorBox (n + d) s
  have hu : U ⊆ W ∩ e.logLocus f := by
    rintro _ ⟨t,ht,rfl⟩
    exact hε' (mem_ball_zero_iff.mpr (((pi_norm_lt_iff hs).mpr ht).trans
      (h.trans_le (min_le_right _ _))))
  have hinv (y) (hy : y ∈ U) : c (c.symm y) = y ∧ c.symm y ∈ interiorBox (n + d) s := by
    obtain ⟨t,ht,rfl⟩ := hy
    rw [c.left_inv (hc (hi ht))]
    exact ⟨rfl,ht⟩
  refine ⟨s,hs,hsρ,?_,⟨0,(fun i ↦ by simpa using hs),h₀⟩,fun _ hy ↦ (hu hy).1,hinv,?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro y hy
    have hyt : y ∈ c.target := by obtain ⟨t,ht,rfl⟩ := hy; exact c.map_source (hc (hi ht))
    filter_upwards [c.open_target.mem_nhds hyt,(c.symm_regAt hyt).continuousAt.tendsto
      (open_interiorBox.mem_nhds (hinv y hy).2)] with z hz hz'
    exact ⟨c.symm z,hz',c.right_inv hz⟩
  · intro y hy
    obtain ⟨a,ha⟩ := (hu hy).2.2
    refine ⟨a,fun z hz ↦ ?_⟩
    have hval (i) : z.val.eval (w i) = c.symm z (i.castAdd d) :=
      (congrArg (fun z : Z.ratPt ↦ z.val.eval (w i)) (hinv z hz).1.symm).trans
        (hx _ (hi (hinv z hz).2) i)
    change ‖z.val.eval a.a‖ = _
    rw [ha,he,map_prod,norm_prod,prod_normalAxes]
    exact Finset.prod_congr rfl fun i _ ↦ congrArg norm (hval i)

end PolyDisc

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate PolyDisc
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
    {n : ℕ} {A : Finset (Fin n)} {ρ : ℝ} {φ : Cn n → P.O.ratPt}

/-- Equality of the two markings on the *whole* cover follows from one
base value. The branch flag downstairs is horizontal even on the logarithm's
cut, by comparison with the continuous marking rather than by composition. -/
theorem snc_marking_descent (hp : HolOn φ (sncBox A ρ)) (hρ : 0 < ρ)
    {z₀ : Cn n} (hz₀ : z₀ ∈ logBox A ρ) {u : r.V}
    {σ τ : Cn n → r.V} {q : Cn n → Flag (r.markedModel h a u)}
    (hσ : ContinuousOn σ (logBox A ρ))
    (hc : ∀ z ∈ logBox A ρ, r.v (σ z) = φ (logProjection A z) ∧
      (q z).fil = r.markedFil h a (σ z))
    (hτ : ContinuousOn τ (sncBox A ρ)) (he : Set.EqOn (r.v ∘ τ) φ (sncBox A ρ))
    (h₀ : σ z₀ = τ (logProjection A z₀)) :
    Set.EqOn σ (τ ∘ logProjection A) (logBox A ρ) ∧
    ∀ t ∈ sncBox A ρ, (q (logBranch A t)).fil = r.markedFil h a (τ t) ∧
      HAt (q ∘ logBranch A) t := by
  let T := logBox A ρ
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp (logBox_convex A).isPreconnected
  have ht := hτ.comp (show ContinuousOn (logProjection A) T from
    fun z _ ↦ (logProjection_analytic A z).continuousAt.continuousWithinAt)
    (fun _ hz ↦ logProjection_mem hρ hz)
  have el : T.domRestrict σ = T.domRestrict (τ ∘ logProjection A) := r.hv.eq_of_comp_eq
    (continuousOn_iff_continuous_domRestrict.mp hσ)
    (continuousOn_iff_continuous_domRestrict.mp ht)
    (funext fun z ↦ (hc _ z.property).1.trans (he (logProjection_mem hρ z.property)).symm)
    ⟨z₀,hz₀⟩ h₀
  have eq : Set.EqOn σ (τ ∘ logProjection A) T := fun z hz ↦ congrFun el ⟨z,hz⟩
  have hf (t) (ht : t ∈ sncBox A ρ) : (q (logBranch A t)).fil = r.markedFil h a (τ t) := by
    rw [(hc _ (logBranch_mem ht)).2,eq (logBranch_mem ht),Function.comp_apply,logProjection_branch ht]
  refine ⟨eq,fun t ht ↦ ⟨hf t ht,?_⟩⟩
  have ho := sncBox_open A (ρ := ρ)
  have hd : HolAt (r.v ∘ τ) t := (hp ht).congr ((ho.eventually_mem ht).mono fun _ hw ↦ (he hw).symm)
  exact (r.marked_horizontal_plot h a (ho.continuousOn_iff.mp hτ ht) hd).congr
    ((ho.eventually_mem ht).mono fun w hw ↦ (hf w hw).symm)

/-- For a prescribed frame, fixation by the actual fundamental group of the
mixed punctured box suffices. The conclusion compares a single-valued vector
in this marking with a holomorphic extension on the whole box. -/
theorem exists_snc_extension_of_fixed (hp : HolOn φ (sncBox A ρ)) (hρ : 0 < ρ)
    {z₀ : Cn n} (hz₀ : z₀ ∈ logBox A ρ) (u : r.v ⁻¹' {φ (logProjection A z₀)})
    (hm : let t₀ : sncBox A ρ := ⟨_,logProjection_mem hρ hz₀⟩
          let d : C(↥(sncBox A ρ),P.O.ratPt) :=
            ⟨_,continuousOn_iff_continuous_domRestrict.mp hp.continuousOn⟩
          ∀ γ : FundamentalGroup (sncBox A ρ) t₀,
            r.hv.monodromy (FundamentalGroup.map d t₀ γ).toPath u = u) :
    ∃ (τ : Cn n → r.V) (Q : Cn n → Flag (r.markedModel h a u.val)),
      ContinuousOn τ (sncBox A ρ) ∧ τ (logProjection A z₀) = u.val ∧
      Set.EqOn (r.v ∘ τ) φ (sncBox A ρ) ∧
      (∀ t ∈ sncBox A ρ, (Q t).fil = r.markedFil h a (τ t) ∧ HAt Q t) ∧
      ∀ v : Cn n → B, AnalyticOnNhd ℂ v (sncBox A ρ) →
        ((∀ x ∈ interiorBox n ρ, (∏ i ∈ A, x i) = 0 →
          Deng.Slow (𝓝[offAxes A] x) (fun t ↦ ∏ i ∈ A, ‖t i‖) (fun t ↦ hodgeNorm (Q t) (v t))) ↔
        ∃ g, AnalyticOnNhd ℂ g (interiorBox n ρ) ∧ Set.EqOn g v (sncBox A ρ) ∧
          ∀ f, AnalyticOnNhd ℂ f (interiorBox n ρ) → Set.EqOn f v (sncBox A ρ) →
            Set.EqOn f g (interiorBox n ρ)) := by
  let : PathConnectedSpace (sncBox A ρ) := sncBox_pathConnected A hρ
  let : LocallyPathConnectedSpace (sncBox A ρ) := (sncBox_open A).locallyPathConnectedSpace
  let t₀ : sncBox A ρ := ⟨_,logProjection_mem hρ hz₀⟩
  let d : C(↥(sncBox A ρ),P.O.ratPt) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hp.continuousOn⟩
  obtain ⟨l,hl₀,hl⟩ := (fixed_iff_based_lift (t := t₀) r.hv d u).mp hm
  let τ := Function.extend Subtype.val l (fun _ ↦ u.val)
  have eq (t : sncBox A ρ) : τ t.val = l t := Subtype.val_injective.extend_apply _ _ _
  have hτ : ContinuousOn τ (sncBox A ρ) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show (sncBox A ρ).domRestrict τ = ⇑l from funext eq]
    exact l.continuous
  have he : Set.EqOn (r.v ∘ τ) φ (sncBox A ρ) := fun t ht ↦
    (congrArg r.v (eq ⟨t,ht⟩)).trans (hl _)
  have hb : τ (logProjection A z₀) = u.val := (eq t₀).trans hl₀
  obtain ⟨σ,q,hσ,h₀,hq⟩ := r.exists_logBox_marking h a hp hρ hz₀ u
  have hd := r.snc_marking_descent h a (q := q) hp hρ hz₀ hσ
    (fun z hz ↦ ⟨(hq z hz).1,(hq z hz).2.1⟩) hτ he (h₀.trans hb.symm)
  exact ⟨τ,q ∘ logBranch A,hτ,hb,he,hd.2,fun _ hv ↦
    slow_snc_iff_extension (q := q) (fun z hz ↦ (hq z hz).2.2) hρ hv⟩

open Deng
variable {Y U₀ : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U₀ ⟶ P.O} {m₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m₀)
    {p : D.Z.ratPt} (ι : Fin n ≃ Scheme.Hom.active p.val.support D.boundary.J)

/-- Actual resolved sheet, away from the selected divisor but possibly on a
multiple crossing of the full reduced boundary. No marking, metric estimate,
dual basis or removable-extension hypothesis is supplied by the caller.
The same marking and columns work on every subopen of a common polydisc.
`flatWeightEquiv` gives the stalk isomorphism; the last clause is the
corresponding statement on sections, with literal equality off the divisor. -/
theorem exists_resolved_snc_weight (hp : p.val.support ∉ D.boundary.divisor) :
    let E := (Set.range D.w.hom)ᶜ
    let k := finrank ℂ (chartSpace G b F.A F.q F.i₀)
    let a₀ := (finBasis ℂ (chartSpace G b F.A F.q F.i₀)).equivFun.symm.trans
      (identify F.i₀ F.C b r.b)
    ∃ (d : ℕ) (s : ℝ) (_ : 0 < s)
        (c : OAI.NumberTheory.Transcendence.Analytic.Chart (Cn (n + d)) D.Z.ratPt)
        (w : Fin n → D.Z.X.Raw) (ψ : Cn (n + d) → D.C.ratPt)
        (τ : Cn (n + d) → r.V) (u : r.V) (Q : Cn (n + d) → Flag (r.markedModel h a₀ u)),
      let N := normalAxes n d
      let U := c '' interiorBox (n + d) s
      let m := fun x : OffOn E U ↦ hodgeMeter (Q (c.symm x.val.val))
      interiorBox (n + d) s ⊆ c.source ∧ c 0 = p ∧ p ∈ U ∧
      (∀ i, D.Z.X.RegAt p.val.support (w i) ∧
        (D.boundary.J (ι i)).stalk p.val.support = Ideal.span {w i p.val.support}) ∧
      (∀ t ∈ interiorBox (n + d) s, ∀ i, (c t).val.eval (w i) = t (i.castAdd d)) ∧
      (∀ t ∈ interiorBox (n + d) s, (c t).val.support ∉ E ↔ t ∈ sncBox N s) ∧
      HolOn ψ (sncBox N s) ∧ Set.EqOn (D.w.pt ∘ ψ) c (sncBox N s) ∧
      ContinuousOn τ (sncBox N s) ∧ Set.EqOn (r.v ∘ τ) ((D.v ≫ π).pt ∘ ψ) (sncBox N s) ∧
      (∀ t ∈ sncBox N s, (Q t).fil = r.markedFil h a₀ (τ t) ∧ HAt Q t) ∧
      ∃ (ho : IsOpen U) (hw : ∀ i, ZeroWeight m (flatColumn i)),
        (∀ y, ∀ hy : y ∈ U,
          Function.Bijective (weightMap (fun i ↦ (hw i).near (ho.mem_nhds hy))) ∧
          ∀ v : OffOn E U → Cn k, WeightNear m y v ↔ ∃! a : Fin k → HolOs y,
            ∀ᶠ x in punctOn E y U, (fun i ↦ (a i).rep x.val.val) = v x) ∧
        ∀ W : Set D.Z.ratPt, IsOpen W → ∀ jW : W ⊆ U, ∀ v : OffOn E W → Cn k,
          ZeroWeight (restrictMetric jW m) v ↔
            ∃! g, restrictHolVector E W k g = v := by
  intro E k a₀
  have hE : SNC D.Z.π E := by
    unfold E
    rw [← complement_of_square D.square,← D.μ.over]
    exact D.snc
  obtain ⟨W,hW,hmark⟩ := (r.neighbourhood_markings_iff D).mpr hp
  obtain ⟨d,ρ,hρ,c,w,ψ,e,u,σ,q,hc,h₀,he,hw,hx,hoff,hψ,hcψ,hσ,_,hq,_,_,_⟩ :=
    exists_resolved_hodge_growth.{0} r h D ι
  obtain ⟨s,hs,hsρ,ho,hpU,hUW,hi,ha⟩ := exists_snc_weight_open hρ hc h₀ e he
    (fun i ↦ (hw i).1) hx hW
  let N := normalAxes n d
  let U := c '' interiorBox (n + d) s
  let g := (D.v ≫ π).pt ∘ ψ
  have hin : interiorBox (n + d) s ⊆ interiorBox (n + d) ρ := fun _ ht i ↦ (ht i).trans hsρ
  have hsub : sncBox N s ⊆ sncBox N ρ := fun _ ht i ↦ ⟨(ht i).1.trans hsρ,(ht i).2⟩
  have hlog : logBox N s ⊆ logBox N ρ := by
    rw [← preimage_sncBox hs,← preimage_sncBox hρ]
    exact Set.preimage_mono hsub
  have hiff (t) (ht : t ∈ interiorBox (n + d) s) : (c t).val.support ∉ E ↔ t ∈ sncBox N s :=
    (hoff t (hin ht)).trans ⟨fun h i ↦ ⟨ht i,(h i).2⟩,fun h ↦ hsub h⟩
  have hψ' : HolOn ψ (sncBox N s) := fun _ ht ↦ hψ (hsub ht)
  have hg : HolOn g (sncBox N s) := fun _ ht ↦ ((D.v ≫ π).regAt_pt _).comp (hψ' ht)
  have hm : Set.MapsTo ψ (sncBox N s) (D.w.pt ⁻¹' W) := by
    intro t ht
    change D.w.pt (ψ t) ∈ W
    rw [show D.w.pt (ψ t) = c t from hcψ (hsub ht)]
    exact hUW ⟨t,fun i ↦ (ht i).1,rfl⟩
  let z := logCenter N (s / 2)
  have hz : z ∈ logBox N s := logCenter_mem N (half_pos hs) (half_lt_self hs)
  obtain ⟨τ',hτ',hcover,hbase⟩ := hmark _ (hm (logProjection_mem hs hz)) _ (hq z (hlog hz)).1
  let τ := τ' ∘ ψ
  have hτ : ContinuousOn τ (sncBox N s) := hτ'.comp hψ'.continuousOn hm
  have hτg : Set.EqOn (r.v ∘ τ) g (sncBox N s) := fun _ ht ↦ hcover (hm ht)
  have hd := r.snc_marking_descent h a₀ (q := q) hg hs hz (hσ.mono hlog)
    (fun z hz ↦ ⟨(hq z (hlog hz)).1,(hq z (hlog hz)).2.1⟩) hτ hτg hbase.symm
  let t (x : OffOn E U) := c.symm x.val.val
  have hts (x : OffOn E U) : t x ∈ sncSubbox N s := by
    obtain ⟨h₁,h₂⟩ := hi _ x.property
    have h := (hiff _ h₂).mp (by rw [h₁]; exact x.val.property)
    exact fun i ↦ ⟨(h i).1.le,(h i).2⟩
  have hr (y) (hy : y ∈ U) : ∃ a : Equation E y, ∀ x : OffOn E U,
      a.radius x.val.val = ∏ i ∈ N, ‖t x i‖ := by
    obtain ⟨a,ha'⟩ := ha y hy
    exact ⟨a,fun x ↦ ha' _ x.property⟩
  obtain ⟨hv,hb⟩ := snc_weight_basis (q := q) hE ho (fun z hz ↦ (hq z hz).2.2) hs hsρ t hts hr
  exact ⟨d,s,hs,c,w,ψ,τ,u.val,q ∘ logBranch N,hin.trans hc,h₀,hpU,hw,
    (fun t ht ↦ hx t (hin ht)),hiff,hψ',hcψ.mono hsub,hτ,hτg,hd.2,ho,hv,
    (fun y hy ↦ ⟨hb y hy,weightNear_iff_unique_flat _ (hb y hy)⟩),
    fun _ hW' jW v ↦ (zeroWeight_iff_unique_flat_on hE ho hv hb hW' jW v).trans
      (restrictHolVector_unique_iff v).symm⟩

end SelectedFrame.Restriction
end Positive.Active
end

#print axioms Positive.Active.PolyDisc.sncBox_pathConnected
#print axioms Positive.Active.Higgs.Plucker.slow_snc_iff_analyticAt
#print axioms Positive.Active.Higgs.Plucker.slow_snc_iff_extension
#print axioms Positive.Active.Deng.flatWeightEquiv
#print axioms Positive.Active.Deng.flatWeightEquiv_apply
#print axioms Positive.Active.Deng.weightNear_iff_unique_flat
#print axioms Positive.Active.Deng.zeroWeight_iff_unique_flat_on
#print axioms Positive.Active.Deng.restrictHolVector
#print axioms Positive.Active.Higgs.Plucker.norm_hodgeMeter
#print axioms Positive.Active.Higgs.Plucker.snc_weight_basis
#print axioms Positive.Active.PolyDisc.exists_snc_weight_open
#print axioms Positive.Active.SelectedFrame.Restriction.snc_marking_descent
#print axioms Positive.Active.SelectedFrame.Restriction.exists_snc_extension_of_fixed
#print axioms Positive.Active.SelectedFrame.Restriction.exists_resolved_snc_weight
