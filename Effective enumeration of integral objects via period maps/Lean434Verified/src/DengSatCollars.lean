import DengSatSingular

/-! # Polar gluing along individual boundary strata

A section on an irreducible closed subset need not extend to a neighbourhood.
We lift its germs separately; the lifts agree only on the closed subset.
We cut out a nonempty piece of that component with a projective section,
use its zero as a downward pole, and truncate against the metric constructed on the
strictly smaller closed remainder.  All choices that cost a twist are made before
choosing the exponent.  In particular there are no compatibility conditions on the
sections at a crossing. This does not imply that an arbitrary line is nef on a divisor.

* `fixedCollars_iff_strata` and `fixedCollars_iff_snc_sublinear` characterize
  existence of some fixed twist under the interior and growth hypotheses.
* `generated_of_snc_weights` uses the actual scheme-theoretic intersections
  and only their own open-stratum weights, not weights on all subvarieties.
* `collars_of_ample_reserve` and `collars_of_strict_strata` concern the
  prescribed boundary twist and require additional strict positivity.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng.SatSingular
open Higgs.Plucker Kahler
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

section Local
variable {Y : Type} [TopologicalSpace Y] [Plots Y] {L : Frames Y} {φ ψ : Y → ℝ}

/-- Even the pole comparison is only on the trace `F ∩ U`, not on ambient
approaches. Separate the bad part of the trace before cutting off either weight.
The resulting weight is good on an *ambient open neighbourhood*. -/
theorem truncateNear [T2Space Y] [CompactSpace Y] {F U W : Set Y}
    (hF : IsClosed F) (hu : IsOpen U) (hw : IsOpen W) (hcov : F \ U ⊆ W)
    (hφ : ∀ y ∈ U, Good L φ y) (hψ : ∀ y ∈ W, Good L ψ y)
    (hp : ∀ y ∈ F \ U, Tendsto (fun z ↦ φ z - ψ z) (𝓝[F ∩ U] y) atBot) :
    ∃ (O : Set Y) (χ : Y → ℝ), IsOpen O ∧ F ⊆ O ∧ ∀ y ∈ O, Good L χ y := by
  classical
  obtain ⟨V,hV,hi,hc⟩ := normal_exists_closure_subset (hF.sdiff hu) hw hcov
  have hs : F ∩ frontier V ⊆ U ∩ W := fun y hy ↦
    ⟨by by_contra hn; exact hy.2.2 (hV.interior_eq.symm ▸ hi ⟨hy.1,hn⟩), hc hy.2.1⟩
  have hd : ContinuousOn (fun y ↦ φ y - ψ y) (F ∩ frontier V) := fun y hy ↦
    ((hφ y (hs hy).1).diff (hψ y (hs hy).2)).continuousWithinAt
  obtain ⟨b,hb⟩ := (hF.inter isClosed_frontier).isCompact.bddBelow_image hd
  let a := b - 2
  let d := 1 - ramp 1
  let m := fun y ↦ (ψ y + a + ramp (φ y - (ψ y + a))) + d
  let E := {z | z ∈ F ∩ U ∧ a ≤ φ z - ψ z}
  have he : F \ U ⊆ V ∩ (closure E)ᶜ := by
    intro y hy
    refine ⟨hi hy,?_⟩
    have h := eventually_nhdsWithin_iff.mp ((hp y hy).eventually (eventually_lt_atBot a))
    rw [Set.mem_compl_iff,mem_closure_iff_frequently]
    exact fun hf ↦ (hf.and_eventually h).exists.elim fun z hz ↦
      (hz.2 hz.1.1).not_ge hz.1.2
  obtain ⟨R,hR,hri,hrc⟩ := normal_exists_closure_subset (hF.sdiff hu)
    (hV.inter isClosed_closure.isOpen_compl) he
  let χ := fun y ↦ if y ∈ V then (if y ∈ R then ψ y + (a + d) else m y) else φ y
  refine ⟨interior {y | Good L χ y},χ,isOpen_interior,?_,fun _ hy ↦ interior_subset hy⟩
  intro y hy
  apply mem_interior_iff_mem_nhds.mpr
  change ∀ᶠ z in 𝓝 y, Good L χ z
  by_cases h : y ∈ U
  · by_cases hv : y ∈ V
    · have hm : m =ᶠ[𝓝 y] χ := by
        by_cases hr : y ∈ closure R
        · have hlt : φ y - ψ y < a := lt_of_not_ge fun hh ↦
            (hrc hr).2 (subset_closure (show y ∈ E from ⟨⟨hy,h⟩,hh⟩))
          have hn := ((hφ y h).diff (hψ y (hc (subset_closure hv)))).eventually (gt_mem_nhds hlt)
          filter_upwards [hV.mem_nhds hv,hn] with z hz hz'
          simp only [χ,ite_eq_left hz]
          split_ifs
          · have hle : φ z - (ψ z + a) ≤ 0 := by change φ z - ψ z < a at hz'; linarith
            simp only [m,ramp_zero hle]; ring
          · rfl
        · filter_upwards [hV.mem_nhds hv,isClosed_closure.isOpen_compl.mem_nhds hr] with z hz hz'
          simp only [χ,ite_eq_left hz,ite_eq_right (show z ∉ R from fun hh ↦ hz' (subset_closure hh))]
      filter_upwards [hV.mem_nhds hv,hu.mem_nhds h,eventually_eventually_nhds.mpr hm] with z hz hz' hm'
      exact (((hφ z hz').join ((hψ z (hc (subset_closure hz))).shift a)).shift d).congr hm'
    · suffices he : φ =ᶠ[𝓝 y] χ by
        filter_upwards [hu.mem_nhds h,eventually_eventually_nhds.mpr he] with z hz hz'
        exact (hφ z hz).congr hz'
      by_cases hcl : y ∈ closure V
      · have hf : y ∈ frontier V := ⟨hcl,fun hm ↦ hv (interior_subset hm)⟩
        have hlt : a + 1 < φ y - ψ y := by
          have hl : b ≤ φ y - ψ y := hb ⟨y,⟨hy,hf⟩,rfl⟩
          dsimp [a]; linarith
        have hn := ((hφ y h).diff (hψ y (hc hcl))).eventually (lt_mem_nhds hlt)
        have hr : y ∉ closure R := fun h ↦ hv (hrc h).1
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hr,hn] with z hz he
        simp only [χ,ite_eq_right (show z ∉ R from fun hh ↦ hz (subset_closure hh))]
        split_ifs
        · have le : 1 ≤ φ z - (ψ z + a) := by change a + 1 < φ z - ψ z at he; linarith
          simp only [m,d,ramp_top le]; ring
        · rfl
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with z hz
        exact (ite_eq_right (fun h ↦ hz (subset_closure h))).symm
  · have hr : y ∈ F \ U := ⟨hy,h⟩
    have he : (fun z ↦ ψ z + (a+d)) =ᶠ[𝓝 y] χ := by
      filter_upwards [hV.mem_nhds (hi hr),hR.mem_nhds (hri hr)] with z hz hz'
      simp only [χ,ite_eq_left hz,ite_eq_left hz']
    filter_upwards [hw.mem_nhds (hcov hr),eventually_eventually_nhds.mpr he] with z hz hz'
    exact ((hψ z hz).shift (a+d)).congr hz'

end Local

open private good_frame good_of_generated posSum from DengSatSingular

section SectionPole
variable {Y : Type} [TopologicalSpace Y] [Plots Y] {B L : HolLine Y}
    {τ ψ : Y → ℝ} {m : ℕ} {s : Fin m → (HolSheaf Y).Raw} {U : Set Y} {y : Y}

/-- The number of generators may vary with the exponent. -/
def RegularFamily (L : HolLine Y) (s : Fin m → (HolSheaf Y).Raw) (y : Y) : Prop :=
  (∀ i, L.RegAt y (s i)) ∧ ∃ i, IsUnit (s i y)

private theorem RegularFamily.good (h : RegularFamily L s y) :
    Good (frames L) (fs (fun i ↦ vals (s i))) y := by
  apply GeneratesNear.good
  obtain ⟨i,hi⟩ := h.2
  refine ⟨⟨i,vals_isUnit.mpr hi⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩ j
  exact holAt_ratio (h.1 j) hu

/-- At a common zero the logarithm of the sum has a downward pole. No estimate
on the order of vanishing or constant uniform in the exponent is needed. -/
private theorem logPole (hs : ∀ i, L.RegAt y (s i)) (hz : ∀ i, ¬ IsUnit (s i y))
    (hu : ∀ᶠ z in 𝓝[U] y, ∃ i, IsUnit (s i z)) (ht : Good (frames B) τ y)
    (hp : Good (frames (B * L)) ψ y) :
    Tendsto (fun z ↦ τ z + fs (fun i ↦ vals (s i)) z - ψ z) (𝓝[U] y) atBot := by
  obtain ⟨u,hr⟩ := L.exists_frame y
  let f := vals u.val
  have hf : (frames L).frame f y := ⟨u,hr,rfl⟩
  have hc := ((ht.mul (good_frame hf)).diff hp).tendsto
  let a := fun i z ↦ ‖(vals (s i) / f) z‖ ^ 2
  have ha (i) : Tendsto (a i) (𝓝 y) (𝓝 0) := by
    have h₀ : vals (s i) y = 0 := not_ne_iff.mp (fun h ↦ hz i (vals_isUnit.mp h))
    have h := (holAt_ratio (hs i) hr).continuousAt.tendsto.norm.pow 2
    change Tendsto (a i) _ (𝓝 (‖(vals (s i) / f) y‖ ^ 2)) at h
    rwa [Pi.div_apply,h₀,zero_div,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  have h : Tendsto (fun z ↦ ∑ i, a i z) (𝓝 y) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (f := a) (a := fun _ ↦ 0) Finset.univ (fun i _ ↦ ha i))
  have hn : ∀ᶠ z in 𝓝[U] y, (∑ i, a i z) ∈ Set.Ioi 0 := by
    filter_upwards [hu,mem_nhdsWithin_of_mem_nhds ((frames L).persist hf)] with z hz hf'
    obtain ⟨i,hi⟩ := hz
    exact posSum (v := fun j ↦ (vals (s j) / f) z)
      ⟨i,div_ne_zero (vals_isUnit.mpr hi) ((frames L).ne_zero hf')⟩
  have hl := Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds,hn⟩)
  apply (hl.atBot_add (hc.mono_left nhdsWithin_le_nhds)).congr'
  filter_upwards [hu,mem_nhdsWithin_of_mem_nhds ((frames L).persist hf)] with z hz hf'
  obtain ⟨i,hi⟩ := hz
  have hp' := posSum (v := fun j ↦ vals (s j) z) ⟨i,vals_isUnit.mpr hi⟩
  simp only [comp_apply,a,Pi.div_apply,norm_div,div_pow,← Finset.sum_div,lns,fs]
  rw [Real.log_div hp'.ne' (pow_pos (norm_pos_iff.mpr ((frames L).ne_zero hf')) 2).ne']
  ring

/-- It suffices that the ambient lifts extend *in value on the trace* near
the missing points. The extending germs need not agree off the trace. -/
theorem extend_good_by_sections [T2Space Y] [CompactSpace Y] {F K V W : Set Y}
    (hF : IsClosed F) (hK : IsClosed K) (hv : IsOpen V) (hi : F ∩ V ⊆ K)
    (hn : ∀ y ∈ F ∩ V, RegularFamily L s y)
    (hz : ∀ y ∈ K \ V, ∀ i, ∃ t, L.RegAt y t ∧ ¬ IsUnit (t y) ∧ vals (s i) =ᶠ[𝓝[F ∩ V] y] vals t)
    (ht : ∀ y, Good (frames B) τ y) (hw : IsOpen W) (hg : F \ V ⊆ W)
    (hp : ∀ y ∈ W, Good (frames (B * L)) ψ y) :
    ∃ (O : Set Y) (χ : Y → ℝ), IsOpen O ∧ F ⊆ O ∧ ∀ y ∈ O, Good (frames (B * L)) χ y := by
  let U := {y | y ∈ V ∧ RegularFamily L s y}
  have hu : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
    obtain ⟨i,hi⟩ := hy.2.2
    have h : ∀ᶠ z in 𝓝 y, ∀ j, L.RegAt z (s j) := eventually_all.mpr fun j ↦ (hy.2.1 j).eventually
    filter_upwards [hv.mem_nhds hy.1,h,(hy.2.1 i).eventually_isUnit hi] with z hz hr hn
    exact ⟨hz,hr,i,hn⟩
  have hs : F \ U ⊆ F \ V := fun y hy ↦ ⟨hy.1,fun h ↦ hy.2 ⟨h,hn y ⟨hy.1,h⟩⟩⟩
  have he : F ∩ U = F ∩ V := Set.Subset.antisymm (fun _ h ↦ ⟨h.1,h.2.1⟩)
    (fun y h ↦ ⟨h.1,h.2,hn y h⟩)
  refine truncateNear (φ := fun z ↦ τ z + fs (fun i ↦ vals (s i)) z) hF hu hw (hs.trans hg)
    (fun y hy ↦ (ht y).mul hy.2.good) hp ?_
  intro y hy
  rw [he]
  by_cases hk : y ∈ K
  · choose t hr hz' he' using hz y ⟨hk,(hs hy).2⟩
    have eq : ∀ᶠ z in 𝓝[F ∩ V] y, ∀ i, vals (s i) z = vals (t i) z := eventually_all.mpr he'
    have hu' : ∀ᶠ z in 𝓝[F ∩ V] y, ∃ i, IsUnit (t i z) := by
      filter_upwards [eq,self_mem_nhdsWithin] with z hez hz
      obtain ⟨i,hi⟩ := (hn z hz).2
      exact ⟨i,vals_isUnit.mp (hez i ▸ vals_isUnit.mpr hi)⟩
    apply (logPole hr hz' hu' (ht y) (hp y (hg (hs hy)))).congr'
    filter_upwards [eq] with z hz
    simp only [fs,hz]
  · have hh : y ∉ closure (F ∩ V) := fun h ↦ hk (closure_minimal hi hK h)
    rw [notMem_closure_iff_nhdsWithin_eq_bot.mp hh]
    exact tendsto_bot
end SectionPole

section Algebraic
open TopologicalSpace

/-- There is a closed irreducible piece of a nonempty Noetherian closed set which
contains a relatively open piece. Only the latter will be removed at this step. -/
private theorem find_piece {X : Type} [TopologicalSpace X] [NoetherianSpace X]
    {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) :
    ∃ K : Set X, IsClosed K ∧ IsIrreducible K ∧ K ⊆ F ∧
      ∃ V : Set X, IsOpen V ∧ (F ∩ V).Nonempty ∧ F ∩ V ⊆ K := by
  let S := {K : Closeds X | (K : Set X) ⊆ F ∧
    ∃ V : Set X, IsOpen V ∧ (F ∩ V).Nonempty ∧ F ∩ V ⊆ (K : Set X)}
  have hs : S.Nonempty := by
    refine ⟨⟨F,hF⟩,Set.Subset.rfl,Set.univ,isOpen_univ,?_,Set.inter_subset_left⟩
    simpa only [Set.inter_univ] using hne
  obtain ⟨K,⟨hk,V,hv,hne',hi⟩,hm⟩ := wellFounded_lt.has_min S hs
  refine ⟨K,K.isClosed,⟨hne'.mono hi,?_⟩,hk,V,hv,hne',hi⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro A B ha hb hab
  by_contra! h
  have aux (A B : Set X) (ha : IsClosed A) (hb : IsClosed B)
      (hA : ¬ (K : Set X) ⊆ A) (hAB : (K : Set X) ⊆ A ∪ B) : F ∩ V ⊆ B := by
    intro x hx
    by_contra hx'
    let J : Closeds X := ⟨(K : Set X) ∩ A,K.isClosed.inter ha⟩
    have hj : J < K := lt_of_le_not_ge (show J ≤ K from Set.inter_subset_left)
      (fun he ↦ hA (fun _ hy ↦ (he hy).2))
    refine hm J ⟨fun _ hy ↦ hk hy.1,V \ B,hv.sdiff hb,⟨x,hx.1,hx.2,hx'⟩,?_⟩ hj
    intro y hy
    have hy' := hi (show y ∈ F ∩ V from ⟨hy.1,hy.2.1⟩)
    exact ⟨hy',(hAB hy').resolve_right hy.2.2⟩
  have hh := aux A B ha hb h.1 hab
  let J : Closeds X := ⟨(K : Set X) ∩ B,K.isClosed.inter hb⟩
  exact hm J ⟨fun _ hy ↦ hk hy.1,V,hv,hne',fun _ hy ↦ ⟨hi hy,hh hy⟩⟩
    (lt_of_le_not_ge (show J ≤ K from Set.inter_subset_left)
      (fun he ↦ h.2 (fun _ hy ↦ (he hy).2)))

private theorem finite_reg {Y : Type} [TopologicalSpace Y] [Plots Y] [T2Space Y]
    [CompactSpace Y] (L : HolLine Y) {K : Set Y} (hk : K.Finite) :
    ∃ s : (HolSheaf Y).Raw, ∀ y ∈ K, L.RegAt y s ∧ IsUnit (s y) := by
  classical
  induction K, hk using Set.Finite.induction_on with
  | empty => exact ⟨0,fun _ h ↦ h.elim⟩
  | @insert x K hx hk ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨u,hu⟩ := L.exists_frame x
    obtain ⟨U,V,ho,hv,ha,hb,hd⟩ := normal_separation isClosed_singleton hk.isClosed
      (Set.disjoint_singleton_left.mpr hx)
    have h : x ∈ U := ha (Set.mem_singleton x)
    refine ⟨fun y ↦ if y ∈ U then u.val y else s y,?_⟩
    rintro y (rfl|hy)
    · refine ⟨hu.congr ?_,by simpa only [ite_eq_left h] using LineBundle.isUnit_apply u y⟩
      filter_upwards [ho.mem_nhds h] with y hy using (ite_eq_left hy).symm
    · have hn := Set.disjoint_left.mp hd.symm (hb hy)
      refine ⟨(hs y hy).1.congr ?_,by simpa only [ite_eq_right hn] using (hs y hy).2⟩
      filter_upwards [hv.mem_nhds (hb hy)] with z hz
      exact (ite_eq_right (Set.disjoint_left.mp hd.symm hz)).symm

variable {Z : SchFT ℂ} {A : Z.X.Line} {D : Set Z.X}

private abbrev points (F : Set Z.X) : Set Z.ratPt := {y | y.val.support ∈ F}

private theorem closed_points {F : Set Z.X} (h : IsClosed F) : IsClosed (points F) :=
  h.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)

private theorem generated_an {B : Z.X.Line} (h : B.GloballyGenerated) :
    Generated (Z.holLine cxPt B) := by
  intro y
  obtain ⟨s,hs,hu⟩ := h y.val.support
  refine ⟨_,holReg Z cxPt hs,vals_isUnit.mp ?_⟩
  rw [vals_hol,y.val.eval_ne_zero_iff]
  exact hu

/-- One finite family of lifts over a fixed open piece per exponent. At the other
points of `K` only the *traces* of the lifts have to extend. The open piece, progression and fixed
cost may all depend on `K`. Nothing is glued across different branches. -/
def BranchSections (K : Set Z.X) (A : Z.X.Line) : Prop :=
  ∃ B : Z.X.Line, B.GloballyGenerated ∧ ∃ d : ℕ, 0 < d ∧
    ∃ V : Set Z.X, IsOpen V ∧ (K ∩ V).Nonempty ∧
      ∀ n : ℕ, ∃ (m : ℕ) (s : Fin m → (HolSheaf Z.ratPt).Raw),
        (∀ y ∈ points (K ∩ V), RegularFamily (Z.holLine cxPt (B * A ^ (d*n))) s y) ∧
        ∀ y ∈ points K, ∀ i, ∃ t, (Z.holLine cxPt (B * A ^ (d*n))).RegAt y t ∧
          vals (s i) =ᶠ[𝓝[points (K ∩ V)] y] vals t

/-- No degree growth condition is needed for a finite stratum. -/
theorem branchSections_finite [IsProjective Z.π] {K : Set Z.X} (h : K.Finite)
    (hne : K.Nonempty) (A : Z.X.Line) : BranchSections K A := by
  have := IsProjective.isProper Z.π
  refine ⟨1,LineBundle.globallyGenerated_one,1,one_pos,Set.univ,isOpen_univ,
    by simpa using hne,fun n ↦ ?_⟩
  obtain ⟨s,hs⟩ := finite_reg (Z.holLine cxPt (1 * A ^ (1*n)))
    (show (points K).Finite from h.preimage Z.support_injective.injOn)
  exact ⟨1,fun _ ↦ s,fun y hy ↦ ⟨fun _ ↦ (hs y hy.1).1,0,(hs y hy.1).2⟩,
    fun y hy _ ↦ ⟨s,(hs y hy).1,EventuallyEq.rfl⟩⟩

/-- One algebraic section of one power suffices, even if it has a fixed divisor.
Regularity is required only at the points of `K`, not everywhere on `Z`. -/
theorem branchSections_of_reg {K : Set Z.X} {d : ℕ} (hd : 0 < d)
    {s : Z.X.Raw} (hr : ∀ x ∈ K, (A ^ d).RegAt x s) (hn : ∃ x ∈ K, IsUnit (s x)) :
    BranchSections K A := by
  obtain ⟨x,hx,h⟩ := hn
  refine ⟨1,LineBundle.globallyGenerated_one,d,hd,Z.X.unitOpen s,(Z.X.unitOpen s).isOpen,
    ⟨x,hx,(hr x hx).mem_unitOpen.mpr h⟩,fun n ↦ ?_⟩
  rw [one_mul,pow_mul]
  let a := (Z.π.anHolMap cxPt).rawMap (s ^ n)
  have ha (y) (hy : y ∈ points K) : (Z.holLine cxPt ((A ^ d) ^ n)).RegAt y a :=
    (Z.π.anHolMap cxPt).regAt_lineMap ((hr _ hy).pow n)
  refine ⟨1,fun _ ↦ a,fun y hy ↦ ⟨fun _ ↦ ha y hy.1,0,vals_isUnit.mp ?_⟩,
    fun y hy _ ↦ ⟨a,ha y hy,EventuallyEq.rfl⟩⟩
  dsimp only [a]
  rw [vals_hol,y.val.eval_ne_zero_iff,Pi.pow_apply]
  exact (Scheme.isUnit_of_mem_unitOpen hy.2).pow n

variable [IsProjective Z.π]

/-- A projective equation isolates an open part of `K` in `F`. It pays for the
pole along the *whole* remainder, including all other components. -/
private theorem cut_piece {F K : Set Z.X} (hi : IsIrreducible K) (hk : K ⊆ F)
    {V : Set Z.X} (hv : IsOpen V) (hn : (F ∩ V).Nonempty) (hv' : F ∩ V ⊆ K)
    (hs : BranchSections K A) :
    ∃ G : Set Z.X, IsOpen G ∧ (F ∩ G).Nonempty ∧ F ∩ G ⊆ K ∧
      ∃ B : Z.X.Line, B.GloballyGenerated ∧ ∃ d : ℕ, 0 < d ∧
        ∀ n : ℕ, ∃ (m : ℕ) (s : Fin m → (HolSheaf Z.ratPt).Raw),
          (∀ y ∈ points (F ∩ G), RegularFamily (Z.holLine cxPt (B * A ^ (d*n))) s y) ∧
          ∀ y ∈ points K \ points G, ∀ i, ∃ t, (Z.holLine cxPt (B * A ^ (d*n))).RegAt y t ∧
            ¬ IsUnit (t y) ∧ vals (s i) =ᶠ[𝓝[points (F ∩ G)] y] vals t := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  obtain ⟨B,hB,d,hd,U,hu,hu',hs⟩ := hs
  obtain ⟨x,hx,hx'⟩ := hn
  obtain ⟨p,hp,hp'⟩ := hi.2 V U hv hu ⟨x,hv' ⟨hx,hx'⟩,hx'⟩ hu'
  obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple Z.π
  obtain ⟨b,_,t,ht,htp,_,ht'⟩ := hH.isAmple.exists_unitOpen_le
    (U := ⟨V ∩ U,hv.inter hu⟩) hp'
  have htU (z : Z.X) (hz : z ∈ Z.X.unitOpen t) : z ∈ V ∩ U := ht' hz
  have hK (z : Z.X) (hz : z ∈ F ∩ (Z.X.unitOpen t : Set Z.X)) : z ∈ K :=
    hv' ⟨hz.1,(htU z hz.2).1⟩
  refine ⟨Z.X.unitOpen t,(Z.X.unitOpen t).isOpen,⟨p,hk hp,htp⟩,fun z hz ↦ hK z hz,
    H ^ b * B,(hH.globallyGenerated.pow b).mul hB,d,hd,fun n ↦ ?_⟩
  obtain ⟨m,s,hr,htr⟩ := hs n
  let a := (Z.π.anHolMap cxPt).rawMap t
  have he (y : Z.ratPt) : IsUnit (a y) ↔ y.val.support ∈ Z.X.unitOpen t := by
    rw [← vals_isUnit,show a = (Z.π.anHolMap cxPt).rawMap t from rfl,vals_hol,y.val.eval_ne_zero_iff,ht.mem_unitOpen]
  rw [mul_assoc,map_mul]
  have hsub : points (F ∩ (Z.X.unitOpen t : Set Z.X)) ⊆ points (K ∩ U) :=
    fun _ hy ↦ ⟨hK _ hy,(htU _ hy.2).2⟩
  refine ⟨m,fun i ↦ a * s i,fun y hy ↦
    ⟨fun i ↦ (holReg Z cxPt ht y).mul ((hr y (hsub hy)).1 i),?_⟩,?_⟩
  · obtain ⟨i,hi⟩ := (hr y (hsub hy)).2
    exact ⟨i,((he y).mpr hy.2).mul hi⟩
  intro y hy i
  obtain ⟨u,hu,heq⟩ := htr y hy.1 i
  refine ⟨a * u,(holReg Z cxPt ht y).mul hu,
    fun h ↦ hy.2 ((he y).mp (isUnit_of_mul_isUnit_left (show IsUnit (a y * u y) from h))),?_⟩
  rw [map_mul,map_mul]
  exact EventuallyEq.rfl.mul (heq.filter_mono (nhdsWithin_mono _ hsub))

/-- Only infinite irreducible closed subsets are tested. On a surface these
are the boundary curves, not the crossing points. -/
def BranchTest (D : Set Z.X) (A : Z.X.Line) : Prop :=
  ∀ K : Set Z.X, IsClosed K → IsIrreducible K → K ⊆ D → K.Infinite → BranchSections K A

/-- The fixed cost `B` is globally generated. The metric, not the sections, is
glued. Its neighbourhood may shrink with the power. -/
theorem good_near_of_branches (hd : IsClosed D) (h : BranchTest D A) :
    ∃ B : Z.X.Line, B.GloballyGenerated ∧ ∃ d : ℕ, 0 < d ∧
      ∀ n : ℕ, ∃ (W : Set Z.ratPt) (ψ : Z.ratPt → ℝ), IsOpen W ∧ points D ⊆ W ∧
        ∀ y ∈ W, Good (frames (Z.holLine cxPt (B * A ^ (d*n)))) ψ y := by
  have := IsProjective.isProper Z.π
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  lift D to Closeds Z.X using hd
  revert h
  apply wellFounded_lt.induction D
  intro F ih h
  by_cases hne : (F : Set Z.X).Nonempty
  case neg =>
    exact ⟨1,LineBundle.globallyGenerated_one,1,one_pos,fun _ ↦
      ⟨∅,0,isOpen_empty,fun y hy ↦ (hne ⟨_,hy⟩).elim,fun _ hy ↦ hy.elim⟩⟩
  obtain ⟨K,hK,hi,hk,V,hv,hn,hv'⟩ := find_piece F.isClosed hne
  have hs : BranchSections K A := by
    rcases Set.finite_or_infinite K with hf|hf
    · exact branchSections_finite hf hi.1 A
    · exact h K hK hi hk hf
  obtain ⟨G,hG,⟨x,hx,hx'⟩,hsub,B,hB,b,hb,hs⟩ := cut_piece hi hk hv hn hv' hs
  let J : Closeds Z.X := ⟨(F : Set Z.X) \ G,F.isClosed.sdiff hG⟩
  have hj : J < F := lt_of_le_not_ge (show J ≤ F from Set.sdiff_subset)
    (fun he ↦ (he hx).2 hx')
  obtain ⟨C,hC,c,hc,hrec⟩ := ih J hj (fun K' hK' hi' hk' ↦
    h K' hK' hi' (fun _ hy ↦ (hk' hy).1))
  obtain ⟨τ,hτ⟩ := good_of_generated (generated_an hC)
  obtain ⟨ν,hν⟩ := good_of_generated (generated_an hB)
  refine ⟨C * B,hC.mul hB,b*c,Nat.mul_pos hb hc,fun n ↦ ?_⟩
  obtain ⟨_,s,hr,hz⟩ := hs (c*n)
  obtain ⟨W,ψ,hw,hw',hp⟩ := hrec (b*n)
  rw [Nat.mul_assoc,mul_assoc,map_mul]
  have ho : IsOpen (points G) := hG.preimage
    (Scheme.pt.continuous_support.comp continuous_subtype_val)
  refine extend_good_by_sections (closed_points F.isClosed) (closed_points hK) ho
    (fun _ hy ↦ hsub hy) hr hz hτ hw hw' (ψ := fun z ↦ ν z + ψ z) ?_
  intro y hy
  have hm := (hν y).mul (hp y hy)
  rw [← map_mul, mul_left_comm B C,Nat.mul_left_comm c b,map_mul] at hm
  exact hm
end Algebraic

open private edge_data edgeUnit background frame_product from DengSatSingular
open private scaled generated_product from DengSmoothMetric
open SatPositive

section Global
variable {Z : SchFT ℂ} [Smooth Z.π] [IsProjective Z.π]
    {D : Set Z.X} {A : Z.X.Line} {φ : Z.ratPt → ℝ}

/-- One Cartier pole and two background weights work simultaneously at any
positive exponents admitting a good weight near the boundary. -/
private theorem global_good_of_neighbourhood (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) (T : Z.X.Line) :
    ∃ B : Z.X.Line, ∀ n : ℕ, 0 < n → ∀ W : Set Z.ratPt, ∀ ψ : Z.ratPt → ℝ,
      IsOpen W → points D ⊆ W → (∀ y ∈ W, Good (frames (Z.holLine cxPt (T * A ^ n))) ψ y) →
        ∃ χ, ∀ y, Good (frames (Z.holLine cxPt (B * A ^ n))) χ y := by
  have := IsProjective.isProper Z.π
  obtain ⟨ht,hb⟩ := edge_data hd hc
  obtain ⟨B,τ,ν,hτ,hν⟩ := background (boundaryLine D / T)
  let U := {y : Z.ratPt | y.val.support ∉ D}
  have hu : IsOpen U := hd.isOpen_compl.preimage
    (Scheme.pt.continuous_support.comp continuous_subtype_val)
  refine ⟨B * boundaryLine D,fun n hn W ψ ho hcov hgen ↦ ?_⟩
  let P := Z.holLine cxPt B * (Z.holLine cxPt (boundaryLine D) * Z.holLine cxPt A ^ n)
  have hP : Z.holLine cxPt (B * boundaryLine D * A ^ n) = P := by
    rw [mul_assoc,map_mul,map_mul,map_pow]
  have hψ (y) (hy : y ∈ W) : Good (frames P) (fun z ↦ ν z + ψ z) y := by
    have h' := (hν y).mul (hgen y hy)
    rw [← map_mul,mul_assoc,← mul_assoc (boundaryLine D / T),div_mul_cancel,
      ← mul_assoc B,hP] at h'
    exact h'
  let t := vals (edgeUnit D).val
  have hφ (y) (hy : y ∈ U) : Good (frames P) (fun z ↦ τ z + (lns (t z) + n * φ z)) y :=
    (hτ y).mul ((h y hy).twist (ht y hy) n)
  rw [hP]
  suffices hp : ∀ y ∉ U, Tendsto (fun z ↦ τ z + (lns (t z) + n * φ z) - (ν z + ψ z))
      (𝓝[U] y) atBot by
    obtain ⟨χ,hχ,_⟩ := truncate hu ho (fun _ hy ↦ hcov (not_not.mp hy)) hφ hψ hp
    exact ⟨χ,hχ⟩
  intro y hy
  have hy' : y.val.support ∈ D := not_not.mp hy
  obtain ⟨f,a,hf,ha⟩ := hs y hy'
  obtain ⟨b,g,hg,he⟩ := hb y
  have hr := b.holAt_evalFn.continuousAt.tendsto.norm
  rw [b.evalFn_zero hd hy',norm_zero] at hr
  have hslow := (Slow.equation_iff_of_tendsto (tendsto_id (x := away D y)) hd a b _).mp ha
  have hflat := good_frame (frame_product hg hf n)
  have hlim := pole_of_slow hf hg (hr.mono_left nhdsWithin_le_nhds) (b.pos hd) he hslow
    hn hflat
  have hcont := ((hτ y).mul hflat).diff (hψ y (hcov hy'))
  apply (hlim.atBot_add (hcont.tendsto.mono_left nhdsWithin_le_nhds)).congr'
  exact .of_forall fun z ↦ by dsimp only [t]; ring

/-- The boundary and the interior can have different fixed twists. -/
theorem global_good_of_branches (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) (hw : BranchTest D A) :
    ∃ B : Z.X.Line, ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, 0 < k →
      ∃ χ, ∀ y, Good (frames (Z.holLine cxPt (B * A ^ (d*k)))) χ y := by
  obtain ⟨T,_,d,hd',hnear⟩ := good_near_of_branches hd hw
  obtain ⟨B,hB⟩ := global_good_of_neighbourhood hd hc h hs T
  refine ⟨B,d,hd',fun k hk ↦ ?_⟩
  obtain ⟨W,ψ,ho,hcov,hgen⟩ := hnear k
  exact hB _ (Nat.mul_pos hd' hk) W ψ ho hcov hgen

/-- Here the quantifier on the variable line is *inside* the choice of the
threshold. Applying uniform generation separately to each line would not do. -/
private theorem simultaneous_generation {Y : Type} [TopologicalSpace Y] [Plots Y]
    [CManifold Y] [T2Space Y] [CompactSpace Y] {H : HolLine Y} {τ : KForm Y}
    (hi : (frames H).Isolates) (href : (frames H).HasMetric τ.form) :
    ∃ m : ℕ, ∀ L : HolLine Y, SmoothMetric.Weak L τ → Generated (H ^ m * L) := by
  obtain ⟨C,hC⟩ := exists_bound τ
  obtain ⟨m,hm⟩ := exists_nat_gt C
  refine ⟨m,fun L h ↦ ?_⟩
  obtain ⟨η,hη,p⟩ := scaled h 1
  have q := p.add ((strict_kform τ).smul (sub_pos.mpr hm))
  have met := (href.zpow (↑(m+1 : ℕ))).tensor (hη.zpow 1)
  have hg : GeneratedTwist (((frames H).zpow (↑(m+1 : ℕ))).tensor ((frames L).zpow 1))
      (frames H) (-1) := by
    refine hC _ _ hi href _ met.choose_spec.curvature met ?_
    change Strict _
    convert q using 1
    push_cast
    module
  have ht := generated_product _ _ hg
  rw [zpow_natCast, zpow_one, zpow_neg, zpow_one, pow_succ,
    mul_right_comm (H ^ m * H) L, mul_inv_cancel_right] at ht
  exact ht

/-- A uniform algebraic twist, even for a family of unrelated good weights. -/
theorem simultaneous_twist (Z : SchFT ℂ) [Smooth Z.π] [IsProjective Z.π] :
    ∃ P : Z.X.Line, ∀ L : Z.X.Line, (∃ χ, ∀ y, Good (frames (Z.holLine cxPt L)) χ y) →
      (P * L).GloballyGenerated := by
  let : QC.GAGA := @QC.GAGA.assemblyStep RungeVanishing.assemblyStep
  have := IsProjective.isProper Z.π
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := Z.π)
  obtain ⟨τ,hτ⟩ := FS.reference (ι := ι)
  obtain ⟨hi,hm⟩ := FS_properties Z cxPt i hτ
  obtain ⟨m,hgen⟩ := simultaneous_generation (τ := kform Z cxPt i τ) hi hm
  refine ⟨(i.lineMap (PSpace.O1 _)) ^ m,fun L h ↦ gen_descent Z cxPt ?_⟩
  obtain ⟨χ,hχ⟩ := h
  obtain ⟨η,hη,hp⟩ := metric_of_good hχ
  rw [map_mul,map_pow]
  exact hgen _ (SmoothMetric.weak_of_semipositive ⟨χ,hη⟩ hp _)

omit [Smooth Z.π] in
/-- Shift the progression once (the zero term is not assumed) and pay for all
residue classes by one more fixed ample power. -/
theorem all_powers_of_progression {B : Z.X.Line} {d : ℕ} (hd : 0 < d)
    (h : ∀ k : ℕ, 0 < k → (B * A ^ (d*k)).GloballyGenerated) :
    ∃ T : Z.X.Line, ∀ n : ℕ, (T * A ^ n).GloballyGenerated := by
  obtain ⟨H,hH⟩ := IsProjective.exists_isAmple Z.π
  have he : ∀ᶠ m : ℕ in atTop, ∀ r : Fin d, (H ^ m * A ^ r.val).GloballyGenerated :=
    eventually_all.mpr fun r ↦ hH.eventually_globallyGenerated_mul _
  obtain ⟨m,hm⟩ := he.exists
  refine ⟨H ^ m * (B * A ^ d),fun n ↦ ?_⟩
  have hb := h (n/d+1) (Nat.succ_pos _)
  rw [Nat.mul_succ,Nat.add_comm,pow_add,← mul_assoc] at hb
  have hh := (hm ⟨n%d,Nat.mod_lt n hd⟩).mul hb
  dsimp only at hh
  rwa [mul_mul_mul_comm,← pow_add,Nat.mod_add_div] at hh

/-- The branch test and interior growth give actual algebraic generators,
with one fixed twist for *every* nonnegative power, not just a subsequence. -/
theorem generated_of_branches (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) (hw : BranchTest D A) :
    ∃ T : Z.X.Line, ∀ n : ℕ, (T * A ^ n).GloballyGenerated := by
  obtain ⟨B,d,hp,hm⟩ := global_good_of_branches hd hc h hs hw
  obtain ⟨P,hP⟩ := simultaneous_twist Z
  exact all_powers_of_progression (B := P * B) hp fun k hk ↦ by
    rw [mul_assoc]; exact hP _ (hm k hk)

omit [Smooth Z.π] [IsProjective Z.π] in
theorem fixedCollars_of_generated {T : Z.X.Line} (h : ∀ n : ℕ, (T * A ^ n).GloballyGenerated)
    (D : Set Z.X) : FixedCollars D A T := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  intro N
  obtain ⟨σ,_,s,g⟩ := (h (N+1)).exists_generates
  let := Fintype.ofFinite σ
  let e := Fintype.equivFin σ
  refine ⟨N+1,Nat.lt_succ_self N,Set.univ,_,
    fun i ↦ vals ((Z.π.anHolMap cxPt).rawMap (s (e.symm i))),isOpen_univ,
    fun _ _ ↦ Set.mem_univ _,fun y _ ↦ ?_⟩
  obtain ⟨i,hi⟩ := g.exists_isUnit y.val.support
  refine ⟨⟨e i,?_⟩,fun f hf j ↦ vals_section (holReg Z cxPt (g.reg (e.symm j))) y f hf⟩
  simp only [Equiv.symm_apply_apply,vals_hol,y.val.eval_ne_zero_iff]
  exact hi

theorem fixedCollars_of_branches (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) (hw : BranchTest D A) : ∃ T, FixedCollars D A T := by
  obtain ⟨T,hT⟩ := generated_of_branches hd hc h hs hw
  exact ⟨T,fixedCollars_of_generated hT D⟩
end Global

section Restriction
variable {Z : SchFT ℂ} {A : Z.X.Line} {K D : Set Z.X} {X : Scheme.{0}}

/-- A closed immersion lifts sections locally (not simultaneously). The stalk
map supplies a coefficient and the sheaf axiom makes the equality persistent. -/
private theorem lift_germ (i : X ⟶ Z.X) [IsClosedImmersion i] {s : X.Raw}
    (hs : (i.lineMap A).Reg s) (x : X) :
    ∃ (u : Z.X.Raw) (V : Set Z.X), IsOpen V ∧ i x ∈ V ∧
      (∀ z ∈ V, A.RegAt z u) ∧ ∀ z : X, i z ∈ V → i.rawMap u z = s z := by
  obtain ⟨a,ha⟩ := (show Function.Surjective (i.mapOs x) from i.stalkMap_surjective x) (s x)
  obtain ⟨u,hu,he⟩ := A.sheets.exists_regAt a
  have hr : A.RegAt (i x) u := hu
  have hx : i.rawMap u x = s x := (congrArg (i.mapOs x) he).trans ha
  have e := Sheets.RegAt.eventuallyEq (hr.pull i x) (hs x) hx
  have e' : ∀ᶠ z in 𝓝[Set.range i] (i x), ∀ w : X, i w = z → i.rawMap u w = s w := by
    rw [← i.isClosedEmbedding.isEmbedding.map_nhds_eq,eventually_map]
    filter_upwards [e] with z hz w hw
    exact i.isClosedEmbedding.injective hw ▸ hz
  obtain ⟨V,hv,ho,hx'⟩ := mem_nhds_iff.mp (hr.eventually.and (eventually_nhdsWithin_iff.mp e'))
  exact ⟨u,V,ho,hx',fun _ hz ↦ (hv hz).1,fun z hz ↦ (hv hz).2 ⟨z,rfl⟩ z rfl⟩

private theorem eval_eq_of_pull (i : X ⟶ Z.X) (x : X) {u v : Z.X.Raw}
    (he : i.rawMap u x = i.rawMap v x) (y : Z.ratPt) (hy : i x = y.val.support) :
    y.val.eval u = y.val.eval v := by
  rw [← sub_eq_zero,← map_sub]
  by_contra hn
  have hu := (y.val.eval_ne_zero_iff _).mp hn
  rw [← hy,← i.isUnit_rawMap,map_sub,Pi.sub_apply,he,sub_self] at hu
  exact not_isUnit_zero hu

/-- Work entirely on the closed subscheme. One nonvanishing value on `K`
of one section of one positive power suffices. The overlap equalities needed
for the downward poles hold along `K` even when lifting globally is obstructed. -/
theorem branchSections_of_restriction (i : X ⟶ Z.X) [IsClosedImmersion i]
    (hK : K ⊆ Set.range i) {d : ℕ} (hd : 0 < d) {s : X.Raw}
    (hs : (i.lineMap (A ^ d)).Reg s) (hn : ∃ x : X, i x ∈ K ∧ IsUnit (s x)) :
    BranchSections K A := by
  obtain ⟨x,hx,hunit⟩ := hn
  obtain ⟨u,V,hv,hx',hr,he⟩ := lift_germ i hs x
  let U := V ∩ (Z.X.unitOpen u : Set Z.X)
  have hu : i x ∈ Z.X.unitOpen u := (hr _ hx').mem_unitOpen.mpr
    ((i.isUnit_rawMap u x).mp (by rw [he x hx']; exact hunit))
  refine ⟨1,LineBundle.globallyGenerated_one,d,hd,U,hv.inter (Z.X.unitOpen u).isOpen,
    ⟨i x,hx,hx',hu⟩,fun n ↦ ?_⟩
  rw [one_mul,pow_mul]
  refine ⟨1,fun _ ↦ (Z.π.anHolMap cxPt).rawMap (u ^ n),fun y hy ↦
    ⟨fun _ ↦ (Z.π.anHolMap cxPt).regAt_lineMap ((hr _ hy.2.1).pow n),0,vals_isUnit.mp ?_⟩,?_⟩
  · rw [vals_hol,y.val.eval_ne_zero_iff,Pi.pow_apply]
    exact (Scheme.isUnit_of_mem_unitOpen hy.2.2).pow n
  intro y hy _
  obtain ⟨z,hz⟩ := hK hy
  obtain ⟨v,W,hw,hz',hr',he'⟩ := lift_germ i hs z
  have hyW : y.val.support ∈ W := hz ▸ hz'
  refine ⟨(Z.π.anHolMap cxPt).rawMap (v ^ n),
    (Z.π.anHolMap cxPt).regAt_lineMap ((hr' _ hyW).pow n),?_⟩
  have ho : IsOpen (points W) := hw.preimage
    (Scheme.pt.continuous_support.comp continuous_subtype_val)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hyW)] with p hp hp'
  obtain ⟨w,hw'⟩ := hK hp.1
  have eq := (he w (hw'.symm ▸ hp.2.1)).trans (he' w (hw'.symm ▸ hp')).symm
  rw [vals_hol,vals_hol,map_pow,map_pow,eval_eq_of_pull i w eq p hw']

/-- In particular no normal derivative or lifting hypothesis is needed for the
reduced closed structure on any irreducible stratum. -/
theorem branchSections_of_qEff (hk : IsClosed K)
    (hq : QEff ((boundaryIdeal K).subschemeι.lineMap A)) : BranchSections K A := by
  have he : Set.range (boundaryIdeal K).subschemeι = K := by
    rw [Scheme.IdealSheafData.range_subschemeι,coe_support_boundaryIdeal,hk.closure_eq]
  obtain ⟨d,hd,s,hs,x,hx⟩ := hq
  rw [← map_pow] at hs
  exact branchSections_of_restriction _ he.ge hd hs ⟨x,he.le ⟨x,rfl⟩,hx⟩

/-- An intrinsic sufficient condition in all dimensions. Each stratum has its
own exponent. Finite strata and compatibility at crossings cost nothing. -/
theorem branchTest_of_qEff (h : ∀ K : Set Z.X, IsClosed K → IsIrreducible K → K ⊆ D →
    K.Infinite → QEff ((boundaryIdeal K).subschemeι.lineMap A)) : BranchTest D A :=
  fun K hk hi hsub hinf ↦ branchSections_of_qEff hk (h K hk hi hsub hinf)
end Restriction

section Components
variable {Z : SchFT ℂ} {A : Z.X.Line} {K D : Set Z.X} {X : Scheme.{0}}

/-- On one **fixed** affine open the sections of a trivialized line lift from a
closed immersion, simultaneously on that open. Elsewhere we only use `lift_germ`.
This is why we do not need a uniform Serre vanishing assertion in the exponent. -/
private theorem lift_on_affine (i : X ⟶ Z.X) [IsClosedImmersion i] {L : Z.X.Line}
    {V : Z.X.Opens} (hv : IsAffineOpen V) {u : Z.X.Rawˣ} (hu : L.RegOn V u.val)
    {s : X.Raw} (hs : (i.lineMap L).Reg s) :
    ∃ t, L.RegOn V t ∧ ∀ x : X, i x ∈ V → i.rawMap t x = s x := by
  let w := Units.map i.rawMap.toMonoidHom u
  have hw : (i.lineMap L).RegOn (i ⁻¹ᵁ V) w.val := hu.pull i
  have hcoeff : X.RegOn (i ⁻¹ᵁ V) (↑w⁻¹ * s) := hw.frame_iff'.mp (fun x _ ↦ hs x)
  obtain ⟨a,ha⟩ := i.app_surjective V hv hcoeff.sectionOf
  refine ⟨Z.X.rawOf V a * u.val,hu.left_mul' (Z.X.regOn_rawOf V a),fun x hx ↦ ?_⟩
  have he : i.rawMap (Z.X.rawOf V a) x = (↑w⁻¹ * s : X.Raw) x := by
    rw [i.rawMap_apply,Z.X.rawOf_apply a hx,i.mapOs_germOs V x hx,ha,hcoeff.germOs_sectionOf]
  rw [map_mul,Pi.mul_apply,he]
  change (↑w⁻¹ * s * w.val : X.Raw) x = s x
  rw [mul_right_comm,Units.inv_mul,one_mul]

/-- An intrinsic twist on a single component can be paid for by a fixed ambient
ample power. This does not assert that the resulting sections extend globally. -/
private theorem ambient_twist [IsProjective Z.π] (i : X ⟶ Z.X) [IsClosedImmersion i]
    {T : X.Line} (hT : ∀ n : ℕ, (T * i.lineMap A ^ n).GloballyGenerated) :
    ∃ B : Z.X.Line, B.GloballyGenerated ∧ ∀ n : ℕ, (i.lineMap (B * A ^ n)).GloballyGenerated := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := QuasiCompact.compactSpace_of_compactSpace i
  obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple Z.π
  obtain ⟨k,hk⟩ := ((hH.isAmple.pull_affine i).eventually_globallyGenerated_mul T⁻¹).exists
  refine ⟨H ^ k,hH.globallyGenerated.pow k,fun n ↦ ?_⟩
  have h := hk.mul (hT n)
  rw [mul_assoc,inv_mul_cancel_left] at h
  rwa [map_mul,map_pow,map_pow]

/-- A twist that works intrinsically on one component works for our trace
construction on **every** nonempty subset of that component, including all its
intersections. There is no condition on the other components. -/
theorem branchSections_of_generated [IsProjective Z.π] (i : X ⟶ Z.X) [IsClosedImmersion i]
    (hK : K ⊆ Set.range i) (hne : K.Nonempty) {T : X.Line}
    (hT : ∀ n : ℕ, (T * i.lineMap A ^ n).GloballyGenerated) : BranchSections K A := by
  classical
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := QuasiCompact.compactSpace_of_compactSpace i
  obtain ⟨B,hB,hg⟩ := ambient_twist i hT
  obtain ⟨x,hx⟩ := hne
  obtain ⟨u,hu⟩ := B.exists_frame' x
  obtain ⟨v,hv⟩ := A.exists_frame' x
  obtain ⟨U,hU,hu'⟩ := hu.exists_regOn
  obtain ⟨V,hV,hv'⟩ := hv.exists_regOn
  obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple Z.π
  obtain ⟨_,_,a,_,hx',ha,ha'⟩ := hH.isAmple.exists_unitOpen_le (U := U ⊓ V) (x := x) ⟨hU,hV⟩
  let W := Z.X.unitOpen a
  refine ⟨B,hB,1,one_pos,W,W.isOpen,⟨x,hx,hx'⟩,fun n ↦ ?_⟩
  rw [one_mul]
  have hu₀ : (B * A ^ n).RegOn W (u * v ^ n).val := by
    rw [Units.val_mul,Units.val_pow_eq_pow_val]
    exact fun _ hz ↦ (hu' (ha' hz).1).mul ((hv' (ha' hz).2).pow n)
  obtain ⟨σ,_,s,g⟩ := (hg n).exists_generates
  let := Fintype.ofFinite σ
  let e := Fintype.equivFin σ
  choose t ht he using fun j ↦ lift_on_affine i ha hu₀ (g.reg j)
  refine ⟨_,fun j ↦ (Z.π.anHolMap cxPt).rawMap (t (e.symm j)),fun y hy ↦
    ⟨fun j ↦ (Z.π.anHolMap cxPt).regAt_lineMap (ht (e.symm j) hy.2),?_⟩,?_⟩
  · obtain ⟨z,hz⟩ := hK hy.1
    obtain ⟨j,hj⟩ := g.exists_isUnit z
    refine ⟨e j,vals_isUnit.mp ?_⟩
    rw [Equiv.symm_apply_apply,vals_hol,y.val.eval_ne_zero_iff,← hz,← i.isUnit_rawMap,
      he j z (hz.symm ▸ hy.2)]
    exact hj
  intro y hy j
  obtain ⟨z,hz⟩ := hK hy
  obtain ⟨b,R,hr,hz',hb,hb'⟩ := lift_germ i (g.reg (e.symm j)) z
  have hyR : y.val.support ∈ R := hz ▸ hz'
  refine ⟨(Z.π.anHolMap cxPt).rawMap b,(Z.π.anHolMap cxPt).regAt_lineMap (hb _ hyR),?_⟩
  have ho : IsOpen (points R) := hr.preimage
    (Scheme.pt.continuous_support.comp continuous_subtype_val)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hyR)] with p hp hp'
  obtain ⟨w,hw⟩ := hK hp.1
  have eq := (he (e.symm j) w (hw.symm ▸ hp.2)).trans (hb' w (hw.symm ▸ hp')).symm
  rw [vals_hol,vals_hol,eval_eq_of_pull i w eq p hw]

variable {ι : Type} {I : ι → Z.X.IdealSheafData}

/-- Only one component containing the generic point needs to be used. Even an
infinite family of closed subschemes covering the boundary suffices. -/
theorem branchTest_of_components [IsProjective Z.π]
    (hd : ∀ x ∈ D, ∃ j, x ∈ (I j).support)
    (ht : ∀ j, ∃ T : (I j).subscheme.Line, ∀ n : ℕ,
      (T * (I j).subschemeι.lineMap A ^ n).GloballyGenerated) : BranchTest D A := by
  intro K hk hi hsub _
  have hg := hi.isGenericPoint_genericPoint hk
  obtain ⟨j,hj⟩ := hd _ (hsub hg.mem)
  obtain ⟨T,hT⟩ := ht j
  refine branchSections_of_generated (I j).subschemeι ?_ hi.1 hT
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact fun _ hx ↦ (hg.specializes hx).mem_closed (I j).support.isClosed hj

/-- With the interior bound, the fixed-twist criterion is *equivalent* to its
intrinsic version on each member of a closed cover. The twists on the right
need not be restrictions of a common line. -/
theorem generated_iff_components [Smooth Z.π] [IsProjective Z.π]
    (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    {φ : Z.ratPt → ℝ} (h : ∀ y : Z.ratPt, y.val.support ∉ D →
      Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) (hI : ∀ x ∈ D, ∃ j, x ∈ (I j).support) :
    (∃ T : Z.X.Line, ∀ n : ℕ, (T * A ^ n).GloballyGenerated) ↔
      ∀ j, ∃ T : (I j).subscheme.Line, ∀ n : ℕ,
        (T * (I j).subschemeι.lineMap A ^ n).GloballyGenerated := by
  constructor
  · rintro ⟨T,hT⟩ j
    refine ⟨(I j).subschemeι.lineMap T,fun n ↦ ?_⟩
    simpa only [map_mul,map_pow] using (hT n).pull (I j).subschemeι
  · exact fun ht ↦ generated_of_branches hd hc h hs (branchTest_of_components hI ht)

/-- The SNC hypothesis here supplies closedness and the global Cartier pole;
there is no requirement of a collar, or of matching generators at crossings. -/
theorem fixedCollars_of_snc [IsProjective Z.π] (hI : Z.π.SNC I)
    (hD : ∀ x, x ∈ D ↔ ∃ j, x ∈ (I j).support)
    {φ : Z.ratPt → ℝ} (h : ∀ y : Z.ratPt, y.val.support ∉ D →
      Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ)
    (ht : ∀ j, ∃ T : (I j).subscheme.Line, ∀ n : ℕ,
      (T * (I j).subschemeι.lineMap A ^ n).GloballyGenerated) : ∃ T, FixedCollars D A T := by
  have := hI.smooth
  have hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D := ⟨ι,I,hI,hD⟩
  exact fixedCollars_of_branches hd.isClosed hd.isCartier h hs
    (branchTest_of_components (fun x ↦ (hD x).mp) ht)

/-- The smoothness used here is a theorem about the SNC components, not an
extra hypothesis on their intersections. -/
abbrev onComponent (J : Z.X.IdealSheafData) : SchFT ℂ := @SFT.mk _ _ (J.subschemeι ≫ Z.π) .mk

theorem generated_on_snc_of_weak [IsProjective Z.π] (hI : Z.π.SNC I) (j : ι)
    {ω : KForm (onComponent (I j)).ratPt}
    (h : letI : Smooth (onComponent (I j)).π := (Scheme.Hom.smoothIdeal_iff.mp (hI.smoothIdeal_mem j)).1
         SmoothMetric.Weak ((onComponent (I j)).holLine cxPt ((I j).subschemeι.lineMap A)) ω) :
    ∃ T : (I j).subscheme.Line, ∀ n : ℕ, (T * (I j).subschemeι.lineMap A ^ n).GloballyGenerated := by
  have : Smooth (onComponent (I j)).π := (Scheme.Hom.smoothIdeal_iff.mp (hI.smoothIdeal_mem j)).1
  have := IsProjective.of_isClosedImmersion (I j).subschemeι
  have : IsProjective (onComponent (I j)).π := IsProjective.comp (I j).subschemeι Z.π
  exact SmoothMetric.generated_of_weak (onComponent (I j)) cxPt (L := (I j).subschemeι.lineMap A) h

/-- A different basepoint-free exponent on each component suffices. -/
theorem branchTest_of_semiample [IsProjective Z.π] (hI : ∀ x ∈ D, ∃ j, x ∈ (I j).support)
    (h : ∀ j, ∃ d : ℕ, 0 < d ∧ ((I j).subschemeι.lineMap A ^ d).GloballyGenerated) :
    BranchTest D A := by
  refine branchTest_of_components hI fun j ↦ ?_
  have := IsProjective.of_isClosedImmersion (I j).subschemeι
  have : IsProjective (onComponent (I j)).π := IsProjective.comp (I j).subschemeι Z.π
  obtain ⟨d,hd,hg⟩ := h j
  refine all_powers_of_progression (Z := onComponent (I j)) (A := (I j).subschemeι.lineMap A) (B := 1) hd (fun k _ ↦ ?_)
  rw [one_mul,pow_mul]
  exact hg.pow k
end Components

section Perturb
open private lns_product from DengSatSingular

/-- Positive roots are taken on relative weights. No global `d`-th root of a
section, choice of a branch of logarithm, or division in the Picard group. -/
theorem Good.of_pow {Y : Type} [TopologicalSpace Y] [Plots Y] {L : HolLine Y}
    {φ : Y → ℝ} {x : Y} {d : ℕ} (hd : 0 < d) (h : Good (frames (L ^ d)) φ x) :
    Good (frames L) (fun z ↦ (d : ℝ)⁻¹ * φ z) x := by
  rintro _ ⟨u,hu,rfl⟩
  have hf : (frames (L ^ d)).frame (vals u.val ^ d) x := by
    refine ⟨u ^ d,?_,?_⟩
    · rw [Units.val_pow_eq_pow_val]; exact hu.pow d
    · rw [Units.val_pow_eq_pow_val,map_pow]
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  have eq (z : Y) : (d : ℝ)⁻¹ * (φ z - lns ((vals u.val ^ d) z)) =
      (d : ℝ)⁻¹ * φ z - lns (vals u.val z) := by
    rw [Pi.pow_apply,lns,lns,norm_pow,pow_right_comm _ d 2,Real.log_pow _ d,
      mul_sub,inv_mul_cancel_left₀ hp.ne']
  obtain ⟨hs,hc⟩ := h _ hf
  exact ⟨((regAt_const (c := (d : ℝ)⁻¹)).mul hs).congr (.of_forall eq),
    fun γ hγ h₀ ↦ ((hc γ hγ h₀).scale (inv_pos.mpr hp).le).congr (.of_forall fun t ↦ eq (γ t))⟩

theorem Good.mulPow {Y : Type} [TopologicalSpace Y] [Plots Y] {B L : HolLine Y}
    {τ φ : Y → ℝ} {x : Y} (hb : Good (frames B) τ x) (h : Good (frames L) φ x) (n : ℕ) :
    Good (frames (B * L ^ n)) (fun z ↦ τ z + n * φ z) x := by
  obtain ⟨b,hb'⟩ := (frames B).cover x
  intro g hg
  obtain ⟨hs,hc⟩ := h.twist hb' n g hg
  obtain ⟨ht,hd⟩ := hb b hb'
  exact ⟨(ht.add hs).congr (.of_forall fun _ ↦ by ring),fun γ hγ h₀ ↦
    ((hd γ hγ h₀).add (hc γ hγ h₀)).congr (.of_forall fun _ ↦ by ring)⟩

variable {Z : SchFT ℂ} {D : Set Z.X} {A H : Z.X.Line} {φ τ : Z.ratPt → ℝ}

/-- The small ample perturbation of the interior weight is still slow. -/
theorem SlowAtEdge.mulPow (hd : IsClosed D) (hs : SlowAtEdge D A φ)
    (hτ : ∀ y, Good (frames (Z.holLine cxPt H)) τ y) (n : ℕ) :
    SlowAtEdge D (H * A ^ n) (fun z ↦ τ z + n * φ z) := by
  intro y hy
  obtain ⟨f,a,hf,ha⟩ := hs y hy
  obtain ⟨g,hg⟩ := (frames (Z.holLine cxPt H)).cover y
  refine ⟨g * f ^ n,a,by rw [map_mul,map_pow]; exact frame_product hg hf n,?_⟩
  have hc := a.holAt_evalFn.continuousAt.tendsto.norm
  rw [a.evalFn_zero hd hy,norm_zero] at hc
  have hs' := Slow.fintype_prod (f := fun (_ : Fin n) z ↦ Real.exp (φ z - lns (f z)))
    (a.pos hd) (B := 1) one_pos
    (((hc.eventually_lt_const one_pos).mono fun _ h ↦ h.le).filter_mono nhdsWithin_le_nhds)
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ ↦ ha)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hs'
  let b := fun z ↦ Real.exp (τ z - lns (g z))
  have hb : ContinuousAt b y := (hτ y _ hg).1.continuousAt.rexp
  have hm := hs'.bounded_mul (b := b) (B := b y + 1) (by unfold b; positivity)
    (((hb.tendsto.eventually_lt_const (lt_add_one _)).mono fun _ h ↦ h.le).filter_mono nhdsWithin_le_nhds)
    (.of_forall fun _ ↦ pow_nonneg (Real.exp_pos _).le _)
  apply hm.mono
  filter_upwards [((frames _).persist hg).filter_mono nhdsWithin_le_nhds,
    ((frames _).persist hf).filter_mono nhdsWithin_le_nhds] with z hz hz'
  apply le_of_eq
  rw [Pi.mul_apply,Pi.pow_apply,lns_product ((frames _).ne_zero hz) ((frames _).ne_zero hz'),
    ← Real.exp_nat_mul,show b z = _ from rfl,← Real.exp_add]
  congr 1
  ring

/-- A positive power may depend on the line; the final Kodaira twist may not. -/
theorem simultaneous_twist_of_powers (Z : SchFT ℂ) [Smooth Z.π] [IsProjective Z.π] :
    ∃ P : Z.X.Line, ∀ L : Z.X.Line, (∃ d : ℕ, 0 < d ∧ (L ^ d).GloballyGenerated) →
      (P * L).GloballyGenerated := by
  have := IsProjective.isProper Z.π
  obtain ⟨P,hP⟩ := simultaneous_twist Z
  refine ⟨P,fun L h ↦ hP L ?_⟩
  obtain ⟨d,hd,hg⟩ := h
  obtain ⟨χ,hχ⟩ := good_of_generated (generated_an hg)
  rw [map_pow] at hχ
  exact ⟨_,fun y ↦ (hχ y).of_pow hd⟩

/-- In passing from the perturbations to a *single* twist no uniform choice of
exponents, twists, or sections on the strata is assumed. For a given `n` absorb
its cost in a second copy of `H`, then take roots before applying Kodaira. -/
theorem generated_of_perturbations [Smooth Z.π] [IsProjective Z.π]
    (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) (ha : H.IsAmple) (hg : H.GloballyGenerated)
    (hq : ∀ n : ℕ, ∀ K : Set Z.X, IsClosed K → IsIrreducible K → K ⊆ D → K.Infinite →
      QEff ((boundaryIdeal K).subschemeι.lineMap (H * A ^ n))) :
    ∃ T : Z.X.Line, ∀ n : ℕ, (T * A ^ n).GloballyGenerated := by
  have := IsProjective.isProper Z.π
  obtain ⟨τ,hτ⟩ := good_of_generated (generated_an hg)
  obtain ⟨P,hP⟩ := simultaneous_twist_of_powers Z
  refine ⟨P * (H * H),fun n ↦ ?_⟩
  rw [mul_assoc,mul_assoc]
  apply hP
  have h' (y : Z.ratPt) (hy : y.val.support ∉ D) :
      Good (frames (Z.holLine cxPt (H * A ^ n))) (fun z ↦ τ z + n * φ z) y := by
    rw [map_mul,map_pow]; exact (hτ y).mulPow (h y hy) n
  obtain ⟨B,hB⟩ := generated_of_branches hd hc h' (hs.mulPow hd hτ n) (branchTest_of_qEff (hq n))
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and (ha.eventually_globallyGenerated_mul B⁻¹)).exists
  refine ⟨k,hk,?_⟩
  have hm := hk'.mul (hB k)
  rw [mul_assoc,inv_mul_cancel_left] at hm
  rwa [mul_pow]

private theorem integral_stratum {X : Scheme.{0}} {K : Set X} (hi : IsIrreducible K) :
    IsIntegral (boundaryIdeal K).subscheme := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  constructor
  · rw [(boundaryIdeal K).subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.irreducibleSpace_iff,
      ← isIrreducible_iff_irreducibleSpace,Scheme.IdealSheafData.range_subschemeι,
      coe_support_boundaryIdeal]
    exact hi.closure
  · unfold boundaryIdeal
    infer_instance

/-- The intrinsic condition can be phrased with the existing algebraic notion
of approximation. Irreducibility is used on the reduced stratum, not on `D`. -/
theorem generated_of_strata [Smooth Z.π] [IsProjective Z.π]
    (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ)
    (hp : ∀ K : Set Z.X, IsClosed K → IsIrreducible K → K ⊆ D → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap A)) :
    ∃ T : Z.X.Line, ∀ n : ℕ, (T * A ^ n).GloballyGenerated := by
  obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple Z.π
  refine generated_of_perturbations hd hc h hs hH.isAmple hH.globallyGenerated ?_
  intro n K hk hi hsub hinf
  have := integral_stratum hi
  have hb := (hH.isAmple.pull_affine (boundaryIdeal K).subschemeι).big
  rw [map_mul,map_pow]
  exact ((hp K hk hi hsub hinf).big_mul_pow hb n).qEff

open private remove_twist from DengSatSingular

/-- Necessity: the original analytic collars would already imply approximation
on the reduced structure of *every* irreducible closed subset, even away from
`D`. Only a cofinal set of exponents is needed in this direction. -/
theorem FixedCollars.approximable_stratum [Smooth Z.π] [IsProjective Z.π]
    {T : Z.X.Line} (hw : FixedCollars D A T)
    (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) {K : Set Z.X} (hi : IsIrreducible K) :
    Approximable ((boundaryIdeal K).subschemeι.lineMap A) := by
  obtain ⟨B,hB⟩ := global_good_of_neighbourhood hd hc h hs T
  obtain ⟨P,hP⟩ := simultaneous_twist Z
  let i := (boundaryIdeal K).subschemeι
  have : IsIntegral (onComponent (boundaryIdeal K)).X := integral_stratum hi
  apply remove_twist (Z := onComponent (boundaryIdeal K)) (A := i.lineMap A) (i.lineMap (P * B))
  intro N
  obtain ⟨n,hn,W,m,s,ho,hcov,hg⟩ := hw N
  have hgen := (hP _ (hB n (Nat.zero_lt_of_lt hn) W (fs s) ho (fun y ↦ hcov y)
    (fun y hy ↦ (hg y hy).good))).pull i
  rw [← mul_assoc,map_mul,map_pow] at hgen
  exact ⟨n,hn,approximable_of_qEff hgen.eff.qEff⟩

/-- Exact obstruction for the arbitrary-fixed-twist version of the collar
problem. Finite strata, smoothness of strata, and lifting hypotheses are absent. -/
theorem fixedCollars_iff_strata [Smooth Z.π] [IsProjective Z.π]
    (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) :
    (∃ T, FixedCollars D A T) ↔ ∀ K : Set Z.X, IsClosed K → IsIrreducible K → K ⊆ D →
        K.Infinite → Approximable ((boundaryIdeal K).subschemeι.lineMap A) := by
  constructor
  · rintro ⟨T,hw⟩ K _ hi _ _
    exact hw.approximable_stratum hd hc h hs hi
  · intro hp
    obtain ⟨T,hT⟩ := generated_of_strata hd hc h hs hp
    exact ⟨T,fixedCollars_of_generated hT D⟩

/-- The analytic collar criterion, with unspecified fixed twist, is neither
weaker nor stronger than independent intrinsic generation on the components. -/
theorem fixedCollars_iff_components [Smooth Z.π] [IsProjective Z.π]
    (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) {ι : Type} {I : ι → Z.X.IdealSheafData}
    (hI : ∀ x ∈ D, ∃ j, x ∈ (I j).support) :
    (∃ T, FixedCollars D A T) ↔ ∀ j, ∃ T : (I j).subscheme.Line, ∀ n : ℕ,
      (T * (I j).subschemeι.lineMap A ^ n).GloballyGenerated := by
  rw [← generated_iff_components hd hc h hs hI]
  constructor
  · exact fun hw ↦ generated_of_strata hd hc h hs ((fixedCollars_iff_strata hd hc h hs).mp hw)
  · rintro ⟨T,hT⟩
    exact ⟨T,fixedCollars_of_generated hT D⟩
end Perturb

section Slopes
variable {Z : SchFT ℂ} [IsProjective Z.π] {A : Z.X.Line}

/-- A cost `B ^ p` is allowed to grow, as long as `p / q` can be made
arbitrarily small. Neither ampleness of `B` nor a sequence with bounded gaps
is needed. Clearing `B` against `H` and then taking roots is uniform in `n`. -/
theorem generated_of_sublinear [Smooth Z.π] {B : Z.X.Line}
    (h : ∀ b : ℕ, ∃ p q : ℕ, b * p < q ∧ (B ^ p * A ^ q).GloballyGenerated) :
    ∃ T : Z.X.Line, ∀ n : ℕ, (T * A ^ n).GloballyGenerated := by
  obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple Z.π
  obtain ⟨k,hk⟩ := (hH.isAmple.eventually_globallyGenerated_mul B⁻¹).exists
  obtain ⟨P,hP⟩ := simultaneous_twist_of_powers Z
  refine ⟨P * H,fun n ↦ ?_⟩
  rw [mul_assoc]
  apply hP
  obtain ⟨p,q,hle,hg⟩ := h (n*k)
  have ht := (hk.pow p).mul hg
  rw [mul_pow,inv_pow,mul_assoc,inv_mul_cancel_left,← pow_mul] at ht
  have he := (hH.globallyGenerated.pow (q - n*k*p)).mul (ht.pow n)
  rw [mul_pow,← mul_assoc,← pow_mul,show k*p*n = n*k*p by ring,← pow_add,
    Nat.sub_add_cancel hle.le,pow_right_comm A q n,← mul_pow] at he
  exact ⟨q,Nat.zero_lt_of_lt hle,he⟩

/-- Different components may have different auxiliary lines, loss ratios
and cofinal sets of exponents. There is no simultaneous choice to make. -/
theorem fixedCollars_iff_snc_sublinear {D : Set Z.X} {ι : Type} {I : ι → Z.X.IdealSheafData}
    (hI : Z.π.SNC I) (hD : ∀ x, x ∈ D ↔ ∃ j, x ∈ (I j).support)
    {φ : Z.ratPt → ℝ} (h : ∀ y : Z.ratPt, y.val.support ∉ D →
      Good (frames (Z.holLine cxPt A)) φ y) (hs : SlowAtEdge D A φ) :
    (∃ T, FixedCollars D A T) ↔ ∀ j, ∃ B : (I j).subscheme.Line,
      ∀ b : ℕ, ∃ p q : ℕ, b * p < q ∧
        (B ^ p * (I j).subschemeι.lineMap A ^ q).GloballyGenerated := by
  have := hI.smooth
  have hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D := ⟨ι,I,hI,hD⟩
  rw [fixedCollars_iff_components hd.isClosed hd.isCartier h hs (fun x ↦ (hD x).mp)]
  constructor
  · intro ht j
    obtain ⟨T,hT⟩ := ht j
    exact ⟨T,fun b ↦ ⟨1,b+1,by simp,by simpa only [pow_one] using hT (b+1)⟩⟩
  · intro ht j
    obtain ⟨B,hB⟩ := ht j
    have : Smooth (onComponent (I j)).π := (Scheme.Hom.smoothIdeal_iff.mp (hI.smoothIdeal_mem j)).1
    have := IsProjective.of_isClosedImmersion (I j).subschemeι
    have : IsProjective (onComponent (I j)).π := IsProjective.comp (I j).subschemeι Z.π
    exact generated_of_sublinear (Z := onComponent (I j)) (A := (I j).subschemeι.lineMap A)
      (B := B) hB
end Slopes

section Prescribed
variable {Z : SchFT ℂ} {D : Set Z.X} {A H : Z.X.Line}

/-- Compactness turns pointwise sections regular along the whole closed set
into one finite family on an ambient neighbourhood. Neither the sections nor
their trivializations have to extend across the rest of the compactification. -/
theorem neighbourhood_generators (hd : IsClosed D) (L : Z.X.Line)
    (h : ∀ x ∈ D, ∃ s : Z.X.Raw, L.RegOn D s ∧ IsUnit (s x)) :
    ∃ (W : Set Z.ratPt) (m : ℕ) (s : Fin m → Z.ratPt → ℂ), IsOpen W ∧
      (∀ y : Z.ratPt, y.val.support ∈ D → y ∈ W) ∧
      ∀ y ∈ W, GeneratesNear (frames (Z.holLine cxPt L)) s y := by
  classical
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  choose t ht hu using fun x : D ↦ h x x.property
  obtain ⟨a,ha⟩ := hd.isCompact.elim_finite_subcover (fun x : D ↦ (Z.X.unitOpen (t x) : Set Z.X))
    (fun _ ↦ (Z.X.unitOpen _).isOpen) (fun x hx ↦ Set.mem_iUnion.mpr
      ⟨⟨x,hx⟩,(ht ⟨x,hx⟩ hx).mem_unitOpen.mpr (hu ⟨x,hx⟩)⟩)
  let e := Fintype.equivFin ↥a
  let s := fun i ↦ t (e.symm i).val
  let U : Set Z.X := {x | (∀ i, L.RegAt x (s i)) ∧ ∃ i, IsUnit (s i x)}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hr,i,hi⟩
    have hev : ∀ᶠ z in 𝓝 x, ∀ j, L.RegAt z (s j) := eventually_all.mpr fun j ↦ (hr j).eventually
    filter_upwards [hev,(Z.X.unitOpen (s i)).isOpen.mem_nhds ((hr i).mem_unitOpen.mpr hi)] with z hz hz'
    exact ⟨hz,i,Scheme.isUnit_of_mem_unitOpen hz'⟩
  refine ⟨{y : Z.ratPt | y.val.support ∈ U},_,fun i ↦ vals ((Z.π.anHolMap cxPt).rawMap (s i)),
    ho.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val),?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp (ha hy)
    refine ⟨fun _ ↦ ht _ hy,e ⟨x,hx⟩,?_⟩
    simpa only [s,Equiv.symm_apply_apply] using Scheme.isUnit_of_mem_unitOpen hxy
  · intro y hy
    obtain ⟨hr,i,hi⟩ := hy
    refine ⟨⟨i,?_⟩,?_⟩
    · simpa only [vals_hol,y.val.eval_ne_zero_iff] using hi
    · rintro _ ⟨u,hu,rfl⟩ j
      exact holAt_ratio ((Z.π.anHolMap cxPt).regAt_lineMap (hr j)) hu

/-- A local ample reserve pays for *any prescribed twist*. The degree and
section may vary from point to point. For each degree `d` the quotient `n/d`
pays for all `d` residue classes; compactness makes the threshold uniform. -/
theorem eventually_generated_along (hd : IsClosed D) (ha : H.IsAmple)
    (hp : ∀ x ∈ D, ∃ d : ℕ, 0 < d ∧ ∃ s : Z.X.Raw,
      (A ^ d / H).RegOn D s ∧ IsUnit (s x)) (T : Z.X.Line) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ D, ∃ s : Z.X.Raw,
      (T * A ^ n).RegOn D s ∧ IsUnit (s x) := by
  classical
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  choose d hpos s hr hu using fun x : D ↦ hp x x.property
  obtain ⟨a,hc⟩ := hd.isCompact.elim_finite_subcover (fun x : D ↦ (Z.X.unitOpen (s x) : Set Z.X))
    (fun _ ↦ (Z.X.unitOpen _).isOpen) (fun x hx ↦ Set.mem_iUnion.mpr
      ⟨⟨x,hx⟩,(hr ⟨x,hx⟩ hx).mem_unitOpen.mpr (hu ⟨x,hx⟩)⟩)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i ∈ a,
      (H ^ (n / d i) * (T * A ^ (n % d i))).GloballyGenerated := by
    apply a.finite_toSet.eventually_all.mpr
    intro i _
    have ht : Tendsto (fun n : ℕ ↦ n / d i) atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_ge_atTop (b*d i)] with n hn using (Nat.le_div_iff_mul_le (hpos i)).mpr hn
    have hh : ∀ᶠ q : ℕ in atTop, ∀ r : Fin (d i), (H ^ q * (T * A ^ r.val)).GloballyGenerated :=
      eventually_all.mpr fun r ↦ ha.eventually_globallyGenerated_mul _
    filter_upwards [ht.eventually hh] with n hn using hn ⟨n % d i,Nat.mod_lt n (hpos i)⟩
  filter_upwards [hev] with n hn
  intro x hx
  obtain ⟨i,hi,hix⟩ := Set.mem_iUnion₂.mp (hc hx)
  obtain ⟨t,ht,hu'⟩ := hn i hi x
  refine ⟨s i ^ (n / d i) * t,fun y hy ↦ ?_,?_⟩
  · have h := ((hr i hy).pow (n / d i)).mul (ht y)
    rw [div_pow,← mul_assoc,div_mul_cancel,← pow_mul,mul_left_comm,← pow_add,Nat.div_add_mod] at h
    exact h
  · rw [Pi.mul_apply,Pi.pow_apply]
    exact ((Scheme.isUnit_of_mem_unitOpen hix).pow _).mul hu'

/-- In particular the original, non-existential `Collars` follows with the
boundary line itself. This uses the local ample reserve, not just nefness. -/
theorem collars_of_ample_reserve (hd : IsClosed D) (ha : H.IsAmple)
    (hp : ∀ x ∈ D, ∃ d : ℕ, 0 < d ∧ ∃ s : Z.X.Raw,
      (A ^ d / H).RegOn D s ∧ IsUnit (s x)) : Collars D A := by
  intro N
  obtain ⟨n,hn,hg⟩ := ((eventually_gt_atTop N).and
    (eventually_generated_along hd ha hp (boundaryLine D))).exists
  exact ⟨n,hn,neighbourhood_generators hd _ hg⟩

/-- A second way to obtain the *specified* boundary twist. This version
requires a strict margin in the interior and on the reduced strata: the
weights and the tests concern `A ^ d / H`, not merely `A`. -/
theorem collars_of_strict_strata [Smooth Z.π] [IsProjective Z.π]
    (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (ha : H.IsAmple) {d : ℕ} (hd' : 0 < d) {φ : Z.ratPt → ℝ}
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt (A ^ d / H))) φ y)
    (hs : SlowAtEdge D (A ^ d / H) φ)
    (hp : ∀ K : Set Z.X, IsClosed K → IsIrreducible K → K ⊆ D → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap (A ^ d / H))) : Collars D A := by
  obtain ⟨T,hT⟩ := generated_of_strata hd hc h hs hp
  obtain ⟨m,hm⟩ := (ha.eventually_globallyGenerated_mul T⁻¹).exists
  have hg := (hm.mul (hT (m+1)))
  rw [mul_assoc,inv_mul_cancel_left,div_pow,← pow_mul,pow_succ H,
    ← mul_div_assoc,mul_div_mul_left_eq_div] at hg
  apply collars_of_ample_reserve hd ha
  intro x _
  obtain ⟨s,hr,hu⟩ := hg x
  exact ⟨d * (m+1),Nat.mul_pos hd' (Nat.succ_pos _),s,fun y _ ↦ hr y,hu⟩
end Prescribed

section Crossing
variable {Z : SchFT ℂ} {ι : Type} {A : Z.X.Line} {I : ι → Z.X.IdealSheafData}

/-- Scheme-theoretic intersection, with disconnected or empty intersections allowed. -/
abbrev crossIdeal (I : ι → Z.X.IdealSheafData) (s : Set ι) : Z.X.IdealSheafData :=
  ⨆ j : s, I j.val

/-- On `X_s` remove only the other labels, not the whole preimage of the boundary. -/
def deeper (I : ι → Z.X.IdealSheafData) (s : Set ι) : Set (crossIdeal I s).subscheme :=
  {x | ∃ j : ↥(sᶜ), x ∈ ((I j.val).comap (crossIdeal I s).subschemeι).support}

/-- Pull generators across the canonical comparison, without identifying the two
presentations of a scheme-theoretic intersection by definitional equality. -/
private theorem generated_on_subscheme {J : Z.X.IdealSheafData} {Y : Scheme.{0}}
    (i : Y ⟶ Z.X) (hi : J ≤ i.ker)
    (h : ∃ T : J.subscheme.Line, ∀ n : ℕ, (T * J.subschemeι.lineMap A ^ n).GloballyGenerated) :
    ∃ T : Y.Line, ∀ n : ℕ, (T * i.lineMap A ^ n).GloballyGenerated := by
  obtain ⟨T,hT⟩ := h
  have hk : J.subschemeι.ker ≤ i.ker := J.ker_subschemeι.le.trans hi
  let g := IsClosedImmersion.lift J.subschemeι i hk
  have he : g ≫ J.subschemeι = i := IsClosedImmersion.lift_fac _ _ _
  refine ⟨g.lineMap T,fun n ↦ ?_⟩
  have hg := (hT n).pull g
  rw [map_mul,map_pow] at hg
  rw [← he,Scheme.Hom.comp_lineMap]
  exact hg

private theorem generated_of_finite [Smooth Z.π] [IsProjective Z.π] (hf : Finite Z.X)
    (A : Z.X.Line) : ∃ T : Z.X.Line, ∀ n : ℕ, (T * A ^ n).GloballyGenerated := by
  have := IsProjective.isProper Z.π
  have hfin : (Set.univ : Set Z.ratPt).Finite := by
    simpa using (Set.finite_univ : (Set.univ : Set Z.X).Finite).preimage Z.support_injective.injOn
  obtain ⟨P,hP⟩ := simultaneous_twist Z
  refine ⟨P,fun n ↦ hP _ ?_⟩
  obtain ⟨s,hs⟩ := finite_reg (Z.holLine cxPt (A ^ n)) hfin
  exact good_of_generated fun y ↦ ⟨s,fun z ↦ (hs z (Set.mem_univ _)).1,(hs y (Set.mem_univ _)).2⟩

/-- Induction on the **actual SNC intersections**. Each weight lives on the
open stratum and need only grow slowly towards its own deeper crossings.
In particular no metric on the ambient line near the divisor is assumed, and
no compatibility between the weights on distinct strata is needed. -/
theorem generated_on_crossings [IsProjective Z.π] (hI : Z.π.SNC I)
    (hp : ∀ s : Set ι, s.Nonempty → Infinite (crossIdeal I s).subscheme →
      ∃ φ, (∀ y : (onComponent (crossIdeal I s)).ratPt, y.val.support ∉ deeper I s →
        Good (frames ((onComponent (crossIdeal I s)).holLine cxPt
          ((crossIdeal I s).subschemeι.lineMap A))) φ y) ∧
        SlowAtEdge (Z := onComponent (crossIdeal I s)) (deeper I s)
          ((crossIdeal I s).subschemeι.lineMap A) φ)
    (s : Set ι) (hne : s.Nonempty) :
    ∃ T : (crossIdeal I s).subscheme.Line, ∀ n : ℕ,
      (T * (crossIdeal I s).subschemeι.lineMap A ^ n).GloballyGenerated := by
  have := hI.finite
  revert hne
  apply wellFounded_gt.induction s
  intro s ih hne
  let J := crossIdeal I s
  let Y := onComponent J
  let R := fun j : ↥(sᶜ) ↦ (I j.val).comap J.subschemeι
  have hr : Y.π.SNC R := hI.stratum s J.ker_subschemeι
  have hd : OAI.NumberTheory.Vojta.Geometry.SNC Y.π (deeper I s) := ⟨_,R,hr,fun _ ↦ Iff.rfl⟩
  have : Smooth Y.π := hr.smooth
  have := IsProjective.of_isClosedImmersion J.subschemeι
  have : IsProjective Y.π := IsProjective.comp J.subschemeι Z.π
  rcases finite_or_infinite J.subscheme with hf|hf
  · exact generated_of_finite (Z := Y) hf _
  obtain ⟨φ,h,hs⟩ := hp s hne hf
  refine (generated_iff_components (Z := Y) (I := R) hd.isClosed hd.isCartier h hs
    (fun _ hx ↦ hx)).mpr fun j ↦ ?_
  let g := (R j).subschemeι
  have hk : crossIdeal I (insert j.val s) ≤ (g ≫ J.subschemeι).ker := by
    apply iSup_le
    rintro ⟨a,ha⟩
    rcases Set.mem_insert_iff.mp ha with rfl|ha
    · rw [← Scheme.IdealSheafData.comap_eq_bot_iff,Scheme.IdealSheafData.comap_comp,
        Scheme.IdealSheafData.comap_eq_bot_iff]
      exact (R j).ker_subschemeι.ge
    · exact (le_iSup (fun k : s ↦ I k.val) ⟨a,ha⟩).trans
        (J.ker_subschemeι.ge.trans (Scheme.Hom.le_ker_comp _ _))
  have hgen := generated_on_subscheme (A := A) (g ≫ J.subschemeι) hk
    (ih _ (Set.ssubset_insert j.property) (Set.insert_nonempty _ _))
  rw [Scheme.Hom.comp_lineMap] at hgen
  exact hgen

/-- In all dimensions only the finitely many positive-dimensional open SNC
strata require separate weights. Each power of the ambient line is generated
with the same twist. -/
theorem generated_of_snc_weights [IsProjective Z.π] (hI : Z.π.SNC I) {D : Set Z.X}
    (hD : ∀ x, x ∈ D ↔ ∃ j, x ∈ (I j).support)
    {φ : Z.ratPt → ℝ} (h : ∀ y : Z.ratPt, y.val.support ∉ D →
      Good (frames (Z.holLine cxPt A)) φ y) (hs : SlowAtEdge D A φ)
    (hp : ∀ s : Set ι, s.Nonempty → Infinite (crossIdeal I s).subscheme →
      ∃ ψ, (∀ y : (onComponent (crossIdeal I s)).ratPt, y.val.support ∉ deeper I s →
        Good (frames ((onComponent (crossIdeal I s)).holLine cxPt
          ((crossIdeal I s).subschemeι.lineMap A))) ψ y) ∧
        SlowAtEdge (Z := onComponent (crossIdeal I s)) (deeper I s)
          ((crossIdeal I s).subschemeι.lineMap A) ψ) :
    ∃ T : Z.X.Line, ∀ n : ℕ, (T * A ^ n).GloballyGenerated := by
  have := hI.smooth
  have hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D := ⟨ι,I,hI,hD⟩
  refine (generated_iff_components hd.isClosed hd.isCartier h hs (fun x ↦ (hD x).mp)).mpr
    fun j ↦ generated_on_subscheme (I j).subschemeι ?_
      (generated_on_crossings hI hp {j} (Set.singleton_nonempty _))
  rw [Scheme.IdealSheafData.ker_subschemeι]
  apply iSup_le
  rintro ⟨k,hk⟩
  obtain rfl := Set.mem_singleton_iff.mp hk
  exact le_rfl
end Crossing

section Surfaces
open TopologicalSpace

/-- On a surface a proper irreducible closed subset of a boundary curve is
finite. The argument works in the scheme topology, including generic points. -/
private theorem surface_eq {X : Type} [TopologicalSpace X] [T0Space X] [IrreducibleSpace X]
    (dim : topologicalKrullDim X ≤ 2) {K C : Set X} (hk : IsClosed K) (hi : IsIrreducible K)
    (hc : IsClosed C) (hj : IsIrreducible C) (hs : K ⊆ C) (hne : Cᶜ.Nonempty)
    (hinf : K.Infinite) : K = C := by
  let k : IrreducibleCloseds X := ⟨K,hi,hk⟩
  let c : IrreducibleCloseds X := ⟨C,hj,hc⟩
  let z : IrreducibleCloseds X := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ X,isClosed_univ⟩
  have hcz : c < z := lt_of_le_not_ge (show C ⊆ Set.univ from Set.subset_univ _)
    (fun h ↦ hne.elim fun x hx ↦ hx (h (Set.mem_univ x)))
  by_contra hne'
  have hkc : k < c := lt_of_le_not_ge (show k ≤ c from hs)
    (fun h ↦ hne' (Set.Subset.antisymm hs h))
  have hdim : Order.krullDim (IrreducibleCloseds X) < ↑(3 : ℕ) :=
    lt_of_le_of_lt dim (by norm_num)
  have hpoint (x : X) (hx : x ∈ K) : closure {x} = K := by
    let p : IrreducibleCloseds X := ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩
    have hpk : p ≤ k := closure_minimal (Set.singleton_subset_iff.mpr hx) hk
    refine Set.Subset.antisymm (show closure {x} ⊆ K from hpk) ?_
    by_contra hn
    have hp : p < k := lt_of_le_not_ge hpk hn
    let l : LTSeries (IrreducibleCloseds X) := ⟨3,![p,k,c,z],fun i ↦ by
      fin_cases i
      · exact hp
      · exact hkc
      · exact hcz⟩
    exact (lt_irrefl 3) (Order.krullDim_lt_coe_iff.mp hdim l)
  apply hinf
  suffices K.Subsingleton from this.finite
  intro x hx y hy
  exact (inseparable_iff_closure_eq.mpr ((hpoint x hx).trans (hpoint y hy).symm)).eq

variable {Z : SchFT ℂ} [IsProjective Z.π] [IsIntegral Z.X] {D : Set Z.X} {A : Z.X.Line}
    {φ : Z.ratPt → ℝ} {ι : Type} {I : ι → Z.X.IdealSheafData}

/-- On an SNC surface it suffices to establish *approximation*, not global
generation, on the finitely many individual boundary curves themselves. -/
theorem fixedCollars_of_surface (dim : topologicalKrullDim Z.X ≤ 2)
    (hI : Z.π.SNC I) (hir : ∀ j, IsIrreducible ((I j).support : Set Z.X))
    (hD : ∀ x, x ∈ D ↔ ∃ j, x ∈ (I j).support)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) (hp : ∀ j, Approximable ((I j).subschemeι.lineMap A)) :
    ∃ T, FixedCollars D A T := by
  have := hI.smooth
  have hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D := ⟨ι,I,hI,hD⟩
  apply (fixedCollars_iff_strata hd.isClosed hd.isCartier h hs).mpr
  intro K hk hi hsub hinf
  have hg := hi.isGenericPoint_genericPoint hk
  obtain ⟨j,hj⟩ := (hD _).mp (hsub hg.mem)
  have hK : K ⊆ (I j).support := fun _ hx ↦ (hg.specializes hx).mem_closed (I j).support.isClosed hj
  obtain ⟨x,hx⟩ := hd.dense_compl.nonempty
  have he := surface_eq dim hk hi (I j).support.isClosed (hir j) hK
    ⟨x,fun h ↦ hx ((hD x).mpr ⟨j,h⟩)⟩ hinf
  have := hI.reduced_label j
  have he' : boundaryIdeal K = I j := by
    have e : (⟨closure K,isClosed_closure⟩ : Closeds Z.X) = (I j).support :=
      SetLike.coe_injective (hk.closure_eq.trans he)
    exact (congrArg Scheme.IdealSheafData.vanishingIdeal e).trans
      (I j).vanishingIdeal_support_of_reduced
  rw [he']
  exact hp j
end Surfaces

namespace GramCover
variable {Z : SchFT ℂ} [Smooth Z.π] [IsProjective Z.π]
    {D : Set Z.X} {A : Z.X.Line} {r : ℕ} {ι : Type} {C : GramCover D A r ι}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X : Scheme.{0}} {E N : ModSh.{0,0,0} X.𝒪} {θ : E.Hom N} {S : E.Sub}
    {ρ : Z.ratPt → X.pt ℂ}

/-- The comparison used by `Interior.approximable`, with no neighbourhood
hypothesis. Only diagonal growth and intrinsic algebraic tests remain. -/
theorem Interior.fixedCollars_iff_strata (hi : C.Interior M θ S ρ) (hk : S ≤ θ.ker)
    (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier) (he : C.Diagonals) :
    (∃ T, FixedCollars D A T) ↔ ∀ K : Set Z.X, IsClosed K → IsIrreducible K → K ⊆ D →
      K.Infinite → Approximable ((boundaryIdeal K).subschemeι.lineMap A) :=
  SatSingular.fixedCollars_iff_strata hd hc (fun y hy ↦ (hi.gramAt hd y hy).good hk)
    (hi.slow hd (hi.entries he))

theorem Interior.approximable_of_strata [IsIntegral Z.X]
    (hi : C.Interior M θ S ρ) (hk : S ≤ θ.ker)
    (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier) (he : C.Diagonals)
    (hp : ∀ K : Set Z.X, IsClosed K → IsIrreducible K → K ⊆ D → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap A)) : Approximable A := by
  obtain ⟨_,hw⟩ := (hi.fixedCollars_iff_strata hk hd hc he).mpr hp
  exact hi.approximable hk hd hc he hw
end GramCover

#print axioms truncateNear
#print axioms extend_good_by_sections
#print axioms branchSections_finite
#print axioms branchSections_of_reg
#print axioms good_near_of_branches
#print axioms global_good_of_branches
#print axioms simultaneous_twist
#print axioms all_powers_of_progression
#print axioms generated_of_branches
#print axioms fixedCollars_of_generated
#print axioms fixedCollars_of_branches
#print axioms branchSections_of_restriction
#print axioms branchSections_of_qEff
#print axioms branchTest_of_qEff
#print axioms branchSections_of_generated
#print axioms branchTest_of_components
#print axioms generated_iff_components
#print axioms fixedCollars_of_snc
#print axioms generated_on_snc_of_weak
#print axioms branchTest_of_semiample
#print axioms Good.of_pow
#print axioms Good.mulPow
#print axioms SlowAtEdge.mulPow
#print axioms simultaneous_twist_of_powers
#print axioms generated_of_perturbations
#print axioms generated_of_strata
#print axioms FixedCollars.approximable_stratum
#print axioms fixedCollars_iff_strata
#print axioms fixedCollars_iff_components
#print axioms generated_of_sublinear
#print axioms fixedCollars_iff_snc_sublinear
#print axioms neighbourhood_generators
#print axioms eventually_generated_along
#print axioms collars_of_ample_reserve
#print axioms collars_of_strict_strata
#print axioms generated_on_crossings
#print axioms generated_of_snc_weights
#print axioms fixedCollars_of_surface
#print axioms GramCover.Interior.fixedCollars_iff_strata
#print axioms GramCover.Interior.approximable_of_strata

end Positive.Active.Deng.SatSingular

/-! ## The full boundary of the actual terminal saturated determinant -/
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel.MarkedGrading
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.SatSingular
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} {X : F.SectionModel (l+1)}
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} {h : PureFrameGrading.Compatible b G F.A F.q} {n : ℕ}
  (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}
local notation "hQ" => vb_of_split A.vb A.e
local notation "C₁" => gradingOfBlocks A.Q hQ A.θ
local notation "hL" => le_of_eq (And.left (gradingOfBlocks_spec A.Q hQ A.θ))
local notation "hB" => gradingOfBlocks_last_vb A.Q hQ A.θ
local notation "i₁" => A.initial hu
local notation "hi₁" => A.nonzero hu
local notation "D₁" => X.T.lastSatDet C₁ i₁ hi₁ hL hB
local notation "R₁" => X.T.lastRank C₁ i₁ hi₁ hL hB
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C₁) i₁ hi₁
local notation "θ₁" => Chain.θ (Chain.ofGrading C₁) k₁
local notation "j₁" => X.T.lastInclusion C₁ i₁ hi₁ hL hB
local notation "S₁" => saturation (ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁)
local notation "F₁" => frames (X.T.B.Z.holLine cxPt D₁⁻¹)
local notation "Δ₁" => X.T.B.μ.hom ⁻¹' X.W.edge
local notation "J₁" => X.T.B.boundary.J

/-- This is a test on the actual SNC labels of the sheet, including unselected
ones, and on the dual of the saturated determinant (not of the image). -/
theorem gram_fixedCollars_iff_components {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals) :
    (∃ T, FixedCollars Δ₁ D₁⁻¹ T) ↔ ∀ j, ∃ T : (J₁ j).subscheme.Line, ∀ k : ℕ,
      (T * (J₁ j).subschemeι.lineMap D₁⁻¹ ^ k).GloballyGenerated := by
  have hd := X.T.B.full_snc.isClosed
  have hk := X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB
  exact fixedCollars_iff_components hd X.T.B.full_snc.isCartier
    (fun y hy ↦ (hi.gramAt hd y hy).good hk) (hi.slow hd (hi.entries he))
    (fun x ↦ (X.T.B.boundary.support x).mp)

theorem block_of_gram_components {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : ∀ j, ∃ T : (J₁ j).subscheme.Line, ∀ k : ℕ,
      (T * (J₁ j).subschemeι.lineMap D₁⁻¹ ^ k).GloballyGenerated) : X.BlockDet := by
  obtain ⟨_,hw⟩ := (A.gram_fixedCollars_iff_components hu C hi he).mpr hp
  exact A.block_of_gram_cover hu C hi he hw

theorem block_of_gram_strata {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : ∀ K : Set X.T.B.Z.X, IsClosed K → IsIrreducible K → K ⊆ Δ₁ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap D₁⁻¹)) : X.BlockDet :=
  A.block_of_sat hu (hi.approximable_of_strata (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB)
    X.T.B.full_snc.isClosed X.T.B.full_snc.isCartier he hp)

theorem block_of_gram_surface {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (dim : topologicalKrullDim X.T.B.Z.X ≤ 2)
    (hp : ∀ j, Approximable ((J₁ j).subschemeι.lineMap D₁⁻¹)) : X.BlockDet := by
  have hd := X.T.B.full_snc.isClosed
  have hk := X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB
  have hsnc : X.T.B.Z.π.SNC J₁ := X.T.B.μ.over ▸ X.T.B.boundary.hs
  obtain ⟨_,hw⟩ := fixedCollars_of_surface (D := Δ₁) dim hsnc X.T.B.boundary.irred
    X.T.B.boundary.support (fun y hy ↦ (hi.gramAt hd y hy).good hk) (hi.slow hd (hi.entries he)) hp
  exact A.block_of_gram_cover hu C hi he hw

/-- The SNC induction for the actual line `D₁⁻¹`. There are no arbitrary
closed subvarieties or extension maps to specify. On the open part of each
positive-dimensional intersection, only the relative weight and growth
towards the remaining labels are used. -/
theorem block_of_gram_crossings {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : ∀ s, Set.Nonempty s → Infinite (crossIdeal J₁ s).subscheme →
      ∃ ψ, (∀ y : (onComponent (crossIdeal J₁ s)).ratPt, y.val.support ∉ deeper J₁ s →
        Good (frames ((onComponent (crossIdeal J₁ s)).holLine cxPt
          ((crossIdeal J₁ s).subschemeι.lineMap D₁⁻¹))) ψ y) ∧
        SlowAtEdge (Z := onComponent (crossIdeal J₁ s)) (deeper J₁ s)
          ((crossIdeal J₁ s).subschemeι.lineMap D₁⁻¹) ψ) : X.BlockDet := by
  have hd := X.T.B.full_snc.isClosed
  have hk := X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB
  have hsnc : X.T.B.Z.π.SNC J₁ := X.T.B.μ.over ▸ X.T.B.boundary.hs
  obtain ⟨T,hT⟩ := generated_of_snc_weights (D := Δ₁) hsnc X.T.B.boundary.support
    (fun y hy ↦ (hi.gramAt hd y hy).good hk) (hi.slow hd (hi.entries he)) hp
  exact A.block_of_gram_cover hu C hi he (fixedCollars_of_generated hT Δ₁)

#print axioms gram_fixedCollars_iff_components
#print axioms block_of_gram_components
#print axioms block_of_gram_strata
#print axioms block_of_gram_surface
#print axioms block_of_gram_crossings

end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
