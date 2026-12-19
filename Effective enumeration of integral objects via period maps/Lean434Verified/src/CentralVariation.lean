import PeriodRank

/-!
# Analytic frames for the centralizer filtration

Work in a fixed flat chart. The holomorphic objects are the filtration steps.
The Hodge splitting, which may involve conjugation, supplies rank information.
-/

noncomputable section
open Filter Topology Set Module
open Q478.Hodge Q478.Hodge.HodgeGrading
namespace Q478.Twelve.CentralVariation

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {X V C : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C] {x : X}

/-- A normalized local change of ambient coordinates with analytic inverse. -/
def FrameAt (F : X → Submodule ℂ V) (x : X) : Prop :=
  ∃ A : X → V →L[ℂ] V, A x = 1 ∧ AnalyticAt ℂ A x ∧
    AnalyticAt ℂ (fun y ↦ Ring.inverse (A y)) x ∧
    ∀ᶠ y in 𝓝 x, IsUnit (A y) ∧ (F x).map (A y).toLinearMap = F y

variable {F : X → Submodule ℂ V}

omit [FiniteDimensional ℂ V] in
private theorem inj {A : V →L[ℂ] V} (hu : IsUnit A) : Function.Injective A.toLinearMap := by
  have hi : Function.LeftInverse (Ring.inverse A : V →L[ℂ] V) A :=
    fun v ↦ DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) v
  exact hi.injective

/-- Extend a basis by sections and keep a fixed complement unchanged. An upper
bound alone suffices because the transported basis remains independent. -/
theorem frame_of_sections
    (hs : ∀ v ∈ F x, ∃ s : X → V, AnalyticAt ℂ s x ∧
      (∀ᶠ y in 𝓝 x, s y ∈ F y) ∧ s x = v)
    (hr : ∀ᶠ y in 𝓝 x, finrank ℂ (F y) ≤ finrank ℂ (F x)) : FrameAt F x := by
  let b := Module.finBasis ℂ (F x)
  choose s ha hm he using fun i ↦ hs (b i).val (b i).property
  obtain ⟨R, hR⟩ := (F x).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ h ↦ Subtype.ext h))
  let L : (Fin (finrank ℂ (F x)) → V) →ₗ[ℂ] V →L[ℂ] V :=
    { toFun := fun w ↦ LinearMap.toContinuousLinearMap ((b.constr ℂ w).comp R)
      map_add' := by intros; ext v; simp
      map_smul' := by intros; ext v; simp }
  let T := fun y ↦ L (fun i ↦ s i y)
  have ht : AnalyticAt ℂ T x :=
    ((LinearMap.toContinuousLinearMap L).analyticAt _).comp (AnalyticAt.pi ha)
  let A := fun y ↦ 1 + (T y - T x)
  have hA : AnalyticAt ℂ A x := analyticAt_const.add (ht.sub analyticAt_const)
  have h1 : A x = 1 := by simp [A]
  have hu : IsUnit (A x) := h1.symm ▸ isUnit_one
  have hi : AnalyticAt ℂ Ring.inverse (A x) := analyticAt_inverse hu.unit
  have hev : ∀ᶠ y in 𝓝 x, IsUnit (A y) := hA.continuousAt (Units.isOpen.mem_nhds hu)
  have hb (y : X) (i) : T y (b i).val = s i y := by
    change b.constr ℂ _ (R ((F x).subtype (b i))) = _
    rw [show R ((F x).subtype (b i)) = b i from DFunLike.congr_fun hR (b i), b.constr_basis]
  refine ⟨A, h1, hA, hi.comp hA, ?_⟩
  filter_upwards [hev, hr, eventually_all.mpr hm] with y hy hry hmy
  refine ⟨hy, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    let w : F x := ⟨v, hv⟩
    change A y ((F x).subtype w) ∈ F y
    rw [← b.sum_repr w, map_sum, map_sum]
    refine (F y).sum_mem fun i _ ↦ ?_
    rw [map_smul, map_smul]
    apply Submodule.smul_mem
    change A y (b i).val ∈ F y
    simp only [A, add_apply, one_apply_eq_self, sub_apply, hb, he, add_sub_cancel]
    exact hmy i
  · rw [← (Submodule.equivMapOfInjective (A y).toLinearMap (inj hy) (F x)).finrank_eq]
    exact hry

/-- Any prescribed basis extends on one open neighbourhood, with every vector
analytic throughout that neighbourhood. -/
theorem FrameAt.basis (h : FrameAt F x) {ι : Type} (b : Basis ι ℂ (F x)) :
    ∃ (U : Set X) (s : ι → X → V), IsOpen U ∧ x ∈ U ∧
      (∀ i, AnalyticOnNhd ℂ (s i) U ∧ s i x = (b i).val) ∧
      ∀ y ∈ U, ∃ c : Basis ι ℂ (F y), ∀ i, (c i).val = s i y := by
  obtain ⟨A, h1, ha, _, hm⟩ := h
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (ha.eventually_analyticAt.and hm)
  refine ⟨U, fun i y ↦ A y (b i).val, ho, hx, fun i ↦ ⟨fun y hy ↦ ?_, ?_⟩, ?_⟩
  · exact ((ContinuousLinearMap.apply ℂ V (b i).val).analyticAt _).comp (hU hy).1
  · simp only [h1, one_apply_eq_self]
  · intro y hy
    obtain ⟨hu, he⟩ := (hU hy).2
    let e : V ≃ₗ[ℂ] V := LinearEquiv.ofLinearMap (A y).toLinearMap
      (Ring.inverse (A y)).toLinearMap
      (congrArg ContinuousLinearMap.toLinearMap (Ring.mul_inverse_cancel _ hu))
      (congrArg ContinuousLinearMap.toLinearMap (Ring.inverse_mul_cancel _ hu))
    refine ⟨b.map (e.ofSubmodules (F x) (F y) he), fun i ↦ ?_⟩
    rw [Basis.map_apply]; rfl

/-- Conjugate a fixed retraction by the analytic frame. -/
theorem FrameAt.projection (h : FrameAt F x) :
    ∃ P : X → V →L[ℂ] V, AnalyticAt ℂ P x ∧ ∀ᶠ y in 𝓝 x, LinearMap.IsProj (F y) (P y) := by
  obtain ⟨A, _, ha, hi, hm⟩ := h
  obtain ⟨R, hR⟩ := (F x).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ h ↦ Subtype.ext h))
  let Q := LinearMap.toContinuousLinearMap ((F x).subtype.comp R)
  refine ⟨fun y ↦ A y * Q * Ring.inverse (A y), (ha.mul analyticAt_const).mul hi, ?_⟩
  filter_upwards [hm] with y hy
  rw [← hy.2]
  refine ⟨fun v ↦ ⟨Q (Ring.inverse (A y) v), (R _).property, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have he : Ring.inverse (A y) (A y v) = v := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hy.1) v
  have hr : R v = ⟨v, hv⟩ := DFunLike.congr_fun hR ⟨v,hv⟩
  change A y (Q (Ring.inverse (A y) (A y v))) = A y v
  rw [he, show Q v = v from congrArg Subtype.val hr]

/-- A projector gives a frame, even for a zero-dimensional step. -/
theorem frame_of_projection {P : X → V →L[ℂ] V} (ha : AnalyticAt ℂ P x)
    (hp : ∀ᶠ y in 𝓝 x, LinearMap.IsProj (F y) (P y)) : FrameAt F x := by
  apply frame_of_sections _ ((Positive.HodgeAdapter.rank_germ ha.continuousAt hp).mono
    fun _ h ↦ h.le)
  intro v hv
  exact ⟨fun y ↦ P y v, ((ContinuousLinearMap.apply ℂ V v).analyticAt _).comp ha,
    hp.mono fun _ h ↦ h.map_mem _, hp.self_of_nhds.map_id v hv⟩

section General

open PeriodRank Positive.HodgeAdapter
variable {D : X → HodgeGrading ℂ V} {H : Set (V →ₗ[ℂ] V)}

/-- Continuous lifts of homogeneous vectors control all ranks. Holomorphic lifts
are needed only for the upper filtration. -/
theorem step_projections (hs : HasSectionsAt (fun y ↦ (D y).step) x)
    (hc : PieceSections D x) (p : ℤ) :
    ∃ R : X → V →L[ℂ] V, AnalyticAt ℂ R x ∧ ∀ᶠ y in 𝓝 x,
      LinearMap.IsProj ((D y).step p) (R y) := by
  have hr := ranks_germ D (x := x) fun i ↦ continuousAt_trace LinearMap.id
    Function.injective_id (fun y ↦ (D y).proj i) (hc.continuousAt_proj i)
  exact (frame_of_sections (F := fun y ↦ (D y).step p) (hs p)
    (hr.mono fun y hy ↦ (step_rank_eq (D y) (D x) hy p).le)).projection

/-- Fixed operators only need to preserve the summands in a neighbourhood.
Outside the germ we can use the grading at the base point. -/
theorem central_projections_germ (e : C ≃ₗ[ℂ] commutant H)
    (hp : ∀ᶠ y in 𝓝 x, ∀ g ∈ H, ∀ i v, v ∈ (D y).piece i → g v ∈ (D y).piece i)
    (hR : ∀ p, ∃ R : X → V →L[ℂ] V, AnalyticAt ℂ R x ∧
      ∀ᶠ y in 𝓝 x, LinearMap.IsProj ((D y).step p) (R y)) (r : ℤ) :
    ∃ P : X → C →L[ℂ] C, AnalyticAt ℂ P x ∧ ∀ᶠ y in 𝓝 x,
      LinearMap.IsProj (centralFil e (D y).step r) (P y) := by
  classical
  let good := fun y ↦ ∀ g ∈ H, ∀ i v, v ∈ (D y).piece i → g v ∈ (D y).piece i
  let B := fun y ↦ if good y then D y else D x
  have he : B =ᶠ[𝓝 x] D := hp.mono fun y hy ↦ ite_eq_left hy
  have hb (y) : ∀ g ∈ H, ∀ i v, v ∈ (B y).piece i → g v ∈ (B y).piece i := by
    unfold B
    split
    · next h => exact h
    · exact hp.self_of_nhds
  have hB (p : ℤ) : ∃ R : X → V →L[ℂ] V, AnalyticAt ℂ R x ∧
      ∀ᶠ y in 𝓝 x, LinearMap.IsProj ((B y).step p) (R y) := by
    obtain ⟨R, ha, hm⟩ := hR p
    refine ⟨R, ha, ?_⟩
    filter_upwards [he, hm] with y hy hm'
    rwa [hy]
  obtain ⟨P, ha, hm⟩ := analytic_centralGrading_projections B hb e hB r
  refine ⟨P, ha, ?_⟩
  filter_upwards [hm, he] with y hy hey
  rw [centralGrading_step, hey, ← Submodule.comap_comp] at hy
  exact hy

/-- The centralizer filtration in arbitrary weights, with no projector or
rank input and no horizontality assumption. -/
theorem central_frame (e : C ≃ₗ[ℂ] commutant H)
    (hp : ∀ᶠ y in 𝓝 x, ∀ g ∈ H, ∀ i v, v ∈ (D y).piece i → g v ∈ (D y).piece i)
    (hs : HasSectionsAt (fun y ↦ (D y).step) x) (hc : PieceSections D x) (r : ℤ) :
    FrameAt (fun y ↦ centralFil e (D y).step r) x := by
  obtain ⟨P, ha, hm⟩ := central_projections_germ e hp (step_projections hs hc) r
  exact frame_of_projection ha hm

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS in
/-- In a positive polarized chart the usual lift hypotheses suffice. -/
theorem positive_frame {M : Model V} {f : X → Fil V} {U : Set X}
    (hH : H ⊆ fixing M f U) (hu : U ∈ 𝓝 x) (hp : ∀ᶠ y in 𝓝 x, M.Positive (f y))
    (hh : Horizontal f x) (r : ℤ) :
    FrameAt (fun y ↦ centralFil (toCommutant H) (f y) r) x := by
  obtain ⟨P, ha, hm⟩ := ((transfer_at (toCommutant H) hH hu hp hh).2.2 r).2
  exact frame_of_projection ha hm

end General

section Charts
set_option synthInstance.maxHeartbeats 300000
open LegendreProduct LegendreProduct.PolarizedOrbit PeriodLocal PeriodFrames PeriodHodge
variable {S : Set X} {n : ℕ} {f : X → PeriodTarget n} (P : Patches (flags f) S)

/-- The fixed normed model for the centralizer in flat coordinates. -/
def chartFil (i : S) (y : X) : ℤ → Submodule ℂ (normedCommutant (operators P i)) :=
  Positive.HodgeAdapter.centralFil (toCommutant (operators P i)) (P.F i y).val

theorem chartFil_eq (i a : S) (ha : a ∈ P.U i) (r : ℤ) :
    chartFil P i a.val r = ((chartGrading P i a ha).step r).comap
      (toCommutant (operators P i)).toLinearMap := by
  rw [chart_step, ← Submodule.comap_comp]
  rfl

/-- The actual period chart supplies all required sections and preservation. -/
theorem chart_frame (i a : S) (ha : a ∈ P.U i) (r : ℤ) :
    FrameAt (fun y ↦ chartFil P i y r) a.val := by
  have hs := ((flags_sol_iff f).mp (P.sol i a ha)).1
  have he : (fun y ↦ (grading (P.F i y)).step) = (fun y ↦ (P.F i y).val) :=
    funext fun _ ↦ funext (grading_step _)
  have hm : HasSectionsAt (fun y ↦ (grading (P.F i y)).step) a.val := by rw [he]; exact hs
  have hp : ∀ᶠ y in 𝓝 a.val, ∀ g ∈ operators P i, ∀ j v,
      v ∈ (grading (P.F i y)).piece j → g v ∈ (grading (P.F i y)).piece j := by
    have ho := P.baseOpen.isOpenMap_subtype_val _ (P.op i)
    filter_upwards [ho.eventually_mem (show a.val ∈ Subtype.val '' P.U i from ⟨a,ha,rfl⟩)] with y hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact preserves P i z hz
  have h := central_frame (toCommutant (operators P i)) hp hm (PeriodRank.sections_of_period hs) r
  simp only [show ∀ y, (grading (P.F i y)).step = (P.F i y).val from fun y ↦ congrFun he y] at h
  exact h

end Charts

section Simultaneous

/-- One holomorphic automorphism on one open set simultaneously trivializes
all integer steps. In particular it respects all inclusions between them. -/
def FlagFrameAt (G : X → ℤ → Submodule ℂ V) (x : X) : Prop :=
  ∃ (U : Set X) (A : X → V →L[ℂ] V), IsOpen U ∧ x ∈ U ∧ A x = 1 ∧
    AnalyticOnNhd ℂ A U ∧ AnalyticOnNhd ℂ (fun y ↦ Ring.inverse (A y)) U ∧
    ∀ y ∈ U, IsUnit (A y) ∧ ∀ r, (G x r).map (A y).toLinearMap = G y r

variable {G : X → ℤ → Submodule ℂ V}

/-- Assemble the moving maps on the finitely many homogeneous components of
the base fibre. Only that one fibre needs a splitting. -/
theorem flagFrame_of_steps (D : HodgeGrading ℂ V) (hd : D.step = G x)
    (hg : ∀ᶠ y in 𝓝 x, Antitone (G y)) (hf : ∀ i, FrameAt (fun y ↦ G y i) x) :
    FlagFrameAt G x := by
  choose T h1 ha _ hm using hf
  obtain ⟨s, hs⟩ := D.sum_proj
  obtain ⟨a, n, hbot, htop⟩ := D.step_bounds
  rw [hd] at hbot htop
  let A := fun y ↦ ∑ i ∈ s, T i y * LinearMap.toContinuousLinearMap (D.proj i)
  have hA : AnalyticAt ℂ A x := Finset.analyticAt_fun_sum _ fun i _ ↦
    (ha i).mul analyticAt_const
  have he : A x = 1 := by
    ext v
    simp only [A, sum_apply, h1, mul_apply_eq_comp, one_apply_eq_self]
    exact hs v
  have hu : IsUnit (A x) := he.symm ▸ isUnit_one
  have hi : AnalyticAt ℂ Ring.inverse (A x) := analyticAt_inverse hu.unit
  have hev : ∀ᶠ y in 𝓝 x, IsUnit (A y) := hA.continuousAt (Units.isOpen.mem_nhds hu)
  have hmem := (eventually_all_finset (s ∪ Finset.Icc a (a+n))).mpr fun i _ ↦ hm i
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (hA.eventually_analyticAt.and
    ((hi.comp hA).eventually_analyticAt.and (hev.and (hg.and hmem))))
  refine ⟨U, A, ho, hx, he, fun _ hy ↦ (hU hy).1, fun _ hy ↦ (hU hy).2.1, ?_⟩
  intro y hy
  obtain ⟨hyu, hgy, hmy⟩ := (hU hy).2.2
  dsimp only at hmy
  have hr (i : ℤ) (hi : a ≤ i) (hi' : i ≤ a+n) :
      finrank ℂ (G y i) = finrank ℂ (G x i) := by
    obtain ⟨ht, ht'⟩ := hmy i (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hi, hi'⟩))
    rw [← ht']
    exact (Submodule.equivMapOfInjective _ (inj ht) _).finrank_eq.symm
  refine ⟨hyu, fun r ↦ Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    change A y v ∈ G y r
    rw [← hd] at hv
    unfold A
    rw [sum_apply]
    refine (G y r).sum_mem fun i his ↦ ?_
    change T i y (D.proj i v) ∈ G y r
    rcases le_or_gt r i with hri | hri
    · apply hgy hri
      rw [← (hmy i (Finset.mem_union_left _ his)).2]
      exact ⟨D.proj i v, by rw [← hd]; exact D.piece_le_step le_rfl (D.proj_mem i v), rfl⟩
    · rw [D.proj_below hri hv, map_zero]
      exact zero_mem _
  · rw [← (Submodule.equivMapOfInjective (A y).toLinearMap (inj hyu) (G x r)).finrank_eq]
    by_cases hl : r < a
    · apply Submodule.finrank_mono
      exact le_trans le_top (hbot ▸ hg.self_of_nhds hl.le : (⊤ : Submodule ℂ V) ≤ G x r)
    by_cases hh : a+n < r
    · have h := Submodule.finrank_mono (hgy hh.le)
      rw [hr _ (by omega) le_rfl, htop] at h
      exact h.trans (Submodule.finrank_mono bot_le)
    exact (hr r (by omega) (by omega)).le

omit [FiniteDimensional ℂ V] in
/-- The splitting in flat coordinates has exactly the pulled back filtration. -/
theorem pull_step {W : Type} [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W)
    (D : HodgeGrading ℂ W) (r : ℤ) :
    (PeriodHodge.pullGrading e D).step r = (D.step r).comap e.toLinearMap := by
  let B := PeriodHodge.pullGrading e D
  apply le_antisymm
  · exact iSup₂_le fun j hj w hw ↦ D.piece_le_step hj hw
  · have h : D.step r ≤ (B.step r).comap e.symm.toLinearMap := by
      refine iSup₂_le fun j hj w hw ↦ B.piece_le_step hj ?_
      change e (e.symm w) ∈ D.piece j
      rwa [e.apply_symm_apply]
    intro w hw
    have he : e.symm (e w) ∈ B.step r := h hw
    rwa [e.symm_apply_apply] at he

end Simultaneous

section Applications
open Positive.HodgeAdapter
variable {D : X → HodgeGrading ℂ V} {H : Set (V →ₗ[ℂ] V)}

omit [FiniteDimensional ℂ C] [FiniteDimensional ℂ V] in
private theorem anti (e : C ≃ₗ[ℂ] commutant H) {f : ℤ → Submodule ℂ V} (h : Antitone f) :
    Antitone (centralFil e f) := by
  intro i j hij v hv p w hw
  exact h (add_le_add_right hij p) (hv p w hw)

/-- The entire centralizer flag is analytically trivial, in arbitrary weights. -/
theorem central_flagFrame (e : C ≃ₗ[ℂ] commutant H)
    (hp : ∀ᶠ y in 𝓝 x, ∀ g ∈ H, ∀ i v, v ∈ (D y).piece i → g v ∈ (D y).piece i)
    (hs : HasSectionsAt (fun y ↦ (D y).step) x) (hc : PeriodRank.PieceSections D x) :
    FlagFrameAt (fun y ↦ centralFil e (D y).step) x := by
  refine flagFrame_of_steps (PeriodHodge.pullGrading e
    ((D x).centralGrading hp.self_of_nhds)) ?_
    (Eventually.of_forall fun y ↦ anti e (D y).step_antitone) (central_frame e hp hs hc)
  funext r
  rw [pull_step, centralGrading_step, ← Submodule.comap_comp]
  rfl

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS in
/-- The positive polarized lift yields a simultaneous frame, Griffiths
transversality, and equality of the invisible tangent subspaces. -/
theorem positive_variation {M : Model V} {f : X → Fil V} {U : Set X}
    (hH : H ⊆ fixing M f U) (hu : U ∈ 𝓝 x) (hp : ∀ᶠ y in 𝓝 x, M.Positive (f y))
    (hh : Horizontal f x) :
    let c := fun y ↦ centralFil (toCommutant H) (f y)
    FlagFrameAt c x ∧ Horizontal c x ∧ invisible c x = invisible f x := by
  obtain ⟨F, he, hF⟩ := fixed_flags hp hu hH
  have h := transfer_at (toCommutant H) hH hu hp hh
  refine ⟨?_, h.1, h.2.1⟩
  refine flagFrame_of_steps (PeriodHodge.pullGrading (toCommutant H)
    ((grading (F x)).centralGrading (hF x))) ?_ (hp.mono fun y hy ↦ anti _ hy.anti)
    (positive_frame hH hu hp hh)
  funext r
  rw [pull_step, central_step (toCommutant H) hF, he.self_of_nhds]

end Applications

section Period
open LegendreProduct LegendreProduct.PolarizedOrbit PeriodLocal PeriodFrames PeriodHodge
set_option synthInstance.maxHeartbeats 300000
variable {S : Set X} {n : ℕ} {f : X → PeriodTarget n} (P : Patches (flags f) S)

/-- No regularity or rank data beyond the period patch and membership. -/
theorem chart_flagFrame (i a : S) (ha : a ∈ P.U i) :
    FlagFrameAt (chartFil P i) a.val := by
  refine flagFrame_of_steps (pullGrading (toCommutant (operators P i))
    (chartGrading P i a ha)) ?_ ?_ (chart_frame P i a ha)
  · funext r
    rw [pull_step, chartFil_eq P i a ha]
  · refine Eventually.of_forall fun y ↦ anti _ ?_
    rw [← show (grading (P.F i y)).step = (P.F i y).val from funext (grading_step _)]
    exact (grading _).step_antitone

end Period

section Splitting

/-- Local analytic splitting of the filtered bundle, normalized to the given
splitting at the centre. The moving grading need not be the orthogonal one. -/
def SplitAt (G : X → ℤ → Submodule ℂ V) (D : HodgeGrading ℂ V) (x : X) : Prop :=
  ∃ (U : Set X) (Q : ℤ → X → V →L[ℂ] V), IsOpen U ∧ x ∈ U ∧
    (∀ i, AnalyticOnNhd ℂ (Q i) U ∧ (Q i x).toLinearMap = D.proj i) ∧
    ∀ y ∈ U, ∃ B : HodgeGrading ℂ V, B.step = G y ∧
      ∀ i, (Q i y).toLinearMap = B.proj i

/-- Conjugating the fixed spectral projectors gives a compatible family of
holomorphic projectors onto representatives of the associated graded. -/
theorem FlagFrameAt.split {G : X → ℤ → Submodule ℂ V} (h : FlagFrameAt G x)
    (D : HodgeGrading ℂ V) (hd : D.step = G x) : SplitAt G D x := by
  obtain ⟨U, A, ho, hx, h1, ha, hi, hm⟩ := h
  let Q := fun i y ↦ A y * LinearMap.toContinuousLinearMap (D.proj i) * Ring.inverse (A y)
  refine ⟨U, Q, ho, hx, fun i ↦ ⟨fun y hy ↦ ?_, ?_⟩, ?_⟩
  · exact ((ha y hy).mul analyticAt_const).mul (hi y hy)
  · simp [Q, h1]
  intro y hy
  obtain ⟨hu, he⟩ := hm y hy
  let e : V ≃ₗ[ℂ] V := LinearEquiv.ofLinearMap (Ring.inverse (A y)).toLinearMap
    (A y).toLinearMap (congrArg ContinuousLinearMap.toLinearMap (Ring.inverse_mul_cancel _ hu))
    (congrArg ContinuousLinearMap.toLinearMap (Ring.mul_inverse_cancel _ hu))
  let B := PeriodHodge.pullGrading e D
  refine ⟨B, ?_, ?_⟩
  · funext r
    unfold B
    rw [pull_step, hd, ← he r]
    ext v
    change e v ∈ G x r ↔ ∃ w ∈ G x r, e.symm w = v
    constructor
    · exact fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩
    · rintro ⟨w, hw, rfl⟩
      rwa [e.apply_symm_apply]
  · intro i
    apply B.ext_on_pieces
    intro j v hv
    change e.symm (D.proj i (e v)) = B.proj i v
    rw [D.proj_piece i j (e v) hv, B.proj_piece i j v hv]
    split
    · exact e.symm_apply_apply v
    · exact map_zero e.symm

omit [FiniteDimensional ℂ V] in
/-- Local analytic sections through every vector of every filtration step. -/
theorem FlagFrameAt.sections {G : X → ℤ → Submodule ℂ V} (h : FlagFrameAt G x) :
    HasSectionsAt G x := by
  obtain ⟨U, A, ho, hx, h1, ha, _, hm⟩ := h
  intro r v hv
  refine ⟨fun y ↦ A y v, ((ContinuousLinearMap.apply ℂ V v).analyticAt _).comp (ha x hx),
    ?_, by simp only [h1, one_apply_eq_self]⟩
  filter_upwards [ho.eventually_mem hx] with y hy
  rw [← (hm y hy).2 r]
  exact ⟨v, hv, rfl⟩

end Splitting

section PeriodVariation
open LegendreProduct LegendreProduct.PolarizedOrbit PeriodLocal PeriodFrames PeriodHodge
set_option synthInstance.maxHeartbeats 300000
variable {S : Set X} {n : ℕ} {f : X → PeriodTarget n} (P : Patches (flags f) S)

/-- For the period chart itself we obtain sections, Griffiths transversality
and an analytic splitting extending the given fibre decomposition. -/
theorem chart_variation (i a : S) (ha : a ∈ P.U i) :
    HasSectionsAt (chartFil P i) a.val ∧ HorizontalAt (chartFil P i) a.val ∧
    SplitAt (chartFil P i) (pullGrading (toCommutant (operators P i))
      (chartGrading P i a ha)) a.val := by
  have h := chart_flagFrame P i a ha
  refine ⟨h.sections, ?_, h.split _ ?_⟩
  · have hs := ((flags_sol_iff f).mp (P.sol i a ha)).1
    exact horizontalAt_endStep (horizontal (P.F i) a.val) hs
      ((commutant (operators P i)).subtype.comp (toCommutant (operators P i)).toLinearMap)
  · funext r
    rw [pull_step, chartFil_eq P i a ha]

variable [CompleteSpace X]

/-- Flat coordinates restricted to one step of the complexified stalk. -/
def stalkCoord (i a : S) (ha : a ∈ P.U i) (r : ℤ) :
    (stalkGrading P i a ha).step r ≃ₗ[ℂ] chartFil P i a.val r :=
  let M := (endStep (P.f i a).val r).comap (commutant (operators P i)).subtype
  ((LinearEquiv.ofEq _ _ (stalk_step P i a ha r)).trans
    ((flat P i a ha).ofSubmodule' M)).trans
      ((toCommutant (operators P i)).ofSubmodule' M).symm

/-- An arbitrary basis in the actual stalk extends to a local basis. Its
coordinates are analytic on an open subset of the ambient complex chart. -/
theorem stalk_basis (i a : S) (ha : a ∈ P.U i) (r : ℤ) {ι : Type}
    (b : Basis ι ℂ ((stalkGrading P i a ha).step r)) :
    ∃ (U : Set X) (s : ι → X → normedCommutant (operators P i)), IsOpen U ∧ a.val ∈ U ∧
      U ⊆ Subtype.val '' P.U i ∧
      (∀ j, AnalyticOnNhd ℂ (s j) U ∧ s j a.val = (stalkCoord P i a ha r (b j)).val) ∧
      ∀ (y : S) (hy : y ∈ P.U i), y.val ∈ U →
        ∃ c : Basis ι ℂ ((stalkGrading P i y hy).step r),
          ∀ j, (stalkCoord P i y hy r (c j)).val = s j y.val := by
  obtain ⟨U, s, ho, hx, hs, hb⟩ := (chart_frame P i a ha r).basis (b.map (stalkCoord P i a ha r))
  have hop := P.baseOpen.isOpenMap_subtype_val _ (P.op i)
  refine ⟨U ∩ (Subtype.val '' P.U i), s, ho.inter hop, ⟨hx, a, ha, rfl⟩,
    inter_subset_right, fun j ↦ ⟨fun y hy ↦ (hs j).1 y hy.1, ?_⟩, ?_⟩
  · simpa only [Basis.map_apply] using (hs j).2
  · intro y hy hU
    obtain ⟨c, hc⟩ := hb y.val hU.1
    refine ⟨c.map (stalkCoord P i y hy r).symm, fun j ↦ ?_⟩
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
    exact hc j

end PeriodVariation
end Q478.Twelve.CentralVariation
