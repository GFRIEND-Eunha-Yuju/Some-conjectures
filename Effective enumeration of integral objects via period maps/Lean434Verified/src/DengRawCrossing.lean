import SNCChart
import DengLogFrameVB

/-! # SNC crossing charts with a single raw logarithmic coframe

Complete the specified, ordered normal equations before passing to the analytic chart.
The added coordinates can be represented by units of the raw ring. Thus neither block
needs a translation, and the logarithmic coframe is valid on the whole chart source.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors

namespace Positive.OrderComparison.Arc
open Positive.Active.Deng.BlockRead

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4800
set_option maxHeartbeats 2500000

variable {Y : SchFT ℂ} {E : Set Y.X} {ι : Type} {I : ι → Y.X.IdealSheafData}
  {n d : ℕ} {x : Y.ratPt}

/-- The extra factors in another generator of the same regular principal ideal are units. -/
private theorem completion_units {R : Type} [CommRing R] {κ : Type} [Fintype κ]
    {a : R} (t : κ → R) (ha : a ∈ R⁰)
    (he : Ideal.span {a} = Ideal.span {a * ∏ j, t j}) (j : κ) : IsUnit (t j) := by
  have hm : a ∈ Ideal.span {a * ∏ j, t j} := by
    rw [← he]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm
  have hu : (∏ j, t j) ∣ (1 : R) := by
    refine ⟨c, (mul_cancel_left_mem_nonZeroDivisors ha).mp ?_⟩
    rw [mul_one, ← mul_assoc]
    exact hc
  exact isUnit_of_dvd_unit ((Finset.dvd_prod_of_mem t (Finset.mem_univ j)).trans hu) isUnit_one

/-- Complete fixed raw equations cutting out the boundary. The normal representatives
are retained as functions, not just as centre germs. Only regularity is local: the
new representatives can be chosen to be units even in the raw ring. -/
theorem exists_raw_log_completion (w : Fin n → Y.X.Raw)
    (hw : ∀ i, Y.X.RegAt x.val.support (w i))
    (hc : Y.π.Coord x.val.support (fun i ↦ w i x.val.support))
    (hp : (boundaryIdeal E).stalk x.val.support = Ideal.span {∏ i, w i x.val.support}) :
    ∃ (d : ℕ) (w' : Fin (n + d) → Y.X.Raw), x ∈ logFrameLocus E w' ∧
      (∀ i : Fin n, w' (i.castAdd d) = w i) ∧ ∀ j : Fin d, IsUnit (w' (Fin.natAdd n j)) := by
  classical
  obtain ⟨κ, hκ, t, ht⟩ := extends_logChart hc hp
  have ha : (∏ i, w i x.val.support) ∈ (Y.X.Os x.val.support)⁰ :=
    Submonoid.prod_mem _ fun i _ ↦ ht.regular (Sum.inl i)
  have he := hp.symm.trans ht.eqn
  rw [Fintype.prod_sum_type] at he
  choose u hu eu using fun j ↦ exists_unit_frame (1 : Y.X.Line) (completion_units t ha he j)
  let d := Fintype.card κ
  let b : Fin d ≃ κ := (Fintype.equivFin κ).symm
  let w' : Fin (n + d) → Y.X.Raw := Fin.append w (fun j ↦ (u (b j)).val)
  have h₁ (i : Fin n) : w' (i.castAdd d) = w i := Fin.append_left ..
  have h₂ (j : Fin d) : w' (Fin.natAdd n j) = (u (b j)).val := Fin.append_right ..
  refine ⟨d, w', ⟨?_, ?_⟩, h₁, fun j ↦ by rw [h₂]; exact (u (b j)).isUnit⟩
  · intro k
    refine Fin.addCases ?_ ?_ k
    · intro i
      rw [h₁]
      exact hw i
    · intro j
      rw [h₂]
      exact LineBundle.RegAt.scheme (hu (b j))
  · let r : Fin (n + d) ≃ Fin n ⊕ κ :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) b)
    convert ht.reindex r using 1
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simp [r, h₁]
    · intro j
      simp [r, h₂, eu]

/-- Split a raw logarithmic chart in the order `castAdd`, `natAdd`. -/
theorem holIsoAt_raw_split {w' : Fin (n + d) → Y.X.Raw} (hx : x ∈ logFrameLocus E w') :
    HolIsoAt (fun y : Y.ratPt ↦ ((fun i : Fin n ↦ y.val.eval (w' (i.castAdd d))),
      fun j : Fin d ↦ y.val.eval (w' (Fin.natAdd n j)))) x := by
  have split (v : Cn (n + d)) : HolIsoAt (fun z : Cn (n + d) ↦
      ((fun i : Fin n ↦ z (i.castAdd d)), fun j : Fin d ↦ z (Fin.natAdd n j))) v := by
    refine ⟨(RegAt.pi fun _ ↦ regAt_apply _).prodMk (RegAt.pi fun _ ↦ regAt_apply _),
      fun p ↦ Fin.append p.1 p.2, regAt_pi.mpr ?_, .of_forall ?_, .of_forall ?_⟩
    · intro k
      refine Fin.addCases ?_ ?_ k
      · intro i
        simp only [Fin.append_left]
        exact regAt_fst.apply i
      · intro j
        simp only [Fin.append_right]
        exact regAt_snd.apply j
    · intro z
      funext k
      refine Fin.addCases ?_ ?_ k <;> simp
    · intro p
      exact Prod.ext (funext (Fin.append_left p.1 p.2)) (funext (Fin.append_right p.1 p.2))
  exact (split _).comp (holIsoAt_logFrame w' hx)

/-- `snc_coordinates` with the *same* raw representatives in the logarithmic coframe.
The active enumeration is prescribed. Both coordinate offsets are zero; the evaluation
identities even hold on the total functions underlying the chart. Regularity, the frame
property and identification of the individual components hold on its source. -/
theorem snc_coordinates_raw (x : Y.ratPt) (hs : Y.π.SNC I)
    (hE : ∀ y, y ∈ E ↔ ∃ i, y ∈ (I i).support)
    (σ : Fin n ≃ Scheme.Hom.active x.val.support I) :
    ∃ (w : Fin n → Y.X.Raw) (d : ℕ) (e : Analytic.Chart Y.ratPt ((Fin n → ℂ) × Cn d))
      (w' : Fin (n + d) → Y.X.Raw),
      x ∈ e.source ∧ (e x).1 = 0 ∧
      (∀ i, Y.X.RegAt x.val.support (w i) ∧
        (I (σ i)).stalk x.val.support = Ideal.span {w i x.val.support}) ∧
      (∀ y i, (e y).1 i = y.val.eval (w i)) ∧
      (∀ y ∈ e.source, y.val.support ∉ E ↔ ∀ i, (e y).1 i ≠ 0) ∧
      x ∈ logFrameLocus E w' ∧
      (∀ y i, (e y).1 i = y.val.eval (w' (i.castAdd d))) ∧
      (∀ y j, (e y).2 j = y.val.eval (w' (Fin.natAdd n j))) ∧
      (∀ i : Fin n, w' (i.castAdd d) = w i) ∧
      (∀ j : Fin d, IsUnit (w' (Fin.natAdd n j))) ∧
      e.source ⊆ logFrameLocus E w' ∧ (∀ y j, (e y).2 j ≠ 0) ∧
      ∀ y ∈ e.source, ∀ i, y.val.support ∈ (I (σ i)).support ↔ (e y).1 i = 0 := by
  classical
  have := hs.finite
  let := Fintype.ofFinite ι
  have hD : SNC Y.π E := ⟨ι, I, hs, hE⟩
  obtain ⟨u, hu⟩ := (hs.sncAt x.val.support).exists_raw
  obtain ⟨hc, hr, -⟩ := hu.self_of_nhds
  let w : Fin n → Y.X.Raw := u ∘ σ
  have hp : (boundaryIdeal E).stalk x.val.support = Ideal.span {∏ i, w i x.val.support} := by
    rw [boundaryIdeal_eq_prod hs hE,
      stalk_prod_active I (z := fun i ↦ u i x.val.support) (fun i ↦ (hr i).2),
      ← σ.prod_comp (fun i ↦ u i x.val.support)]
    rfl
  obtain ⟨d, w', hlog, h₁, h₂⟩ := exists_raw_log_completion (x := x) w
    (fun i ↦ (hr (σ i)).1) (hc.reindex σ) hp
  let F (y : Y.ratPt) : (Fin n → ℂ) × Cn d :=
    (fun i ↦ y.val.eval (w' (i.castAdd d)), fun j ↦ y.val.eval (w' (Fin.natAdd n j)))
  have hF : HolIsoAt F x := holIsoAt_raw_split hlog
  have heq (y : Y.ratPt) (i : Fin n) : (F y).1 i = y.val.eval (w i) :=
    congrArg y.val.eval (h₁ i)
  have ht : Tendsto (fun y : Y.ratPt ↦ y.val.support) (𝓝 x) (𝓝 x.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto x
  have near : ∀ᶠ y in 𝓝 x, (∀ i, y.val.support ∈ (I (σ i)).support ↔ (F y).1 i = 0) ∧
      (y.val.support ∉ E ↔ ∀ i, (F y).1 i ≠ 0) := by
    filter_upwards [ht.eventually hu] with y hy
    have eq (i : Fin n) : y.val.support ∈ (I (σ i)).support ↔ (F y).1 i = 0 := by
      rw [heq, (I (σ i)).mem_support_iff_stalk_ne_top, (hy.2.1 (σ i)).2,
        Ne, Ideal.span_singleton_eq_top, ← y.val.eval_ne_zero_iff, not_ne_iff]
      rfl
    refine ⟨eq, fun h i hi ↦ h ((hE _).mpr ⟨σ i, (eq i).mpr hi⟩), ?_⟩
    intro h hyE
    obtain ⟨i, hi⟩ := (hE _).mp hyE
    obtain ⟨k, hk⟩ := σ.surjective ⟨i, hy.2.2 i hi⟩
    exact h k ((eq k).mp (by rw [hk]; exact hi))
  obtain ⟨e, hx, he, hsub⟩ := hF.exists_chart_subset
    (inter_mem ((isOpen_logFrameLocus hD w').mem_nhds hlog) near)
  refine ⟨w, d, e, w', hx, ?_⟩
  rw [he]
  exact ⟨funext fun i ↦ (near.self_of_nhds.1 i).mp (σ i).property,
    fun i ↦ hr (σ i), heq, fun _ hy ↦ (hsub hy).2.2, hlog,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, h₁, h₂, fun _ hy ↦ (hsub hy).1,
    fun y j ↦ ((h₂ j).map y.val.eval).ne_zero, fun _ hy ↦ (hsub hy).2.1⟩

#print axioms exists_raw_log_completion
#print axioms holIsoAt_raw_split
#print axioms snc_coordinates_raw

end Positive.OrderComparison.Arc
