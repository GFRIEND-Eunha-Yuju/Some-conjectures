import DengFilteredTransport

/-! # Boundary bases for the analytic sheaf of filtered readings

Use one finite list of weight-zero columns. On the open complement, coordinates of
locally liftable functions need only be given locally; fibrewise independence glues
these choices. An inverse estimate in one reduced equation at the original centre
suffices. We move a *fixed* sub-polar bound, not an intersection over all exponents.
Scalar SNC removal then gives the coefficients in the ambient analytic local ring,
also at crossings. No metric, coordinates or trivialization on the divisor are used.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng.FilteredReadings
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}

private theorem punctured_near {P : OffOn D U → Prop} (h : ∀ᶠ p in punctOn D y U, P p) :
    ∀ᶠ z in 𝓝 y, ∀ᶠ p in punctOn D z U, P p := by
  simp only [punctOn, punct, comap_comap, away, eventually_comap] at h ⊢
  exact eventually_nhds_nhdsWithin.mpr h

private theorem punctured_locally {P : OffOn D U → Prop} (h : ∀ᶠ p in punctOn D y U, P p) :
    ∀ᶠ p in punctOn D y U, ∀ᶠ q in 𝓝 p, P q := by
  filter_upwards [((punct_nhds D y).comp (punctOn_val D y U)).eventually (punctured_near h)]
    with p hp
  rw [← punctOn_eq_nhds_off]
  exact hp

/-- Keep the same local generator, hence literally the same radius, near the centre. -/
private theorem radius_near (a : Equation D y) :
    ∀ᶠ z in 𝓝 y, ∃ b : Equation D z, b.radius = a.radius := by
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have eg := ((boundaryIdeal D).fg.fgAt y.val.support).eventually_eq
    (fgAt_span_singleton a.regular) a.gen
  have ts : Tendsto (fun z : Y.ratPt ↦ z.val.support) (𝓝 y) (𝓝 y.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto y
  filter_upwards [ts.eventually a.regular.eventually, ts.eventually eg] with z hreg hgen
  exact ⟨⟨a.a, hreg, hgen⟩, rfl⟩

/-- Spend half of the gap to a pole on the measured section. The inverse bound
need not be a norm on the whole storage space, nor be given for every equation. -/
private theorem remove_coordinate (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (a : Equation D y) {t : OffOn D U → ℂ} {R m : OffOn D U → ℝ}
    (ht : ∀ᶠ p in punctOn D y U, HolAt t p)
    (hm : Slow (punctOn D y U) (fun p ↦ a.radius p.val.val) m)
    (hm₀ : ∀ p, 0 ≤ m p) (he : ∀ᶠ p in punctOn D y U, ‖t p‖ ≤ R p * m p)
    (hb : ∃ α B : ℝ, α < 1 ∧ 0 < B ∧
      ∀ᶠ p in punctOn D y U, R p ≤ B * a.radius p.val.val ^ (-α)) :
    ∃! u : HolOs y, ∀ᶠ p in punctOn D y U, u.rep p.val.val = t p := by
  obtain ⟨α, B, hα, hB, hR⟩ := hb
  obtain ⟨A, hA, hA'⟩ := hm ((1 - α) / 2) (half_pos (sub_pos.mpr hα))
  have hr : ∀ᶠ p in punctOn D y U, 0 < a.radius p.val.val :=
    (punctOn_val D y U).eventually ((punct_val D y).eventually (a.pos hD.isClosed))
  have hprod : ∀ᶠ p in punctOn D y U,
      ‖t p‖ ≤ B * A * a.radius p.val.val ^ (-(α + (1 - α) / 2)) := by
    filter_upwards [he, hr, hR, hA'] with p hp hpos hRp hAp
    refine (hp.trans (mul_le_mul hRp hAp (hm₀ p)
      (mul_nonneg hB.le (Real.rpow_nonneg hpos.le _)))).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add hpos, neg_add]
  apply existsUnique_offOn_snc hD hU hy ht
  intro b
  obtain ⟨K, hK, hk⟩ := offOn_subpolar_change hD.isClosed a b (f := fun p ↦ ‖t p‖)
    (mul_pos hB hA) hprod
  exact ⟨α + (1 - α) / 2, K, by linarith, hK, hk⟩

variable {ι E H : Type} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {C : FilteredReadings D U ι E H} {s : OffOn D U → E}
    {κ : Type*} [Fintype κ] {v : κ → OffOn D U → E} {R : κ → OffOn D U → ℝ}

/-- A test at an *off-divisor* point. Only locally liftable functions are tested,
the coordinates may depend on the point, and the estimate is only at that point. -/
def LiftCoordinatesAt (C : FilteredReadings D U ι E H) (v : κ → OffOn D U → E)
    (R : κ → OffOn D U → ℝ) (p : OffOn D U) : Prop :=
  ∀ s, (∀ᶠ q in 𝓝 p, C.LiftAt s q) → ∃ t : κ → OffOn D U → ℂ,
    (∀ i, HolAt (t i) p) ∧ (∀ᶠ q in 𝓝 p, ∑ i, t i q • v i q = s q) ∧
    ∀ i, ‖t i p‖ ≤ R i p * ‖C.metric p (s p)‖

/-- The local punctured coordinate functions agree wherever the columns are
independent. No global choice of holomorphic coordinates is needed as input. -/
private theorem glue_coordinates (hs : C.Weight s y)
    (hi : ∀ᶠ p in punctOn D y U, LinearIndependent ℂ (fun i ↦ v i p))
    (hc : ∀ᶠ p in punctOn D y U, C.LiftCoordinatesAt v R p) :
    ∃ t : κ → OffOn D U → ℂ, ∀ᶠ p in punctOn D y U,
      (∀ i, HolAt (t i) p) ∧ (∑ i, t i p • v i p = s p) ∧
      ∀ i, ‖t i p‖ ≤ R i p * ‖C.metric p (s p)‖ := by
  have hlocal := (hc.and (punctured_locally hs.1)).mono fun _ h ↦ h.1 s h.2
  obtain ⟨t, ht⟩ := Filter.skolem.mp hlocal
  refine ⟨fun i p ↦ t p i p, ?_⟩
  filter_upwards [punctured_locally (hi.and ht)] with p hp
  obtain ⟨hh, he, hb⟩ := hp.self_of_nhds.2
  refine ⟨fun i ↦ (hh i).congr ?_, he.self_of_nhds, hb⟩
  filter_upwards [hp, he] with q hq heq
  exact Fintype.linearIndependent_iffₛ.mp hq.1 (fun j ↦ t p j q) (fun j ↦ t q j q)
    (heq.trans hq.2.2.1.self_of_nhds.symm) i

/-- Independence on the punctured open and injectivity of scalar restriction give
uniqueness over the local ring, not just after taking a value or measuring a vector. -/
theorem boundary_coefficients_eq (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (hi : ∀ᶠ p in punctOn D y U, LinearIndependent ℂ (fun i ↦ v i p))
    {u w : κ → HolOs y} (he : ∀ᶠ p in punctOn D y U,
      ∑ i, (u i).rep p.val.val • v i p = ∑ i, (w i).rep p.val.val • v i p) : u = w := by
  funext i
  apply punctureHom_injective hD hU hy
  apply Germ.coe_eq.mpr
  filter_upwards [hi, he] with p hp hep
  exact Fintype.linearIndependent_iffₛ.mp hp (fun j ↦ (u j).rep p.val.val)
    (fun j ↦ (w j).rep p.val.val) hep i

/-- Every weight-zero representative has a unique tuple of ambient holomorphic germs.
Only the inverse coordinate estimate needs a growth bound, and only in `a`. -/
theorem Weight.existsUnique_boundary_expansion (hs : C.Weight s y)
    (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U) (a : Equation D y)
    (hi : ∀ᶠ p in punctOn D y U, LinearIndependent ℂ (fun i ↦ v i p))
    (hc : ∀ᶠ p in punctOn D y U, C.LiftCoordinatesAt v R p)
    (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧
      ∀ᶠ p in punctOn D y U, R i p ≤ B * a.radius p.val.val ^ (-α)) :
    ∃! u : κ → HolOs y, ∀ᶠ p in punctOn D y U, ∑ i, (u i).rep p.val.val • v i p = s p := by
  obtain ⟨t, ht⟩ := glue_coordinates hs hi hc
  have hu (i : κ) : ∃! u : HolOs y, ∀ᶠ p in punctOn D y U, u.rep p.val.val = t i p :=
    remove_coordinate hD hU hy a (ht.mono fun _ h ↦ h.1 i) (hs.2.self_of_nhds a)
      (fun _ ↦ norm_nonneg _) (ht.mono fun _ h ↦ h.2.2 i) (hb i)
  choose u hu' using fun i ↦ (hu i).exists
  have he : ∀ᶠ p in punctOn D y U, ∑ i, (u i).rep p.val.val • v i p = s p := by
    filter_upwards [ht, eventually_all.mpr hu'] with p hp hp'
    exact (Finset.sum_congr rfl fun i _ ↦ congrArg (· • v i p) (hp' i)).trans hp.2.1
  refine ⟨u, he, fun w hw ↦ boundary_coefficients_eq hD hU hy hi ?_⟩
  filter_upwards [hw, he] with p hwp hep using hwp.trans hep.symm

/-- The actual column sections form a basis of the filtered stalk at an SNC centre. -/
theorem basis_of_boundary (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U) (a : Equation D y)
    (hv : ∀ i, C.Weight (v i) y)
    (hi : ∀ᶠ p in punctOn D y U, LinearIndependent ℂ (fun i ↦ v i p))
    (hc : ∀ᶠ p in punctOn D y U, C.LiftCoordinatesAt v R p)
    (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧
      ∀ᶠ p in punctOn D y U, R i p ≤ B * a.radius p.val.val ^ (-α)) :
    ∃ b : Module.Basis κ (HolOs y) (C.stalk y), ∀ i, b i = C.sectionOf (v i) y := by
  let w (i : κ) := C.sectionOf (v i) y
  have hlin : LinearIndependent (HolOs y) w := by
    refine Fintype.linearIndependent_iffₛ.mpr fun u t he i ↦ ?_
    have h := congrArg Subtype.val he
    dsimp only [w] at h
    rw [sectionOf_sum_val hv, sectionOf_sum_val hv] at h
    exact congrFun (boundary_coefficients_eq hD hU hy hi (u := u) (w := t) (Germ.coe_eq.mp h)) i
  have hspan : ⊤ ≤ Submodule.span (HolOs y) (Set.range w) := by
    intro g _
    obtain ⟨s, hs, hg⟩ := g.property
    obtain ⟨u, hu, -⟩ := hs.existsUnique_boundary_expansion hD hU hy a hi hc hb
    apply (Submodule.mem_span_range_iff_exists_fun (HolOs y)).mpr
    exact ⟨u, Subtype.ext ((sectionOf_sum_val hv u).trans ((Germ.coe_eq.mpr hu).trans hg))⟩
  exact ⟨Module.Basis.mk hlin hspan, Module.Basis.mk_apply hlin hspan⟩

/-- The *same* sections are bases throughout a neighbourhood. Each row may have
its own exponent and bound; only finitely many estimates have to be moved. -/
theorem basis_near_boundary (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U) (a : Equation D y)
    (hv : ∀ i, C.Weight (v i) y)
    (hi : ∀ᶠ p in punctOn D y U, LinearIndependent ℂ (fun i ↦ v i p))
    (hc : ∀ᶠ p in punctOn D y U, C.LiftCoordinatesAt v R p)
    (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧
      ∀ᶠ p in punctOn D y U, R i p ≤ B * a.radius p.val.val ^ (-α)) :
    ∀ᶠ z in 𝓝 y, ∃ b : Module.Basis κ (HolOs z) (C.stalk z),
      ∀ i, b i = C.sectionOf (v i) z := by
  have hw : ∀ᶠ z in 𝓝 y, ∀ i, C.Weight (v i) z :=
    eventually_all.mpr fun i ↦ (hv i).eventually
  have hnear : ∀ᶠ z in 𝓝 y, ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧
      ∀ᶠ p in punctOn D z U, R i p ≤ B * a.radius p.val.val ^ (-α) := by
    refine eventually_all.mpr fun i ↦ ?_
    obtain ⟨α, B, hα, hB, h⟩ := hb i
    exact (punctured_near h).mono fun _ hz ↦ ⟨α, B, hα, hB, hz⟩
  filter_upwards [hU.mem_nhds hy, hw, punctured_near hi, punctured_near hc, hnear, radius_near a]
    with z hz hwz hiz hcz hbz haz
  obtain ⟨b, he⟩ := haz
  refine basis_of_boundary hD hU hz b hwz hiz hcz ?_
  rw [he]
  exact hbz

/-- A strictly sub-polar inverse estimate in a single equation suffices for
local freeness of the analytic module sheaf, including at intersections. -/
theorem freeAt_of_boundary_subpolar (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (a : Equation D y) (hv : ∀ i, C.Weight (v i) y)
    (hi : ∀ᶠ p in punctOn D y U, LinearIndependent ℂ (fun i ↦ v i p))
    (hc : ∀ᶠ p in punctOn D y U, C.LiftCoordinatesAt v R p)
    (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧
      ∀ᶠ p in punctOn D y U, R i p ≤ B * a.radius p.val.val ^ (-α)) :
    C.toMod.FreeAt y κ :=
  ModSh.freeAt_iff_basis.mpr ⟨fun i ↦ C.sectionOf (v i), fun i ↦ (hv i).regAt_sectionOf,
    basis_near_boundary hD hU hy a hv hi hc hb⟩

/-- Subpower inverse bounds are only tested at `y`, not at every nearby centre. -/
theorem freeAt_of_boundary (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U) (a : Equation D y)
    (hv : ∀ i, C.Weight (v i) y)
    (hi : ∀ᶠ p in punctOn D y U, LinearIndependent ℂ (fun i ↦ v i p))
    (hc : ∀ᶠ p in punctOn D y U, C.LiftCoordinatesAt v R p)
    (hb : ∀ i, Slow (punctOn D y U) (fun p ↦ a.radius p.val.val) (R i)) :
    C.toMod.FreeAt y κ := by
  refine freeAt_of_boundary_subpolar hD hU hy a hv hi hc fun i ↦ ?_
  obtain ⟨B, hB, h⟩ := hb i (1 / 2) (by norm_num)
  exact ⟨1 / 2, B, by norm_num, hB, h⟩

/-- A lower bound for the measured synthesis operator gives independence as
well as all coordinate bounds. Only the local holomorphic coordinate test of
`freeAt_of_expansion` is needed on the complement. -/
theorem freeAt_of_boundary_inverse (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (a : Equation D y) (hv : ∀ i, C.Weight (v i) y)
    (hc : ∀ᶠ p in punctOn D y U, ∀ s, (∀ᶠ q in 𝓝 p, C.LiftAt s q) →
      ∃ t : κ → OffOn D U → ℂ, (∀ i, HolAt (t i) p) ∧ ∀ᶠ q in 𝓝 p, ∑ i, t i q • v i q = s q)
    {K : OffOn D U → ℝ} (hinv : ∀ᶠ p in punctOn D y U, ∀ u : κ → ℂ,
      ‖u‖ ≤ K p * ‖∑ i, u i • C.metric p (v i p)‖)
    (hb : Slow (punctOn D y U) (fun p ↦ a.radius p.val.val) K) :
    C.toMod.FreeAt y κ := by
  have hK : ∀ᶠ p in punctOn D y U, ∀ u : κ → ℂ,
      ‖u‖ ≤ K p * ‖C.metric p (∑ i, u i • v i p)‖ := by
    simpa only [map_sum, map_smul] using hinv
  refine freeAt_of_boundary (R := fun _ ↦ K) hD hU hy a hv ?_ ?_ (fun _ ↦ hb)
  · filter_upwards [hK] with p hp
    refine Fintype.linearIndependent_iff.mpr fun u hu i ↦ ?_
    have h := hp u
    rw [hu, map_zero, norm_zero, mul_zero] at h
    exact congrFun (norm_le_zero_iff.mp h) i
  filter_upwards [hc, hK] with p hp hkp s hs
  obtain ⟨t, ht, he⟩ := hp s hs
  refine ⟨t, ht, he, fun i ↦ ?_⟩
  have h := (norm_le_pi_norm (fun j ↦ t j p) i).trans (hkp (fun j ↦ t j p))
  rw [he.self_of_nhds] at h
  exact h

/-- With measured dual functionals it suffices to check pointwise membership in
the span for lift values and holomorphy of the scalar readings. Neither a local
expansion nor holomorphic dependence of the duals on the ambient space is assumed. -/
theorem freeAt_of_boundary_dual [DecidableEq κ] (hD : SNC Y.π D) (hU : IsOpen U)
    (hy : y ∈ U) (a : Equation D y) (hv : ∀ i, C.Weight (v i) y)
    {d : κ → OffOn D U → H →L[ℂ] ℂ}
    (hd : ∀ᶠ p in punctOn D y U, ∀ i j, d i p (C.metric p (v j p)) = if i = j then 1 else 0)
    (hspan : ∀ᶠ p in punctOn D y U, ∀ s, C.LiftAt s p →
      s p ∈ Submodule.span ℂ (Set.range fun i ↦ v i p))
    (hhol : ∀ᶠ p in punctOn D y U, ∀ s, C.LiftAt s p →
      ∀ i, HolAt (fun q ↦ d i q (C.metric q (s q))) p)
    (hb : ∀ i, Slow (punctOn D y U) (fun p ↦ a.radius p.val.val) (fun p ↦ ‖d i p‖)) :
    C.toMod.FreeAt y κ := by
  have hread : ∀ᶠ p in punctOn D y U, ∀ (u : κ → ℂ) i,
      d i p (C.metric p (∑ j, u j • v j p)) = u i := by
    filter_upwards [hd] with p hp u i
    rw [map_sum]
    simp only [map_smul]
    exact dualFrame_eval (v := fun j ↦ C.metric p (v j p)) (d := fun j ↦ d j p) hp u i
  refine freeAt_of_boundary (R := fun i p ↦ ‖d i p‖) hD hU hy a hv ?_ ?_ hb
  · filter_upwards [hread] with p hp
    refine Fintype.linearIndependent_iff.mpr fun u hu i ↦ ?_
    rw [← hp u i, hu, map_zero, map_zero]
  filter_upwards [punctured_locally (hread.and hspan), hhol] with p hp hh s hs
  refine ⟨fun i q ↦ d i q (C.metric q (s q)), hh s hs.self_of_nhds, ?_,
    fun i ↦ (d i p).le_opNorm _⟩
  filter_upwards [hp, hs] with q hq hsq
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hq.2 s hsq)
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hu
  rw [← hu, hq.1 u i]

end Positive.Active.Deng.FilteredReadings
end
