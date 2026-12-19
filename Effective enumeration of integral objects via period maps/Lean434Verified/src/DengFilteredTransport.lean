import DengFilteredSheaf

/-! # Local analytic coordinates for the sheaf of filtered readings

On the complement, represent the scalar coordinates of a lift by germs in the
ambient analytic local ring.  A fixed finite list of columns then gives regular
sections which are a basis at *every* nearby centre.  The storage space itself
need not be a trivialization, and the reading maps need not be holomorphic.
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

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {p : OffOn D U}

/-- At a point of the punctured domain its filter is the ordinary subspace filter. -/
theorem punctOn_eq_nhds_off (p : OffOn D U) : punctOn D p.val.val U = 𝓝 p := by
  rcases p with ⟨⟨x,hx⟩,hu⟩
  refine Filter.ext fun T ↦ ?_
  change (∀ᶠ q in punctOn D x U, q ∈ T) ↔ ∀ᶠ q in 𝓝 (⟨⟨x,hx⟩,hu⟩ : OffOn D U), q ∈ T
  simp only [punctOn, punct, away, nhds_subtype_eq_comap, comap_comap, eventually_comap,
    eventually_nhdsWithin_iff]
  apply eventually_congr
  filter_upwards with z
  constructor
  · rintro h q rfl
    exact h q.val.property q rfl
  · exact fun h _ ↦ h

private theorem near_base {P : OffOn D U → Prop} (h : ∀ᶠ q in 𝓝 p, P q) :
    ∀ᶠ z in 𝓝 p.val.val, ∀ q : OffOn D U, q.val.val = z → P q := by
  rcases p with ⟨⟨x,hx⟩,hu⟩
  simp only [nhds_subtype_eq_comap, comap_comap, eventually_comap] at h
  exact h

private theorem off_near (hD : IsClosed D) (p : OffOn D U) :
    ∀ᶠ z in 𝓝 p.val.val, z.val.support ∉ D :=
  ((Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto p.val.val).eventually
    (hD.isOpen_compl.mem_nhds p.val.property)

/-- Restriction to the off-domain loses no scalar germ at an interior point. -/
theorem holOs_ext_off (hD : IsClosed D) (hU : U ∈ 𝓝 p.val.val) {a b : HolOs p.val.val}
    (h : ∀ᶠ q in 𝓝 p, a.rep q.val.val = b.rep q.val.val) : a = b := by
  have he : a.rep =ᶠ[𝓝 p.val.val] b.rep := by
    filter_upwards [off_near hD p, hU, near_base h] with z hd hu hz
    exact hz ⟨⟨z,hd⟩,hu⟩ rfl
  simpa only [HolOs.holGerm_rep] using (holGerm_eq_iff a.holAt_rep b.holAt_rep).mpr he

/-- A scalar holomorphic in the subspace chart gives an actual ambient analytic germ.
No extension across the boundary is used. -/
theorem exists_holOs_off (hD : IsClosed D) (hU : U ∈ 𝓝 p.val.val) {f : OffOn D U → ℂ}
    (hf : HolAt f p) : ∃ a : HolOs p.val.val, ∀ᶠ q in 𝓝 p, a.rep q.val.val = f q := by
  classical
  let j (z : Y.ratPt) : OffOn D U :=
    if h : z.val.support ∉ D ∧ z ∈ U then ⟨⟨z,h.1⟩,h.2⟩ else p
  have hj (q : OffOn D U) : j q.val.val = q := by
    simp only [j, dite_eq_left (And.intro q.val.property q.property)]
  have he : (fun z : Y.ratPt ↦ z) =ᶠ[𝓝 p.val.val] fun z ↦ (j z).val.val := by
    filter_upwards [off_near hD p, hU] with z hd hu
    exact congrArg (fun r : OffOn D U ↦ r.val.val) (hj ⟨⟨z,hd⟩,hu⟩).symm
  have hr : HolAt j p.val.val := regAt_subtype.mpr (regAt_subtype.mpr (regAt_id.congr he))
  have hf' : HolAt f (j p.val.val) := by rw [hj]; exact hf
  let a := holGerm p.val.val (f ∘ j)
  have ha : a.rep =ᶠ[𝓝 p.val.val] f ∘ j :=
    (holGerm_eq_iff a.holAt_rep (hf'.comp hr)).mp a.holGerm_rep
  refine ⟨a, ?_⟩
  filter_upwards [(hol_val_val p).continuousAt.tendsto.eventually ha] with q hq
  exact hq.trans (congrArg f (hj q))

variable {ι E H : Type} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {C : FilteredReadings D U ι E H} {s : OffOn D U → E}

/-- A locally bounded, locally liftable column has weight zero, including the estimates
at all nearby centres. The metric is not required to be continuous in storage coordinates. -/
theorem weight_of_bounded_off (hD : IsClosed D) (hl : ∀ᶠ q in 𝓝 p, C.LiftAt s q)
    (hb : ∃ M : ℝ, ∀ᶠ q in 𝓝 p, ‖C.metric q (s q)‖ ≤ M) : C.Weight s p.val.val := by
  obtain ⟨M,hM⟩ := hb
  refine ⟨by rwa [punctOn_eq_nhds_off], ?_⟩
  filter_upwards [(near_base hM).eventually_nhds] with z hz a ε hε
  have ht := (punct_nhds D z).comp (punctOn_val D z U)
  have ha : Tendsto (fun q : OffOn D U ↦ a.radius q.val.val ^ ε) (punctOn D z U)
      (𝓝 (a.radius z ^ ε)) :=
    (a.holAt_evalFn.continuousAt.norm.rpow_const (Or.inr hε.le)).tendsto.comp ht
  have h0 : 0 ≤ a.radius z ^ ε := Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨(|M| + 1) * (a.radius z ^ ε + 1), by positivity, ?_⟩
  filter_upwards [ht.eventually hz, ha.eventually_lt_const (lt_add_one _),
    ((punct_val D z).comp (punctOn_val D z U)).eventually (a.pos hD)] with q hq ha' hpos
  change 0 < a.radius q.val.val at hpos
  rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hpos _)]
  exact mul_le_mul ((hq q rfl).trans ((le_abs_self M).trans (lt_add_one _).le)) ha'.le
    (Real.rpow_nonneg hpos.le _) (by positivity)

variable {κ : Type*}

section Expansion
variable [Fintype κ] {v : κ → OffOn D U → E}

/-- The scalar action in the sum of columns is restriction of ambient germs. -/
theorem sectionOf_sum_val {y : Y.ratPt} (hv : ∀ i, C.Weight (v i) y) (a : κ → HolOs y) :
    (∑ i, a i • C.sectionOf (v i) y : C.stalk y).val =
      (↑(fun q : OffOn D U ↦ ∑ i, (a i).rep q.val.val • v i q) : Germ (punctOn D y U) E) := by
  have he : (fun q : OffOn D U ↦ ∑ i, (a i).rep q.val.val • v i q) =
      ∑ i, (fun q : OffOn D U ↦ (a i).rep q.val.val) • v i := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply']
  rw [he, Germ.coe_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.coe_smul, C.sectionOf_val (hv i)]
  exact (Germ.coe_smul' (fun q : OffOn D U ↦ (a i).rep q.val.val) (v i)).symm

/-- Fibrewise independence and local holomorphic expansion yield an actual basis
of the zero-weight stalk over the ambient analytic local ring. -/
theorem basis_of_expansion (hD : IsClosed D) (hU : U ∈ 𝓝 p.val.val)
    (hv : ∀ i, C.Weight (v i) p.val.val)
    (hi : ∀ᶠ q in 𝓝 p, LinearIndependent ℂ (fun i ↦ v i q))
    (hex : ∀ s, C.Weight s p.val.val → ∃ t : κ → OffOn D U → ℂ,
      (∀ i, HolAt (t i) p) ∧ ∀ᶠ q in 𝓝 p, ∑ i, t i q • v i q = s q) :
    ∃ b : Module.Basis κ (HolOs p.val.val) (C.stalk p.val.val),
      ∀ i, b i = C.sectionOf (v i) p.val.val := by
  let w (i : κ) := C.sectionOf (v i) p.val.val
  have hlin : LinearIndependent (HolOs p.val.val) w := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_
    have he : ∀ᶠ q in punctOn D p.val.val U, ∑ j, (a j).rep q.val.val • v j q = 0 :=
      Germ.coe_eq.mp ((sectionOf_sum_val hv a).symm.trans
        ((congrArg Subtype.val ha).trans Germ.coe_zero.symm))
    have hz : ∀ᶠ q in punctOn D p.val.val U, (0 : HolOs p.val.val).rep q.val.val = 0 :=
      Germ.coe_eq.mp (((punctureHom D p.val.val U).map_zero).trans Germ.coe_zero.symm)
    rw [punctOn_eq_nhds_off] at he hz
    apply holOs_ext_off (p := p) hD hU
    filter_upwards [hi, he, hz] with q hiq heq hzq
    exact (Fintype.linearIndependent_iff.mp hiq (fun j ↦ (a j).rep q.val.val) heq i).trans hzq.symm
  have hspan : ⊤ ≤ Submodule.span (HolOs p.val.val) (Set.range w) := by
    intro u _
    obtain ⟨s,hs,hu⟩ := u.property
    obtain ⟨t,ht,he⟩ := hex s hs
    choose a ha using fun i ↦ exists_holOs_off hD hU (ht i)
    have hall : ∀ᶠ q in 𝓝 p, ∀ i, (a i).rep q.val.val = t i q := eventually_all.mpr ha
    apply (Submodule.mem_span_range_iff_exists_fun (HolOs p.val.val)).mpr
    refine ⟨a, Subtype.ext ((sectionOf_sum_val hv a).trans (Eq.trans ?_ hu))⟩
    apply Germ.coe_eq.mpr
    rw [punctOn_eq_nhds_off]
    filter_upwards [hall, he] with q haq heq
    exact (Finset.sum_congr rfl fun i _ ↦ congrArg (· • v i q) (haq i)).trans heq
  exact ⟨Module.Basis.mk hlin hspan, Module.Basis.mk_apply hlin hspan⟩

/-- A single family of liftable, locally bounded columns trivializes the sheaf if
it is pointwise independent and locally expands every liftable section holomorphically. -/
theorem freeAt_of_expansion (hD : IsClosed D) (hU : U ∈ 𝓝 p.val.val)
    (hl : ∀ i, ∀ᶠ q in 𝓝 p, C.LiftAt (v i) q)
    (hb : ∀ i, ∃ M : ℝ, ∀ᶠ q in 𝓝 p, ‖C.metric q (v i q)‖ ≤ M)
    (hi : ∀ᶠ q in 𝓝 p, LinearIndependent ℂ (fun i ↦ v i q))
    (hex : ∀ᶠ q in 𝓝 p, ∀ s, (∀ᶠ r in 𝓝 q, C.LiftAt s r) → ∃ t : κ → OffOn D U → ℂ,
      (∀ i, HolAt (t i) q) ∧ ∀ᶠ r in 𝓝 q, ∑ i, t i r • v i r = s r) :
    C.toMod.FreeAt p.val.val κ := by
  have hv (i : κ) := weight_of_bounded_off hD (hl i) (hb i)
  refine ModSh.freeAt_iff_basis.mpr ⟨fun i ↦ C.sectionOf (v i),
    fun i ↦ (hv i).regAt_sectionOf, ?_⟩
  have hnear : ∀ᶠ z in 𝓝 p.val.val, ∀ i, C.Weight (v i) z :=
    eventually_all.mpr fun i ↦ (hv i).eventually
  filter_upwards [off_near hD p, hU, eventually_eventually_nhds.mpr hU, hnear,
    near_base hi.eventually_nhds, near_base hex] with z hd hu hu' hz hiz hexz
  let q : OffOn D U := ⟨⟨z,hd⟩,hu⟩
  refine basis_of_expansion (p := q) hD hu' hz (hiz q rfl) ?_
  intro s hs
  apply hexz q rfl s
  rw [← punctOn_eq_nhds_off]
  exact hs.1

end Expansion

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [Finite κ]

/-- Transport from a fixed model. `A` reads coordinates and `B` stores them.
The right inverse identity is required only on values of liftable sections;
no regularity of `A` or `B` in the ambient storage space is assumed. -/
theorem freeAt_of_transport (C : FilteredReadings D U ι E H) (p : OffOn D U)
    (hD : IsClosed D) (hU : U ∈ 𝓝 p.val.val) (b : Module.Basis κ ℂ F)
    (A : OffOn D U → E →ₗ[ℂ] F) (B : OffOn D U → F →ₗ[ℂ] E)
    (hab : ∀ᶠ q in 𝓝 p, ∀ u, A q (B q u) = u)
    (hba : ∀ᶠ q in 𝓝 p, ∀ s, C.LiftAt s q → B q (A q (s q)) = s q)
    (hh : ∀ᶠ q in 𝓝 p, ∀ s, C.LiftAt s q → ∀ i, HolAt (fun r ↦ b.coord i (A r (s r))) q)
    (hl : ∀ i, ∀ᶠ q in 𝓝 p, C.LiftAt (fun r ↦ B r (b i)) q)
    (hb : ∀ i, ∃ M : ℝ, ∀ᶠ q in 𝓝 p, ‖C.metric q (B q (b i))‖ ≤ M) :
    C.toMod.FreeAt p.val.val κ := by
  let := Fintype.ofFinite κ
  refine freeAt_of_expansion (v := fun i r ↦ B r (b i)) hD hU hl hb ?_ ?_
  · filter_upwards [hab] with q hq
    exact b.linearIndependent.map' (B q) (LinearMap.ker_eq_bot.mpr
      (Function.LeftInverse.injective (f := B q) (g := A q) hq))
  filter_upwards [hba.eventually_nhds, hh] with q he hq s hs
  refine ⟨fun i r ↦ b.coord i (A r (s r)), hq s hs.self_of_nhds, ?_⟩
  filter_upwards [he, hs] with r her hsr
  have hr := congrArg (B r) (b.sum_repr (A r (s r)))
  rw [map_sum] at hr
  simpa only [Module.Basis.coord_apply, map_smul] using hr.trans (her s hsr)

/-- Direct interface to the fixed-centre coordinates of `gradeReadings_chart`.
Only the lengths of the finitely many constant coordinate columns need to be
locally bounded at `p`. No growth estimate is assumed at any other centre. -/
theorem freeAt_of_chart (C : FilteredReadings D U ι E H) (p : OffOn D U)
    (hD : IsClosed D) (hU : U ∈ 𝓝 p.val.val)
    (A : OffOn D U → E →ₗ[ℂ] (κ → ℂ)) (L : OffOn D U → (κ → ℂ) →ₗ[ℂ] E)
    (hchart : ∀ᶠ q in 𝓝 p,
      (∀ v, A q (L q v) = v) ∧
      (∀ z ∈ C.valueSpace q, L q (A q z) = z) ∧
      LinearMap.range (L q) = C.valueSpace q ∧
      (∀ s, C.LiftAt s q ↔ (∀ᶠ u in 𝓝 q, s u ∈ C.valueSpace u) ∧
        ∀ i, HolAt (fun u ↦ A u (s u) i) q) ∧
      (∀ t : OffOn D U → κ → ℂ,
        C.LiftAt (fun u ↦ L u (t u)) q ↔ ∀ i, HolAt (fun u ↦ t u i) q))
    (hb : ∀ i, ∃ M : ℝ, ∀ᶠ q in 𝓝 p, ‖C.metric q (L q (Pi.basisFun ℂ κ i))‖ ≤ M) :
    C.toMod.FreeAt p.val.val κ := by
  refine C.freeAt_of_transport p hD hU (Pi.basisFun ℂ κ) A L (hchart.mono fun _ h ↦ h.1)
    ?_ ?_ ?_ hb
  · filter_upwards [hchart] with q hq s hs using hq.2.1 _ hs.mem_valueSpace
  · filter_upwards [hchart] with q hq s hs i
    simpa only [Module.Basis.coord_apply, Pi.basisFun_repr] using ((hq.2.2.2.1 s).mp hs).2 i
  intro i
  filter_upwards [hchart] with q hq
  exact (hq.2.2.2.2 (fun _ ↦ Pi.basisFun ℂ κ i)).mpr fun _ ↦ regAt_const

end Positive.Active.Deng.FilteredReadings
end
