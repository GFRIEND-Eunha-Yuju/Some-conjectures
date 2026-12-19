import MixedSections

/-!
# Local boundary equations and bounded monodromy on actual arcs

The comparison factor is obtained from the stalk at the image of the arc.
Distinct selected SNC branches suffice, even if omitted components pass through
that point. A crossing of sufficiently many components gives an independent
contact estimate even for trivial inertia. Away from those crossings, a single
meridian with a long orbit suffices, without any commutation hypothesis.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter OAI.NumberTheory.Vojta.Geometry Q478.Cover Q478.Cover.BoundaryInertia
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.Geo
open Scheme.IdealSheafData
open scoped Topology ENat

namespace Positive
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

open OrderComparison BoundaryDetection

namespace OrderComparison.Arc

variable {Z Y : SchFT ℂ} {μ : Z ⟶ Y} {E : Set Y.X} (a : Arc μ E) {n : ℕ}
    {ι : Type} [Fintype ι] {I : ι → Y.X.IdealSheafData}

/-- The centre downstairs, where all local equations are compared. -/
def center : Y.X := μ.hom (a.p 0).support

/-- Evaluation of a local function along the projected arc. -/
def coord (w : Y.X.Raw) (z : ℂ) : ℂ := (μ.hom.pt (a.p z)).eval w

theorem analytic_coord {w : Y.X.Raw} (hw : Y.X.RegAt a.center w) :
    AnalyticAt ℂ (a.coord w) 0 := by
  unfold coord
  simp only [Scheme.pt.eval_pt]
  exact ((hw.map μ.hom _).holAt_eval.comp a.hol).analyticAt

/-- A single stalk inclusion gives the factor on a neighbourhood of the centre.
The complementary factor is the restriction of a regular function. -/
theorem factor_of_stalk {w : Fin n → Y.X.Raw}
    (hw : ∀ j, Y.X.RegAt a.center (w j))
    (he : (boundaryIdeal E).stalk a.center ≤ Ideal.span {∏ j, w j a.center}) :
    ∃ v : Y.X.Raw, Y.X.RegAt a.center v ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), a.trace z = (∏ j, a.coord (w j) z) * a.coord v z := by
  have hd : (∏ j, w j a.center) ∣ a.f a.center := by
    apply Ideal.mem_span_singleton.mp
    apply he
    rw [show (boundaryIdeal E).stalk a.center = Ideal.span {a.f a.center} from a.downstairs]
    exact Ideal.subset_span rfl
  obtain ⟨g, hg⟩ := hd
  obtain ⟨v, hv, hvg⟩ := Y.X.exists_regAt g
  have hp (s : Finset (Fin n)) : Y.X.RegAt a.center (∏ j ∈ s, w j) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact Y.X.regAt_one _
    | @insert j s hj ih => rw [Finset.prod_insert hj]; exact (hw j).mul ih
  have eq : a.f a.center = ((∏ j, w j) * v) a.center := by
    rw [Pi.mul_apply, Finset.prod_apply, hvg, hg]
  have ht := μ.hom.continuous.continuousAt.tendsto.comp
    (Scheme.pt.continuous_support.continuousAt.tendsto.comp a.hol.continuousAt.tendsto)
  refine ⟨v, hv, ?_⟩
  filter_upwards [ht.eventually (a.equation.eventuallyEq ((hp _).mul hv) eq)] with z hz
  let y := μ.hom.pt (a.p z)
  have e : y.eval a.f = y.eval ((∏ j, w j) * v) := congrArg y.evalOs hz
  rw [map_mul, map_prod] at e
  exact e

/-- An injective selection of components gives the required inclusion, including
at crossings of selected and unselected components. -/
theorem snc_stalk (hs : Y.π.SNC I) (hE : ∀ x, x ∈ E ↔ ∃ i, x ∈ (I i).support)
    (σ : Fin n ↪ ι) {w : Fin n → Y.X.Raw}
    (hw : ∀ j, (I (σ j)).stalk a.center = Ideal.span {w j a.center}) :
    (boundaryIdeal E).stalk a.center ≤ Ideal.span {∏ j, w j a.center} := by
  rw [boundaryIdeal_eq_prod hs hE, stalk_prod]
  have hd := Finset.prod_dvd_prod_of_subset (Finset.univ.map σ) Finset.univ
    (fun i ↦ (I i).stalk a.center) (Finset.subset_univ _)
  rw [Finset.prod_map] at hd
  simp only [hw, Ideal.prod_span_singleton] at hd
  obtain ⟨K, hk⟩ := hd
  rw [hk]
  exact Ideal.mul_le_left

/-- On the punctured arc, each coordinate separately agrees with the local
representative of a distinct branch. The chart may omit other components. -/
def Branches (I : ι → Y.X.IdealSheafData) (φ : Fin n → ℂ → ℂ) : Prop :=
  ∃ (σ : Fin n ↪ ι) (w : Fin n → Y.X.Raw), ∀ j,
    Y.X.RegAt a.center (w j) ∧ (I (σ j)).stalk a.center = Ideal.span {w j a.center} ∧
    φ j =ᶠ[𝓝[≠] (0 : ℂ)] a.coord (w j)

/-- No analytic product, unit or order bound is supplied by the chart. -/
theorem factor_of_branches (hs : Y.π.SNC I) (hE : ∀ x, x ∈ E ↔ ∃ i, x ∈ (I i).support)
    {φ : Fin n → ℂ → ℂ} (hb : a.Branches I φ) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), a.trace z = (∏ j, φ j z) * u z := by
  obtain ⟨σ, w, hw⟩ := hb
  obtain ⟨v, hv, he⟩ := a.factor_of_stalk (w := w) (fun j ↦ (hw j).1)
    (a.snc_stalk hs hE σ (fun j ↦ (hw j).2.1))
  refine ⟨a.coord v, a.analytic_coord hv, ?_⟩
  have hc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ j, φ j z = a.coord (w j) z :=
    eventually_all.mpr fun j ↦ (hw j).2.2
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, hc] with z hz h
  simpa only [h] using hz

/-- The product order along the selected branches is bounded by the contact
order of the arc, with no condition on the omitted branches. -/
theorem order_of_branches (hs : Y.π.SNC I) (hE : ∀ x, x ∈ E ↔ ∃ i, x ∈ (I i).support)
    {φ : Fin n → ℂ → ℂ} (hb : a.Branches I φ) (ha : ∀ i, AnalyticAt ℂ (φ i) 0) :
    analyticOrderAt (∏ j, φ j) 0 ≤ analyticOrderAt a.trace 0 := by
  obtain ⟨u, hu, he⟩ := a.factor_of_branches hs hE hb
  have hp := Finset.univ.analyticAt_prod (f := φ) (fun i _ ↦ ha i)
  exact le_trans le_self_add (order_of_punctured_factor a.analytic hp hu
    (by simpa only [Finset.prod_apply] using he)).le

/-- At a crossing each distinct branch through the centre costs at least one
order of contact. This estimate requires no meridian labels or monodromy. -/
theorem depth_of_crossing (hs : Y.π.SNC I) (hE : ∀ x, x ∈ E ↔ ∃ i, x ∈ (I i).support)
    {r : ℕ} (hr : analyticOrderAt a.trace 0 = (r : ℕ∞)) (σ : Fin n ↪ ι)
    (hc : ∀ j, a.center ∈ (I (σ j)).support) : n ≤ r := by
  have hex (j : Fin n) : ∃ w : Y.X.Raw, Y.X.RegAt a.center w ∧
      (I (σ j)).stalk a.center = Ideal.span {w a.center} := by
    obtain ⟨g, _, hg⟩ := (hs.isCartier (σ j)).exists_stalk a.center
    obtain ⟨w, hw, e⟩ := Y.X.exists_regAt g
    exact ⟨w, hw, by rw [e, hg]⟩
  choose w hw he using hex
  let φ := fun j ↦ a.coord (w j)
  have ha (j) : AnalyticAt ℂ (φ j) 0 := a.analytic_coord (hw j)
  have hb : a.Branches I φ := ⟨σ, w, fun j ↦ ⟨hw j, he j, EventuallyEq.rfl⟩⟩
  have hzero (j) : φ j 0 = 0 := by
    by_contra h
    have hu := ((μ.hom.pt (a.p 0)).eval_ne_zero_iff (w j)).mp h
    apply (mem_support_iff_stalk_ne_top _).mp (hc j)
    rw [he j]
    exact Ideal.span_singleton_eq_top.mpr hu
  obtain ⟨hf, hsum⟩ := TransverseOrders.orders_of_product ha
    ((a.order_of_branches hs hE hb ha).trans hr.le)
  have hpos (j) : 0 < analyticOrderNatAt (φ j) 0 := by
    rw [Nat.pos_iff_ne_zero, ← (Nat.cast_ne_zero (R := ℕ∞)), Nat.cast_analyticOrderNatAt (hf j)]
    exact (ha j).analyticOrderAt_ne_zero.mpr (hzero j)
  exact le_trans (by simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ ↦ show 1 ≤ analyticOrderNatAt (φ j) 0 from hpos j))) hsum

end OrderComparison.Arc

namespace ArcMonodromy
variable {n m r : ℕ} {G : Type} [Group G] {T : Fin n → G} {φ : Fin n → ℂ → ℂ}

/-- One factor outside a subgroup, surrounded on both sides by elements of the
subgroup, forces the ordered product outside it. Normality is unnecessary. -/
theorem word_not_mem (H : Subgroup G) (T : Fin n → G) (b : Fin n → ℕ) (i : Fin n)
    (hi : T i ^ b i ∉ H) (ho : ∀ j, j ≠ i → T j ^ b j ∈ H) : word T b ∉ H := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [word, List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      apply mt (H.mul_mem_cancel_right ?_).mp hi
      apply H.list_prod_mem
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact ho j.succ j.succ_ne_zero
    | succ i =>
      rw [H.mul_mem_cancel_left (ho 0 (Ne.symm i.succ_ne_zero))]
      exact ih (fun j ↦ T j.succ) (fun j ↦ b j.succ) i hi
        (fun j hj ↦ ho j.succ (fun h ↦ hj (Fin.succ_injective _ h)))

/-- In the coset action of some subgroup, all but one active meridian fix the
base coset. The exceptional one need only avoid returning before `m`. -/
def LongOrbit (T : Fin n → G) (φ : Fin n → ℂ → ℂ) (m : ℕ) : Prop :=
  ∃ (H : Subgroup G) (i : Fin n), φ i 0 = 0 ∧
    (∀ j, j ≠ i → φ j 0 = 0 → T j ∈ H) ∧ ∀ e : ℕ, 0 < e → e < m → T i ^ e ∉ H

/-- In particular, all other active meridians can be the identity, and the
exceptional meridian can have finite order. -/
theorem LongOrbit.of_single (i : Fin n) (hi : φ i 0 = 0)
    (ho : ∀ j, j ≠ i → φ j 0 = 0 → T j = 1)
    (he : ∀ e : ℕ, 0 < e → e < m → T i ^ e ≠ 1) : LongOrbit T φ m := by
  exact ⟨⊥, i, hi, fun j h h' ↦ Subgroup.mem_bot.mpr (ho j h h'),
    fun e h h' ↦ fun hmem ↦ he e h h' (Subgroup.mem_bot.mp hmem)⟩

/-- Test only short powers of one generator. Neither commutation nor a
character is required to rule out cancellation of the measured word. -/
theorem LongOrbit.word_ne_one (hl : LongOrbit T φ m) (ha : ∀ j, AnalyticAt ℂ (φ j) 0)
    (hb : analyticOrderAt (∏ j, φ j) 0 ≤ (r : ℕ∞)) (hr : r < m) :
    word T (fun j ↦ analyticOrderNatAt (φ j) 0) ≠ 1 := by
  obtain ⟨H, i, hi, ho, he⟩ := hl
  obtain ⟨hf, hsum⟩ := TransverseOrders.orders_of_product ha hb
  let b := fun j ↦ analyticOrderNatAt (φ j) 0
  have active (j) : 0 < b j ↔ φ j 0 = 0 := by
    rw [Nat.pos_iff_ne_zero, ← (ha j).analyticOrderAt_ne_zero, ← Nat.cast_analyticOrderNatAt (hf j)]
    exact (Nat.cast_ne_zero (R := ℕ∞)).symm
  have hi' : b i < m := lt_of_le_of_lt
    (Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    (hsum.trans_lt hr)
  have hj (j) (hne : j ≠ i) : T j ^ b j ∈ H := by
    rcases Nat.eq_zero_or_pos (b j) with h | h
    · rw [h, pow_zero]; exact H.one_mem
    · exact H.pow_mem (ho j hne ((active j).mp h)) _
  intro h
  exact word_not_mem H T b i (he _ ((active i).mpr hi) hi') hj (h.symm ▸ H.one_mem)

end ArcMonodromy

section Local

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens} {Y : SchFT ℂ} {E : Set Y.X} {L G : Type} [Group G] {k : L → ℕ}
    {T : (c : L) → Fin (k c) → G} {Q : FiniteImage G} {m : ℕ}
    {ι : Type} [Fintype ι] {I : ι → Y.X.IdealSheafData}
    {M : BoundaryModel (D := D) p a U Y E}

/-- Supply branch coordinates separately to the comparison in `MixedSections`.
This constructor preserves both upstream detection alternatives. -/
theorem ArcComparison.of_snc_branches (hs : Y.π.SNC I)
    (hE : ∀ x, x ∈ E ↔ ∃ i, x ∈ (I i).support)
    (hloc : ∀ b : Arc M.μ E, ∃ (c : L) (P : BoundaryModel.AnalyticTransverse M (k c)),
      b.Branches I P.φ ∧ P.Labels (c := c) T Q ∧
      (AnalyticBoundary.Detected (T c) P.φ ∨ HasShear (localGenerator (T c)) P.φ)) :
    ArcComparison M T Q := by
  intro b
  obtain ⟨c, P, hb, hl, hd⟩ := hloc b
  obtain ⟨u, hu, he⟩ := b.factor_of_branches hs hE hb
  exact ⟨c, P, u, hu, he, hl, hd⟩

/-- Use one separating quotient. At a crossing of at least `m` components
no chart, label, or group condition is needed. Elsewhere the only tests are a
bounded orbit test or a shear. In particular no measured word is assumed
nontrivial, even on arcs of higher order where it may be the identity. -/
theorem BoundaryModel.ramified_of_arc_branches [IsIntegral Y.X]
    (M : BoundaryModel (D := D) p a U Y E) (hs : Y.π.SNC I)
    (hE : ∀ x, x ∈ E ↔ ∃ i, x ∈ (I i).support) (sep : AvoidsLightWords T m Q)
    (hloc : ∀ b : Arc M.μ E,
      (∃ σ : Fin m ↪ ι, ∀ j, b.center ∈ (I (σ j)).support) ∨
      ∃ (c : L) (P : BoundaryModel.AnalyticTransverse M (k c)),
        b.Branches I P.φ ∧ P.Labels (c := c) T Q ∧
        (ArcMonodromy.LongOrbit (T c) P.φ m ∨ HasShear (localGenerator (T c)) P.φ)) :
    RamifiedOpen (D := D) p a U Y E m := by
  have h : NC Y.π E := (show SNC Y.π E from ⟨ι, I, hs, hE⟩).nc
  have := M.integral
  have := M.projective
  have := M.openZ
  have := M.overlap
  have hμ := dominant_of_etale_point M.etalePoint
  have hd : IsDominant M.w.hom :=
    ⟨M.w.hom.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := QuasiCompact.compactSpace_of_compactSpace M.Z.π
  refine ⟨M.V, M.B, M.A, M.C, M.Z, M.q, M.i, M.f, M.v, M.w, M.μ, M.integral, hμ,
    inferInstance, M.finite, M.etale, M.openB, M.overU, M.surj, M.action, M.openA,
    M.openZ, hd, M.projective, M.dim, ?_, M.snc, M.etalePoint, exists_off_snc M.snc,
    ideal_of_least_order h M.snc ?_⟩
  · let := M.μ.hom.mapFn.toAlgebra
    have := finite_mapFn_of_etale_point M.etalePoint
    exact Algebra.IsAlgebraic.of_finite _ _
  intro r hr
  obtain ⟨b, he⟩ := exists_arc (μ := M.μ) h M.snc hr.1
  rcases hloc b with ⟨σ, hc⟩ | ⟨c, P, hb, hl, hor⟩
  · exact b.depth_of_crossing hs hE he σ hc
  apply le_of_not_gt
  intro hlt
  have hp := (b.order_of_branches hs hE hb P.analytic).trans he.le
  have hn : word (T c) (fun j ↦ analyticOrderNatAt (P.φ j) 0) ≠ 1 := by
    rcases hor with hor | hsh
    · exact hor.word_ne_one P.analytic hp hlt
    · exact hsh.word_ne_one P.analytic hp
  obtain ⟨d, hw⟩ := P.exists_path hp hl
  exact hlt.not_ge (sep.depth (d.fixedWord (hw ▸ hn)))

end Local

#print axioms OrderComparison.Arc.factor_of_branches
#print axioms OrderComparison.Arc.depth_of_crossing
#print axioms ArcMonodromy.LongOrbit.word_ne_one
#print axioms ArcComparison.of_snc_branches
#print axioms BoundaryModel.ramified_of_arc_branches

end
end Positive
