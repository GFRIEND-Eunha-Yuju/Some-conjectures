import PolarizedOrbit

/-!
# Section 7: comparison with the full polarized period domain

An arbitrary weight-one flag lift is allowed to move through the whole period
space. On an open germ over the product quotient it can be returned to the
product by one constant integral isometry. For singular sources we use only the
restriction to the explicit test disc, without any smoothness assumption there.
-/
noncomputable section
open Filter Topology Set UpperHalfPlane
open scoped UpperHalfPlane ComplexConjugate
open Q478.Hodge.HodgeGrading

namespace Q478.Twelve.LegendreProduct.PolarizedOrbit
open WeightOne LegendrePeriod
variable {n : ℕ}

section Local
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  {F : E → PeriodDomain n} {x : E} {S : Set E} {u : E → Target n}

/-- The upstream Griffiths condition is automatic in weight one, for every flag. -/
theorem horizontal (F : E → PeriodDomain n) (x : E) :
    HorizontalAt (fun y ↦ (F y).val) x := by
  intro v p s _ hs
  change fderiv ℂ s x v ∈ (F x).val (p - 1)
  by_cases hp : p ≤ 1
  · rw [(F x).property.exhaustive _ (sub_nonpos.mpr hp)]
    exact Submodule.mem_top
  have he : s =ᶠ[𝓝 x] fun _ ↦ (0 : Space n) := by
    filter_upwards [hs] with y hy
    change s y ∈ (F y).val p at hy
    rwa [(F y).property.separated p (lt_of_not_ge hp), Submodule.mem_bot] at hy
  rw [he.fderiv_eq]
  simp

theorem SectionsAt.comp {a : D} {path : D → E} (h : SectionsAt F (path a))
    (ha : AnalyticAt ℂ path a) : SectionsAt (F ∘ path) a := by
  intro p v hv
  obtain ⟨s, hs, hm, he⟩ := h p v hv
  exact ⟨s ∘ path, hs.comp ha, ha.continuousAt.eventually hm, he⟩

theorem SectionsAt.translate (h : SectionsAt F x) (g : integralSp n) :
    SectionsAt (fun y ↦ g • F y) x := by
  rintro p _ ⟨v, hv, rfl⟩
  obtain ⟨s, hs, hm, he⟩ := h p v hv
  refine ⟨fun y ↦ extendReal g.val (s y),
    ((extendReal g.val).toContinuousLinearMap.analyticAt _).comp hs, ?_, congrArg _ he⟩
  exact hm.mono fun y hy ↦ ⟨_, hy, rfl⟩

/-- Once the germ is split, each elliptic parameter is the ratio of two
coordinates of an analytic section nonvanishing in the chosen summand. -/
theorem SectionsAt.entries_of_split (h : SectionsAt F x)
    (hs : ∀ᶠ y in 𝓝 x, Split (F y)) : AnalyticLift (entries ∘ F) x := by
  intro i
  obtain ⟨s, ha, hm, he⟩ := h 1 _ (column_mem (F x) i)
  have hi := ((ContinuousLinearMap.proj i : Space n →L[ℂ] V).analyticAt _).comp ha
  have h₁ : AnalyticAt ℂ (fun y ↦ (s y i).1) x :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hi
  have h₂ : AnalyticAt ℂ (fun y ↦ (s y i).2) x :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hi
  have hn : (s x i).2 ≠ 0 := by simp [he, column_snd]
  apply (h₁.div h₂ hn).congr
  filter_upwards [hs, hm, h₂.continuousAt.eventually_ne hn] with y hy hsy hne
  have hv : s y ∈ hodge (entries (F y)) := by
    rw [← periodFlag_one]
    change s y ∈ (diagonal (entries (F y))).val 1
    rw [← split_iff.mp hy]
    exact hsy
  change (s y i).1 / (s y i).2 = (entries (F y) i : ℂ)
  rw [mem_line.mp (hv i (mem_univ _)), mul_div_cancel_left₀ _ hne]

/-- No product condition, marking or local choice of a diagonalization is part
of the definition. Even the analytic sections are required only at the base point. -/
def FlagLiftAt (S : Set E) (f : E → PeriodTarget n) (x : E) : Prop :=
  ∃ F : E → PeriodDomain n, SectionsAt F x ∧ ∀ᶠ y in 𝓝 x, y ∈ S → f y = quotient (F y)

theorem flagLift_of_lift (h : LiftAt S u x) : FlagLiftAt S (compare n ∘ u) x := by
  obtain ⟨l, hl, he⟩ := h
  exact ⟨diagonal ∘ l, sections_flags hl, he.mono fun _ hy hm ↦ congrArg (compare n) (hy hm)⟩

/-- Full marked lifts and product lifts have the same existence locus on an
open germ. In particular the extra symplectic markings do not remove branching. -/
theorem flagLift_iff_of_mem_nhds [CompleteSpace E] (hS : S ∈ 𝓝 x) :
    FlagLiftAt S (compare n ∘ u) x ↔ LiftAt S u x := by
  refine ⟨?_, flagLift_of_lift⟩
  rintro ⟨F, ha, he⟩
  obtain ⟨g, hg⟩ := split_germ ha (by
    filter_upwards [he, hS] with y hy h
    exact ⟨u y, hy h⟩)
  refine ⟨_, (ha.translate g).entries_of_split hg, ?_⟩
  filter_upwards [he, hg] with y hy hgy h
  apply (compare n).injective
  rw [compare_project, Function.comp_apply, ← split_iff.mp hgy]
  exact (hy h).trans (quotient_eq_iff.mpr ⟨g, rfl⟩).symm

/-- A full-domain lift along a possibly singular source would also lift on every
analytic test disc through it. No openness of the source in the ambient is used. -/
theorem lift_on_disc {path : ℂ → E} {a : ℂ} (ha : AnalyticAt ℂ path a)
    (hs : ∀ᶠ s in 𝓝 a, path s ∈ S) (h : FlagLiftAt S (compare n ∘ u) (path a)) :
    LiftAt univ (u ∘ path) a := by
  obtain ⟨F, hf, he⟩ := h
  apply (flagLift_iff_of_mem_nhds univ_mem).mp
  refine ⟨F ∘ path, hf.comp ha, ?_⟩
  filter_upwards [hs, ha.continuousAt.eventually he] with s h₁ h₂ _
  exact h₂ h₁

theorem no_flag_lift_along (i : Fin n) (path : ℂ → E) (ha : AnalyticAt ℂ path (1/4))
    (hs : ∀ᶠ s in 𝓝 (1/4 : ℂ), path s ∈ S)
    (hf : ∀ᶠ s in 𝓝 (1/4 : ℂ), ∃ j : Fin n → ℂ, u (path s) = coarse j ∧ j i = branchJ s) :
    ¬ FlagLiftAt S (compare n ∘ u) (path (1/4)) :=
  fun h ↦ no_disc_lift (f := u ∘ path) i hf (lift_on_disc ha hs h)

end Local

abbrev surfaceMap := compare 2 ∘ Surface.periodMap
abbrev coneMap := compare 3 ∘ Cone.periodMap

open Surface in
theorem surface_no_lift : ¬ FlagLiftAt X surfaceMap (singular (1/4)) := by
  apply no_flag_lift_along 0 singular (by unfold singular; fun_prop)
  · exact (isOpen_ne_fun continuous_id (continuous_const (y := (0 : ℂ))) |>.eventually_mem
      (show (1/4 : ℂ) ≠ 0 by norm_num)).mono fun _ hs ↦ singular_mem hs
  · exact Eventually.of_forall fun s ↦ ⟨![branchJ s, Branch.legendreJ 3], rfl, rfl⟩

open Cone in
theorem cone_no_lift : ¬ FlagLiftAt X coneMap (vertex (1/4)) := by
  apply no_flag_lift_along 0 vertex (by unfold vertex; fun_prop)
  · exact (isOpen_ne_fun continuous_id (continuous_const (y := (0 : ℂ))) |>.eventually_mem
      (show (1/4 : ℂ) ≠ 0 by norm_num)).mono fun _ hs ↦ vertex_mem hs
  · exact Eventually.of_forall fun s ↦ ⟨_, rfl, rfl⟩

open Surface in
theorem surface_lift_iff {x : Ambient} (hx : x ∈ X) :
    FlagLiftAt X surfaceMap x ↔ x ≠ singular (1/4) := by
  refine ⟨fun h e ↦ surface_no_lift (e ▸ h), fun h ↦ ?_⟩
  exact flagLift_of_lift (horizontalLiftAt_iff.mp ((horizontal_iff hx).mpr h))

open Cone in
theorem cone_lift_iff {x : Ambient} (hx : x ∈ X) :
    FlagLiftAt X coneMap x ↔ x ≠ vertex (1/4) := by
  refine ⟨fun h e ↦ cone_no_lift (e ▸ h), fun h ↦ ?_⟩
  exact flagLift_of_lift (horizontalLiftAt_iff.mp ((horizontal_iff hx).mpr h))

/-! ## The normalized graph chart is exactly Siegel upper half-space -/

abbrev Coordinates (n : ℕ) := Fin n → Fin n → ℂ

def imaginary (Z : Coordinates n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (Z i j).im

/-- Usual matrix conditions, with Mathlib positive definiteness on real vectors. -/
abbrev Siegel (n : ℕ) := {Z : Coordinates n // (∀ i j, Z i j = Z j i) ∧ (imaginary Z).PosDef}

def graphVector (Z : Coordinates n) : (Fin n → ℂ) →ₗ[ℂ] Space n where
  toFun u i := (∑ j, Z i j * u j, u i)
  map_add' u v := by ext <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    funext i
    refine Prod.ext ?_ rfl
    simp only [Pi.smul_apply, RingHom.id_apply, Prod.smul_fst, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

abbrev graphSpace (Z : Coordinates n) := LinearMap.range (graphVector Z)

theorem graph_rank (Z : Coordinates n) : Module.finrank ℂ (graphSpace Z) = n := by
  have h : Function.Injective (graphVector Z) := fun _ _ he ↦
    funext fun i ↦ congrArg Prod.snd (congrFun he i)
  rw [graphSpace, LinearMap.finrank_range_of_inj h]
  simp

theorem graphVector_mem (F : PeriodDomain n) (u : Fin n → ℂ) :
    graphVector (matrix F) u ∈ F.val 1 := by
  have he : graphVector (matrix F) u = ∑ j, u j • column F j := by
    funext i
    apply Prod.ext
    · simp [graphVector, matrix, Finset.sum_apply, Prod.fst_sum, mul_comm]
    · simp [graphVector, Finset.sum_apply, Prod.snd_sum, column_snd]
  rw [he]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (column_mem F j)

theorem graph_eq (F : PeriodDomain n) : graphSpace (matrix F) = F.val 1 := by
  apply Submodule.eq_of_le_of_finrank_eq _ ((graph_rank _).trans F.property.rank.symm)
  rintro _ ⟨u, rfl⟩
  exact graphVector_mem F u

theorem graph_isotropic {Z : Coordinates n} (hs : ∀ i j, Z i j = Z j i)
    {v w : Space n} (hv : v ∈ graphSpace Z) (hw : w ∈ graphSpace Z) : complexForm n v w = 0 := by
  obtain ⟨u, rfl⟩ := hv
  obtain ⟨t, rfl⟩ := hw
  simp only [complexForm_apply, sumForm, form, graphVector, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hs i j]
  ring

private def quad (Z : Coordinates n) (a : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * ((Z i j).im * a j)

private theorem quad_eq (Z : Coordinates n) (a : Fin n → ℝ) :
    quad Z a = dotProduct (star a) ((imaginary Z).mulVec a) := by
  simp [quad, dotProduct, Matrix.mulVec, imaginary, Finset.mul_sum]

private theorem form_eval (v : Space n) :
    Complex.I * complexForm n v (realStructure v) =
      ((2 * ∑ i, (conj (v i).2 * (v i).1).im : ℝ) : ℂ) := by
  rw [complexForm_apply, sumForm, Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply Complex.ext <;> simp [realStructure, bar, form, Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 800000 in
/-- Expanding the polarization on the graph gives twice the sum of the two
real quadratic forms. The mixed real-part terms cancel by symmetry. -/
theorem graph_form {Z : Coordinates n} (hs : ∀ i j, Z i j = Z j i) (u : Fin n → ℂ) :
    Complex.I * complexForm n (graphVector Z u) (realStructure (graphVector Z u)) =
      ((2 * (quad Z (fun i ↦ (u i).re) + quad Z (fun i ↦ (u i).im)) : ℝ) : ℂ) := by
  let f (i j : Fin n) := (u i).re * (Z i j).re * (u j).im
  have hz : (∑ i, ∑ j, (f i j - f j i)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm, sub_self]
  rw [form_eval]
  congr 2
  rw [← add_zero (quad Z _ + _), ← hz]
  simp only [graphVector, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Complex.im_sum,
    quad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, f, hs j i]
  ring

theorem matrix_posDef (F : PeriodDomain n) : (imaginary (matrix F)).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [imaginary, matrix_symmetric F j i]
  intro a ha
  let u : Fin n → ℂ := fun i ↦ a i
  have hn : graphVector (matrix F) u ≠ 0 := by
    intro h
    apply ha
    funext i
    exact congrArg Complex.re (congrArg Prod.snd (congrFun h i))
  obtain ⟨r, hr, he⟩ := F.property.positive _ (graphVector_mem F u) hn
  rw [graph_form (matrix_symmetric F)] at he
  have e : 2 * quad (matrix F) a = r := by
    simpa [u, quad] using congrArg Complex.re he
  rw [← quad_eq]
  linarith

private theorem quad_pos {Z : Coordinates n} (h : (imaginary Z).PosDef)
    {a : Fin n → ℝ} (hn : a ≠ 0) : 0 < quad Z a := by
  rw [quad_eq]
  exact h.dotProduct_mulVec_pos hn

private theorem graph_positive (Z : Siegel n) {v : Space n} (hv : v ∈ graphSpace Z.val)
    (hn : v ≠ 0) : ∃ r : ℝ, 0 < r ∧ Complex.I * complexForm n v (realStructure v) = r := by
  obtain ⟨u, rfl⟩ := hv
  have hq (a : Fin n → ℝ) : 0 ≤ quad Z.val a := by
    by_cases h : a = 0
    · simp [h, quad]
    exact (quad_pos Z.property.2 h).le
  refine ⟨_, mul_pos (by norm_num) ?_, graph_form Z.property.1 u⟩
  by_cases h : (fun i ↦ (u i).re) = 0
  · refine add_pos_of_nonneg_of_pos (hq _) (quad_pos Z.property.2 ?_)
    intro e
    have hu : u = 0 := funext fun i ↦ Complex.ext (congrFun h i) (congrFun e i)
    exact hn (by rw [hu, map_zero])
  exact add_pos_of_pos_of_nonneg (quad_pos Z.property.2 h) (hq _)

private theorem graph_conj (Z : Coordinates n) (v : Space n) :
    realStructure v ∈ graphSpace (fun i j ↦ conj (Z i j)) ↔ v ∈ graphSpace Z := by
  constructor
  · rintro ⟨u, he⟩
    refine ⟨fun i ↦ conj (u i), ?_⟩
    have h := congrArg realStructure he
    simpa [graphVector, realStructure, bar, funext_iff] using h
  · rintro ⟨u, rfl⟩
    refine ⟨fun i ↦ conj (u i), ?_⟩
    ext <;> simp [graphVector, realStructure, bar]

private theorem graph_opposed (Z : Siegel n) :
    IsCompl (graphSpace Z.val) (graphSpace (fun i j ↦ conj (Z.val i j))) := by
  have hd : Disjoint (graphSpace Z.val) (graphSpace (fun i j ↦ conj (Z.val i j))) := by
    rw [Submodule.disjoint_def]
    intro v hv hw
    by_contra hn
    have hh : realStructure v ∈ graphSpace Z.val := by
      apply (graph_conj _ _).mp
      simpa [show realStructure (realStructure v) = v by funext i; simp [realStructure, bar]] using hw
    obtain ⟨r, hr, he⟩ := graph_positive Z hv hn
    rw [graph_isotropic Z.property.1 hv hh, mul_zero] at he
    exact hr.ne (by exact_mod_cast he)
  refine ⟨hd, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq le_top
  have h := Submodule.finrank_sup_add_finrank_inf_eq (graphSpace Z.val)
    (graphSpace (fun i j ↦ conj (Z.val i j)))
  rw [hd.eq_bot, finrank_bot, add_zero, graph_rank, graph_rank] at h
  rw [h, finrank_top, space_rank, Nat.mul_two]

/-- Inverse of the normalized period matrix, with the entire integer-indexed filtration. -/
def ofSiegel (Z : Siegel n) : PeriodDomain n := by
  let F : ℤ → Submodule ℂ (Space n) := fun p ↦
    if p ≤ 0 then ⊤ else if p = 1 then graphSpace Z.val else ⊥
  have h₀ (p : ℤ) (hp : p ≤ 0) : F p = ⊤ := by simp [F, hp]
  have h₂ (p : ℤ) (hp : 1 < p) : F p = ⊥ := by
    simp [F, show ¬ p ≤ 0 by omega, show p ≠ 1 by omega]
  refine ⟨F, ?_, h₀, h₂, graph_rank Z.val,
    ⟨_, graph_opposed Z, graph_rank _, graph_conj Z.val⟩,
    fun _ hv _ hw ↦ graph_isotropic Z.property.1 hv hw, fun _ hv ↦ graph_positive Z hv⟩
  intro p q hpq
  by_cases hp : p ≤ 0
  · rw [h₀ p hp]
    exact le_top
  by_cases hq : 1 < q
  · rw [h₂ q hq]
    exact bot_le
  exact le_of_eq (congrArg F (show q = p by omega))

@[simp] theorem matrix_ofSiegel (Z : Siegel n) : matrix (ofSiegel Z) = Z.val := by
  funext i j
  obtain ⟨u, he⟩ := (show column (ofSiegel Z) j ∈ graphSpace Z.val from column_mem (ofSiegel Z) j)
  have hu (k : Fin n) : u k = if k = j then 1 else 0 :=
    (congrArg Prod.snd (congrFun he k)).trans (column_snd _ _ _)
  unfold matrix
  rw [← he]
  simp [graphVector, hu]

/-- No restriction to the diagonal locus occurs in this homeomorphism. -/
def siegelHomeomorph (n : ℕ) : PeriodDomain n ≃ₜ Siegel n where
  toFun F := ⟨matrix F, matrix_symmetric F, matrix_posDef F⟩
  invFun := ofSiegel
  left_inv F := flags_ext (graph_eq F)
  right_inv Z := Subtype.ext (matrix_ofSiegel Z)
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr (by
    simpa only [Function.comp_def, matrix_ofSiegel] using
      (continuous_subtype_val : Continuous (fun Z : Siegel n ↦ Z.val)))

/-! ## Holomorphicity in the Siegel chart versus analytic sections -/

section Analytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
  {F : E → PeriodDomain n} {S : Set E} {f : E → PeriodTarget n}

def MatrixAnalyticAt (F : E → PeriodDomain n) (x : E) : Prop :=
  ∀ i j, AnalyticAt ℂ (fun y ↦ matrix (F y) i j) x

private theorem analytic_det {A : E → Matrix (Fin n) (Fin n) ℂ}
    (ha : ∀ i j, AnalyticAt ℂ (fun y ↦ A y i j) x) :
    AnalyticAt ℂ (fun y ↦ (A y).det) x := by
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ ↦ ha (σ i) i)

private theorem analytic_cramer {A : E → Matrix (Fin n) (Fin n) ℂ}
    (ha : ∀ i j, AnalyticAt ℂ (fun y ↦ A y i j) x) (b : Fin n → ℂ) (k : Fin n) :
    AnalyticAt ℂ (fun y ↦ (A y).cramer b k) x := by
  simp_rw [Matrix.cramer_apply]
  apply analytic_det (A := fun y ↦ (A y).updateCol k b)
  intro i j
  simp only [Matrix.updateCol_apply]
  split
  · exact analyticAt_const
  · exact ha i j

private theorem frame_formula (P : PeriodDomain n) (s : Fin n → Space n)
    (hs : ∀ k, s k ∈ P.val 1) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i k, A i k = (s k i).2) (j : Fin n) :
    ∑ k, A.cramer (Pi.single j 1) k • s k = A.det • column P j := by
  let v := ∑ k, A.cramer (Pi.single j 1) k • s k
  have hv : v ∈ P.val 1 := Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hs k)
  have hw := Submodule.smul_mem _ A.det (column_mem P j)
  apply congrArg Subtype.val (show (⟨v, hv⟩ : P.val 1) = ⟨_, hw⟩ from ?_)
  apply (graphEquiv P).injective
  funext i
  change (v i).2 = ((A.det • column P j) i).2
  have h := congrFun (A.mulVec_cramer (Pi.single j 1)) i
  simpa only [v, Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, Prod.smul_snd, smul_eq_mul,
    column_snd, Matrix.mulVec, dotProduct, hA, Pi.single_apply, mul_comm] using h

set_option maxHeartbeats 800000 in
/-- Normalize any analytic frame by Cramer's rule. The lower block at the
base point is the identity, so the denominator is a unit on the germ. -/
theorem SectionsAt.matrix_analytic (h : SectionsAt F x) : MatrixAnalyticAt F x := by
  choose s ha hm he using fun k ↦ h 1 _ (column_mem (F x) k)
  let A : E → Matrix (Fin n) (Fin n) ℂ := fun y ↦ Matrix.of fun i k ↦ (s k y i).2
  have hsi (k i : Fin n) : AnalyticAt ℂ (fun y ↦ s k y i) x :=
    ((ContinuousLinearMap.proj i : Space n →L[ℂ] V).analyticAt _).comp (ha k)
  have hA (i k : Fin n) : AnalyticAt ℂ (fun y ↦ A y i k) x :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (hsi k i)
  have hx : A x = 1 := by ext i k; simp [A, he, column_snd, Matrix.one_apply]
  have hn : (A x).det ≠ 0 := by simp [hx]
  intro i j
  have hb : AnalyticAt ℂ (fun y ↦ ∑ k, (A y).cramer (Pi.single j 1) k * (s k y i).1) x :=
    Finset.analyticAt_fun_sum _ fun k _ ↦ (analytic_cramer hA _ k).fun_mul
      (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (hsi k i))
  apply (hb.div (analytic_det hA) hn).congr
  filter_upwards [eventually_all.mpr hm, (analytic_det hA).continuousAt.eventually_ne hn]
    with y hy hne
  have h' := congrArg Prod.fst (congrFun (frame_formula (F y) (fun k ↦ s k y) hy
    (A y) (fun _ _ ↦ rfl) j) i)
  simp only [Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, Prod.smul_fst, smul_eq_mul] at h'
  simp only [Pi.div_apply, h', mul_div_cancel_left₀ _ hne, matrix]

theorem MatrixAnalyticAt.sections (h : MatrixAnalyticAt F x) : SectionsAt F x := by
  intro p v hv
  change v ∈ (F x).val p at hv
  by_cases hp : p ≤ 0
  · refine ⟨fun _ ↦ v, analyticAt_const, Eventually.of_forall fun y ↦ ?_, rfl⟩
    change v ∈ (F y).val p
    rw [(F y).property.exhaustive _ hp]
    exact Submodule.mem_top
  by_cases he : p = 1
  · subst p
    rw [← graph_eq] at hv
    obtain ⟨u, rfl⟩ := hv
    refine ⟨fun y ↦ graphVector (matrix (F y)) u, ?_,
      Eventually.of_forall fun y ↦ graphVector_mem (F y) u, rfl⟩
    apply AnalyticAt.pi
    intro i
    exact (show AnalyticAt ℂ (fun y ↦ ∑ j, matrix (F y) i j * u j) x from
      Finset.analyticAt_fun_sum _ fun j _ ↦ (h i j).fun_mul analyticAt_const).prod analyticAt_const
  rw [(F x).property.separated p (by omega), Submodule.mem_bot] at hv
  subst v
  exact ⟨fun _ ↦ 0, analyticAt_const, Eventually.of_forall fun _ ↦ Submodule.zero_mem _, rfl⟩

theorem sections_iff_matrix : SectionsAt F x ↔ MatrixAnalyticAt F x :=
  ⟨SectionsAt.matrix_analytic, MatrixAnalyticAt.sections⟩

theorem flagLift_iff_siegel : FlagLiftAt S f x ↔
    ∃ Z : E → Siegel n, (∀ i j, AnalyticAt ℂ (fun y ↦ (Z y).val i j) x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ S → f y = quotient (ofSiegel (Z y)) := by
  constructor
  · rintro ⟨P, ha, he⟩
    refine ⟨siegelHomeomorph n ∘ P, ha.matrix_analytic, ?_⟩
    filter_upwards [he] with y hy h
    exact (hy h).trans (congrArg quotient ((siegelHomeomorph n).symm_apply_apply (P y)).symm)
  · rintro ⟨Z, ha, he⟩
    refine ⟨ofSiegel ∘ Z, MatrixAnalyticAt.sections ?_, he⟩
    intro i j
    simpa only [Function.comp_apply, matrix_ofSiegel] using ha i j

end Analytic

/-! ## The upstream grading and its filtration -/

/-- The two pieces are the given first step and its complex conjugate. -/
def grading (F : PeriodDomain n) : Q478.Hodge.HodgeGrading ℂ (Space n) where
  piece p := if p = 1 then F.val 1 else if p = 0 then F.property.opposed.choose else ⊥
  degree := (F.val 1).projection _ F.property.opposed.choose_spec.1
  homogeneous p v hv := by
    have hc := F.property.opposed.choose_spec.1
    by_cases h : p = 1
    · subst p
      simp only [↓reduceIte] at hv
      simpa using Submodule.projection_apply_of_mem_left hc hv
    by_cases h' : p = 0
    · subst p
      simp at hv
      simpa using Submodule.projection_apply_of_mem_right hc hv
    simp [h, h'] at hv
    simp [hv]
  decompose v := by
    have hv : v ∈ F.val 1 ⊔ F.property.opposed.choose := by
      rw [F.property.opposed.choose_spec.1.codisjoint.eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hv
    refine ⟨{1, 0}, fun p ↦ if p = 1 then a else b, ?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [ha, hb]
    · simpa using he.symm

theorem grading_conj (F : PeriodDomain n) (v : Space n) :
    realStructure v ∈ (grading F).piece 0 ↔ v ∈ (grading F).piece 1 := by
  simpa [grading] using F.property.opposed.choose_spec.2.2 v

@[simp] theorem grading_step (F : PeriodDomain n) (p : ℤ) : (grading F).step p = F.val p := by
  by_cases hp : p ≤ 0
  · rw [F.property.exhaustive p hp]
    exact top_unique (F.property.opposed.choose_spec.1.codisjoint.eq_top.ge.trans
      (sup_le (show F.val 1 ≤ (grading F).step p from
        (grading F).piece_le_step (i := 1) (by omega))
        (show F.property.opposed.choose ≤ (grading F).step p from
          (grading F).piece_le_step (i := 0) hp)))
  have hle : (grading F).step p ≤ F.val p := by
    refine iSup₂_le fun i hi ↦ ?_
    by_cases he : i = 1
    · subst i
      exact F.property.decreasing hi
    simp [grading, he, show i ≠ 0 by omega]
  refine le_antisymm hle ?_
  by_cases he : p = 1
  · subst p
    exact (grading F).piece_le_step (i := 1) le_rfl
  rw [F.property.separated p (by omega)]
  exact bot_le

/-! ## Definition 1.2 for arbitrary full-domain charts -/

section Charts
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Set E} {u : E → Target n} {f : E → PeriodTarget n} {x : E}

structure FlagPatch (S : Set E) (f : E → PeriodTarget n) where
  U : Set E
  isOpen : IsOpen U
  lift : E → PeriodDomain n
  analytic : ∀ x ∈ U, MatrixAnalyticAt lift x
  projects : ∀ x ∈ U, x ∈ S → f x = quotient (lift x)

def FlagPatch.source (C : FlagPatch S f) := C.U ∩ S

theorem flagPatch_iff : (∃ C : FlagPatch S f, x ∈ C.U) ↔ FlagLiftAt S f x := by
  constructor
  · rintro ⟨C, hx⟩
    exact ⟨C.lift, (C.analytic x hx).sections, (C.isOpen.eventually_mem hx).mono (C.projects · ·)⟩
  · rintro ⟨F, ha, he⟩
    have hm : ∀ᶠ y in 𝓝 x, MatrixAnalyticAt F y :=
      eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ (ha.matrix_analytic i j).eventually_analyticAt
    obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp (hm.and he)
    exact ⟨⟨U, ho, F, fun _ hy ↦ (hu hy).1, fun _ hy ↦ (hu hy).2⟩, hx⟩

theorem FlagPatch.orbit_iff {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {T : Set D} {k : D → PeriodTarget n} (C : FlagPatch S f) (B : FlagPatch T k)
    {y : D} (hx : x ∈ C.source) (hy : y ∈ B.source) :
    f x = k y ↔ ∃ g : integralSp n, ∀ p,
      ((B.lift y).val p).map (extendReal g.val) = (C.lift x).val p := by
  rw [C.projects _ hx.1 hx.2, B.projects _ hy.1 hy.2, quotient_eq_iff]
  exact exists_congr fun g ↦ ⟨fun h p ↦ congrFun (congrArg Subtype.val h) p,
    fun h ↦ Subtype.ext (funext h)⟩

theorem FlagPatch.finite_fiber (C : FlagPatch S f) (hf : ∀ q, {y ∈ S | f y = q}.Finite)
    (P : PeriodDomain n) : {y ∈ C.source | C.lift y = P}.Finite := by
  refine (hf (quotient P)).subset ?_
  rintro y ⟨hy, rfl⟩
  exact ⟨hy.2, C.projects y hy.1 hy.2⟩

theorem FlagPatch.isolated (C : FlagPatch S f) (hf : ∀ q, {y ∈ S | f y = q}.Finite) :
    Q478.Hodge.isolatedFibres (fun y : C.source ↦ (C.lift y.val).val) := by
  intro y
  let B := {z ∈ C.source | C.lift z = C.lift y.val} \ {y.val}
  have hc : IsClosed B := (C.finite_fiber hf _).sdiff.isClosed
  refine ⟨Subtype.val ⁻¹' Bᶜ, hc.isOpen_compl.preimage continuous_subtype_val,
    fun h ↦ h.2 rfl, ?_⟩
  intro z hz he
  apply Subtype.ext
  by_contra h
  exact hz ⟨⟨z.property, Subtype.ext he⟩, h⟩

/-- All choices of full-domain charts, with their actual weight-one gradings. -/
structure FlagAtlas (S : Set E) (f : E → PeriodTarget n) : Prop where
  cover : (⋃ C : FlagPatch S f, C.source) = S
  openSource : ∀ C : FlagPatch S f, IsOpen ((Subtype.val : S → E) ⁻¹' C.U)
  horizontal : ∀ (C : FlagPatch S f) x, x ∈ C.U →
    HasSectionsAt (fun y ↦ (grading (C.lift y)).step) x ∧
    HorizontalAt (fun y ↦ (grading (C.lift y)).step) x
  arrows : ∀ (C B : FlagPatch S f) x y, x ∈ C.source → y ∈ B.source →
    (f x = f y ↔ ∃ g : integralSp n, ∀ p,
      ((B.lift y).val p).map (extendReal g.val) = (C.lift x).val p)

structure FiniteFlagAtlas (S : Set E) (f : E → PeriodTarget n) : Prop extends FlagAtlas S f where
  finite : ∀ q, {y ∈ S | f y = q}.Finite
  discrete : ∀ (C : FlagPatch S f) P, {y ∈ C.source | C.lift y = P}.Finite ∧
    IsDiscrete {y ∈ C.source | C.lift y = P}
  isolated : ∀ C : FlagPatch S f, Q478.Hodge.isolatedFibres (fun y : C.source ↦ (C.lift y.val).val)

theorem flagAtlas_iff : FlagAtlas S f ↔ ∀ x ∈ S, FlagLiftAt S f x := by
  constructor
  · intro h y hy
    rw [← h.cover] at hy
    obtain ⟨C, hC⟩ := mem_iUnion.mp hy
    exact flagPatch_iff.mp ⟨C, hC.1⟩
  · intro h
    refine ⟨?_, fun C ↦ C.isOpen.preimage continuous_subtype_val, ?_,
      fun C B _ _ hx hy ↦ C.orbit_iff B hx hy⟩
    · ext y
      constructor
      · intro hy
        obtain ⟨_, hC⟩ := mem_iUnion.mp hy
        exact hC.2
      · intro hy
        obtain ⟨C, hC⟩ := flagPatch_iff.mpr (h y hy)
        exact mem_iUnion.mpr ⟨C, hC, hy⟩
    · intro C y hy
      have e : (fun z ↦ (grading (C.lift z)).step) = (fun z ↦ (C.lift z).val) :=
        funext fun z ↦ funext (grading_step _)
      rw [e]
      exact ⟨(C.analytic y hy).sections, horizontal C.lift y⟩

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem finite_compare (h : ∀ q, {y ∈ S | u y = q}.Finite) (q : PeriodTarget n) :
    {y ∈ S | (compare n ∘ u) y = q}.Finite := by
  by_cases hq : q ∈ range (compare n)
  · obtain ⟨r, rfl⟩ := hq
    simpa only [Function.comp_apply, (compare n).injective.eq_iff] using h r
  exact finite_empty.subset fun y hy ↦ (hq ⟨u y, hy.2⟩).elim

theorem atlas_compare (h : RealPeriodAtlas S u) : FlagAtlas S (compare n ∘ u) := by
  apply flagAtlas_iff.mpr
  intro y hy
  rw [← h.cover] at hy
  obtain ⟨C, hC⟩ := mem_iUnion.mp hy
  exact flagLift_of_lift (patch_iff_lift.mp ⟨C, hC.1⟩)

theorem finite_atlas_compare (h : FinitePeriodAtlas S u) : FiniteFlagAtlas S (compare n ∘ u) := by
  have hf := finite_compare h.finite
  exact ⟨atlas_compare h.toRealPeriodAtlas, hf,
    fun C P ↦ ⟨C.finite_fiber hf P, (C.finite_fiber hf P).isDiscrete⟩, fun C ↦ C.isolated hf⟩

/-- Even a selected cover with discrete fibres forces countability of the coarse fibres. -/
def DiscreteFlagCover (S : Set E) (f : E → PeriodTarget n) : Prop :=
  ∀ x ∈ S, ∃ C : FlagPatch S f, x ∈ C.U ∧ ∀ P, IsDiscrete {y ∈ C.source | C.lift y = P}

theorem DiscreteFlagCover.countable_fibers [SecondCountableTopology E]
    (h : DiscreteFlagCover S f) (q : PeriodTarget n) : {y ∈ S | f y = q}.Countable := by
  let P := {C : FlagPatch S f // ∀ L, IsDiscrete {y ∈ C.source | C.lift y = L}}
  have hc : S ⊆ ⋃ C : P, C.val.U := by
    intro y hy
    obtain ⟨C, hU, hd⟩ := h y hy
    exact mem_iUnion.mpr ⟨⟨C, hd⟩, hU⟩
  obtain ⟨r, hr, hcov⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    (fun C : P ↦ C.val.U) (fun C ↦ C.val.isOpen) hc
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  let B (C : P) (g : integralSp n) := {y ∈ C.val.source | C.val.lift y = g • z}
  have hf (C : P) (g : integralSp n) : (B C g).Countable :=
    (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete (C.property _)
  refine (hr.biUnion (fun C _ ↦ countable_iUnion (hf C))).mono ?_
  rintro y ⟨hy, he⟩
  obtain ⟨C, hC, hu⟩ := mem_iUnion₂.mp (hcov hy)
  obtain ⟨g, hg⟩ := quotient_eq_iff.mp ((C.val.projects y hu hy).symm.trans
    (show f y = quotient z from he))
  exact mem_iUnion₂.mpr ⟨C, hC, mem_iUnion.mpr ⟨g, ⟨hu, hy⟩, hg.symm⟩⟩

end Charts

/-! ## Section 7 in the arithmetic quotient of all polarized filtrations -/

theorem product_comparison (n : ℕ) :
    IsOpen (parameterDomain n) ∧ ContinuousOn (compare n ∘ productPeriod) (parameterDomain n) ∧
    FiniteFlagAtlas (parameterDomain n) (compare n ∘ productPeriod) ∧
    ∀ q : PeriodTarget n,
      {t ∈ parameterDomain n | compare n (productPeriod t) = q}.ncard ≤ n.factorial * 6 ^ n := by
  obtain ⟨ho, hc, hf, hb⟩ := product_isometry n
  refine ⟨ho, (continuous_compare n).comp_continuousOn hc, finite_atlas_compare hf, ?_⟩
  intro q
  by_cases hq : q ∈ range (compare n)
  · obtain ⟨r, rfl⟩ := hq
    simpa only [(compare n).injective.eq_iff] using hb r
  have he : {t ∈ parameterDomain n | compare n (productPeriod t) = q} = ∅ :=
    eq_empty_of_forall_notMem fun t h ↦ hq ⟨_, h.2⟩
  simp [he]

open Cone in
theorem cone_no_discrete_cover : ¬ DiscreteFlagCover (Y true) (coneMap ∘ resolve) := by
  intro h
  apply uncountable_resolved_fiber
  refine (h.countable_fibers (coneMap (vertex (1/4)))).mono ?_
  rintro y ⟨hy, he⟩
  exact ⟨hy, congrArg (compare 3) he⟩

open Surface in
theorem surface_comparison :
    Countable (integralSp 2) ∧ ContinuousOn surfaceMap X ∧
    (∀ q, {x ∈ X | surfaceMap x = q}.Finite) ∧ resolve '' Y = X ∧
    FiniteFlagAtlas Y (surfaceMap ∘ resolve) ∧ singular (1/4) ∈ X ∧
    (∀ x ∈ X, FlagLiftAt X surfaceMap x ↔ x ≠ singular (1/4)) ∧
    FiniteFlagAtlas (X \ {singular (1/4)}) surfaceMap :=
  ⟨inferInstance, (continuous_compare 2).comp_continuousOn continuous_period,
    finite_compare finite_fibers, image_resolve, finite_atlas_compare surface_normalization_atlas,
    singular_mem (by norm_num), fun _ hx ↦ surface_lift_iff hx, finite_atlas_compare punctured⟩

open Cone in
theorem cone_comparison :
    Countable (integralSp 3) ∧ ContinuousOn coneMap X ∧
    (∀ q, {x ∈ X | coneMap x = q}.Finite) ∧ (⋃ i, resolve '' Y i) = X ∧
    (∀ i, FlagAtlas (Y i) (coneMap ∘ resolve)) ∧
    (∀ i, FiniteFlagAtlas (offExceptional i) (coneMap ∘ resolve)) ∧
    ¬ DiscreteFlagCover (Y true) (coneMap ∘ resolve) ∧ vertex (1/4) ∈ X ∧
    (∀ x ∈ X, FlagLiftAt X coneMap x ↔ x ≠ vertex (1/4)) ∧
    FiniteFlagAtlas (X \ {vertex (1/4)}) coneMap :=
  ⟨inferInstance, (continuous_compare 3).comp_continuousOn continuous_period,
    finite_compare finite_fibers, image_resolve, fun i ↦ atlas_compare (cone_resolution_atlas i),
    fun i ↦ finite_atlas_compare (off_exceptional_atlas i), cone_no_discrete_cover,
    vertex_mem (by norm_num), fun _ hx ↦ cone_lift_iff hx, finite_atlas_compare punctured⟩

/-! ## The arithmetic group in standard symplectic coordinates -/

open scoped Matrix
abbrev Index (n : ℕ) := Fin n ⊕ Fin n
abbrev Sp (n : ℕ) := Matrix.symplecticGroup (Fin n) ℤ

/-- Regroup the coordinates from `(xᵢ,yᵢ)` to `(x,y)` in Mathlib's order. -/
def coords (K : Type) [Field K] (n : ℕ) : (Fin n → K × K) ≃ₗ[K] (Index n → K) where
  toFun v := Sum.elim (fun i ↦ (v i).1) (fun i ↦ (v i).2)
  invFun x i := (x (.inl i), x (.inr i))
  left_inv _ := rfl
  right_inv x := by funext i; cases i <;> rfl
  map_add' _ _ := by funext i; cases i <;> rfl
  map_smul' _ _ := by funext i; cases i <;> rfl

theorem form_coords (v w : RealSpace n) :
    realForm n v w = coords ℝ n v ⬝ᵥ (Matrix.J (Fin n) ℝ *ᵥ coords ℝ n w) := by
  change (∑ i, ((v i).2 * (w i).1 - (v i).1 * (w i).2)) = _
  rw [Matrix.J, Matrix.fromBlocks_mulVec]
  have hl (u : RealSpace n) (i : Fin n) : coords ℝ n u (.inl i) = (u i).1 := rfl
  have hr (u : RealSpace n) (i : Fin n) : coords ℝ n u (.inr i) = (u i).2 := rfl
  simp [dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, hl, hr, Finset.sum_sub_distrib]
  abel

private theorem symplectic_iff (M : Matrix (Index n) (Index n) ℝ) :
    M ∈ Matrix.symplecticGroup (Fin n) ℝ ↔ ∀ x y : Index n → ℝ,
      M *ᵥ x ⬝ᵥ (Matrix.J (Fin n) ℝ *ᵥ (M *ᵥ y)) = x ⬝ᵥ (Matrix.J (Fin n) ℝ *ᵥ y) := by
  rw [SymplecticGroup.mem_iff']
  have e (x y : Index n → ℝ) :
      M *ᵥ x ⬝ᵥ (Matrix.J (Fin n) ℝ *ᵥ (M *ᵥ y)) =
        x ⬝ᵥ ((Mᵀ * Matrix.J (Fin n) ℝ * M) *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
      dotProduct_comm]
  simp_rw [e]
  constructor
  · intro h x y
    rw [h]
  · intro h
    apply Matrix.mulVec_injective
    funext y i
    simpa using h (Pi.single i 1) y

private theorem integral_coords (v : RealSpace n) :
    integral v ↔ ∃ a : Index n → ℤ, coords ℝ n v = Int.castRingHom ℝ ∘ a := by
  constructor
  · intro h
    choose a b he using h
    refine ⟨Sum.elim a b, ?_⟩
    funext i
    cases i with
    | inl i => exact congrArg Prod.fst (he i)
    | inr i => exact congrArg Prod.snd (he i)
  · rintro ⟨a, ha⟩ i
    exact ⟨_, _, Prod.ext (congrFun ha (.inl i)) (congrFun ha (.inr i))⟩

private def realMatrix (g : Sp n) : Matrix (Index n) (Index n) ℝ :=
  g.val.map (Int.castRingHom ℝ)

private theorem realMatrix_mul (g h : Sp n) : realMatrix (g * h) = realMatrix g * realMatrix h :=
  Matrix.map_mul

private theorem realMatrix_one : realMatrix (1 : Sp n) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

private def matrixAut (g : Sp n) : Aut n where
  toFun v := (coords ℝ n).symm (realMatrix g *ᵥ coords ℝ n v)
  invFun v := (coords ℝ n).symm (realMatrix g⁻¹ *ᵥ coords ℝ n v)
  left_inv v := by simp [Matrix.mulVec_mulVec, ← realMatrix_mul, realMatrix_one]
  right_inv v := by simp [Matrix.mulVec_mulVec, ← realMatrix_mul, realMatrix_one]
  map_add' _ _ := by simp [Matrix.mulVec_add]
  map_smul' _ _ := by simp [Matrix.mulVec_smul]

private theorem matrixAut_coords (g : Sp n) (v : RealSpace n) :
    coords ℝ n (matrixAut g v) = realMatrix g *ᵥ coords ℝ n v :=
  (coords ℝ n).apply_symm_apply _

private theorem matrixAut_integral (g : Sp n) {v : RealSpace n} (h : integral v) :
    integral (matrixAut g v) := by
  obtain ⟨a, ha⟩ := (integral_coords v).mp h
  apply (integral_coords _).mpr
  refine ⟨g.val *ᵥ a, ?_⟩
  rw [matrixAut_coords, ha]
  exact funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec g.val a i).symm

private def matrixRepresentation (n : ℕ) : Sp n →* integralSp n where
  toFun g := ⟨matrixAut g, by
    constructor
    · intro v w
      rw [form_coords, form_coords, matrixAut_coords, matrixAut_coords]
      exact (symplectic_iff _).mp (SymplecticGroup.map_mem g.property (Int.castRingHom ℝ)) _ _
    · intro v
      refine ⟨fun h ↦ ?_, matrixAut_integral g⟩
      have e : matrixAut g⁻¹ (matrixAut g v) = v := (matrixAut g).symm_apply_apply _
      exact e ▸ matrixAut_integral g⁻¹ h⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    apply (coords ℝ n).injective
    change coords ℝ n (matrixAut 1 v) = coords ℝ n v
    rw [matrixAut_coords, realMatrix_one, Matrix.one_mulVec]
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    apply (coords ℝ n).injective
    change coords ℝ n (matrixAut (g * h) v) = coords ℝ n (matrixAut g (matrixAut h v))
    rw [matrixAut_coords, matrixAut_coords, matrixAut_coords, realMatrix_mul, Matrix.mulVec_mulVec]

private theorem intMap_injective : Function.Injective
    (fun M : Matrix (Index n) (Index n) ℤ ↦ M.map (Int.castRingHom ℝ)) :=
  Matrix.map_injective (Int.cast_injective (α := ℝ))

private theorem matrixRepresentation_injective (n : ℕ) : Function.Injective (matrixRepresentation n) := by
  intro g h he
  apply Subtype.ext
  apply intMap_injective
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨v, rfl⟩ := (coords ℝ n).surjective x
  change realMatrix g *ᵥ coords ℝ n v = realMatrix h *ᵥ coords ℝ n v
  rw [← matrixAut_coords, ← matrixAut_coords]
  exact congrArg (fun b : integralSp n ↦ coords ℝ n (b.val v)) he

/-- Recover the integral matrix column by column from the marked lattice. -/
private theorem matrixRepresentation_surjective (n : ℕ) : Function.Surjective (matrixRepresentation n) := by
  intro g
  let L := ((coords ℝ n).symm.trans g.val).trans (coords ℝ n)
  have h (j : Index n) : ∃ a : Index n → ℤ, L (Pi.single j 1) = Int.castRingHom ℝ ∘ a := by
    apply (integral_coords (g.val ((coords ℝ n).symm (Pi.single j 1)))).mp
    apply (g.property.2 _).mpr
    apply (integral_coords _).mpr
    refine ⟨Pi.single j 1, ?_⟩
    rw [LinearEquiv.apply_symm_apply]
    funext i
    simp [Pi.single_apply]
  choose a ha using h
  let M : Matrix (Index n) (Index n) ℤ := Matrix.of fun i j ↦ a j i
  let R := M.map (Int.castRingHom ℝ)
  have hr (x : Index n → ℝ) : R *ᵥ x = L x := by
    have he : x = ∑ j, x j • Pi.single j (1 : ℝ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv => rhs; rw [he, map_sum]
    funext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, ha, Pi.smul_apply,
      smul_eq_mul, R, M, Matrix.map_apply, Matrix.of_apply, Function.comp_apply, mul_comm]
  have hR : R ∈ Matrix.symplecticGroup (Fin n) ℝ := by
    apply (symplectic_iff _).mpr
    intro x y
    obtain ⟨v, rfl⟩ := (coords ℝ n).surjective x
    obtain ⟨w, rfl⟩ := (coords ℝ n).surjective y
    rw [hr, hr]
    simp only [L, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, ← form_coords]
    exact g.property.1 v w
  have hM : M ∈ Matrix.symplecticGroup (Fin n) ℤ := by
    apply SymplecticGroup.mem_iff'.mpr
    apply intMap_injective
    simp only [Matrix.map_mul, Matrix.map_J]
    exact SymplecticGroup.mem_iff'.mp hR
  refine ⟨⟨M, hM⟩, Subtype.ext ?_⟩
  apply LinearEquiv.ext
  intro v
  apply (coords ℝ n).injective
  change coords ℝ n (matrixAut ⟨M, hM⟩ v) = coords ℝ n (g.val v)
  rw [matrixAut_coords]
  exact (hr _).trans (by simp [L])

/-- The full lattice-preserving isometry group agrees with Mathlib's `Sp₂ₙ(ℤ)`. -/
def symplecticEquiv (n : ℕ) : Sp n ≃* integralSp n :=
  MulEquiv.ofBijective _ ⟨matrixRepresentation_injective n, matrixRepresentation_surjective n⟩

/-! ## The fractional linear action on Siegel space -/

instance siegelAction (n : ℕ) : MulAction (Sp n) (Siegel n) where
  smul g Z := siegelHomeomorph n (symplecticEquiv n g • (siegelHomeomorph n).symm Z)
  one_smul Z := by
    change siegelHomeomorph n (symplecticEquiv n 1 • (siegelHomeomorph n).symm Z) = Z
    simp
  mul_smul g h Z := by
    let e := siegelHomeomorph n
    change e (symplecticEquiv n (g * h) • e.symm Z) =
      e (symplecticEquiv n g • e.symm (e (symplecticEquiv n h • e.symm Z)))
    rw [e.symm_apply_apply, map_mul, mul_smul]

@[simp] theorem ofSiegel_smul (g : Sp n) (Z : Siegel n) :
    ofSiegel (g • Z) = symplecticEquiv n g • ofSiegel Z :=
  (siegelHomeomorph n).symm_apply_apply _

theorem siegel_smul (g : Sp n) (P : PeriodDomain n) :
    g • siegelHomeomorph n P = siegelHomeomorph n (symplecticEquiv n g • P) := by
  change siegelHomeomorph n (_ • (siegelHomeomorph n).symm (siegelHomeomorph n P)) = _
  rw [Homeomorph.symm_apply_apply]

def complexMatrix (g : Sp n) := g.val.map (Int.castRingHom ℂ)

theorem complex_action (g : Sp n) (v : Space n) :
    coords ℂ n (extendReal (symplecticEquiv n g).val v) = complexMatrix g *ᵥ coords ℂ n v := by
  have he (a : RealSpace n) : coords ℂ n (includeReal n a) =
      Complex.ofRealHom ∘ coords ℝ n a := by funext i; cases i <;> rfl
  have hm : (realMatrix g).map Complex.ofRealHom = complexMatrix g := by
    ext i j
    simp [realMatrix, complexMatrix]
  have h (a : RealSpace n) : coords ℂ n (extendReal (symplecticEquiv n g).val (includeReal n a)) =
      complexMatrix g *ᵥ coords ℂ n (includeReal n a) := by
    rw [extend_include, he, he, ← hm]
    change Complex.ofRealHom ∘ coords ℝ n (matrixAut g a) = _
    rw [matrixAut_coords]
    exact funext fun i ↦ Complex.ofRealHom.map_mulVec _ _ i
  let a : RealSpace n := fun i ↦ ((v i).1.re, (v i).2.re)
  let b : RealSpace n := fun i ↦ ((v i).1.im, (v i).2.im)
  have hv : v = includeReal n a + Complex.I • includeReal n b := by
    funext i
    apply Prod.ext <;> simp [a, b, includeReal, mul_comm Complex.I, Complex.re_add_im]
  rw [hv, map_add, map_smul, map_add, map_smul, h, h, map_add, map_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul]

/-- Upper block `AZ+B` in the symplectic basis. -/
def numerator (g : Sp n) (Z : Siegel n) : Matrix (Fin n) (Fin n) ℂ :=
  (complexMatrix g).toBlocks₁₁ * Matrix.of Z.val + (complexMatrix g).toBlocks₁₂

/-- Lower block `CZ+D` in the symplectic basis. -/
def denominator (g : Sp n) (Z : Siegel n) : Matrix (Fin n) (Fin n) ℂ :=
  (complexMatrix g).toBlocks₂₁ * Matrix.of Z.val + (complexMatrix g).toBlocks₂₂

private theorem block_action (g : Sp n) (Z : Siegel n) (u : Fin n → ℂ) :
    coords ℂ n (extendReal (symplecticEquiv n g).val (graphVector Z.val u)) =
      Sum.elim (numerator g Z *ᵥ u) (denominator g Z *ᵥ u) := by
  rw [complex_action]
  conv => lhs; lhs; rw [← Matrix.fromBlocks_toBlocks (complexMatrix g)]
  rw [Matrix.fromBlocks_mulVec]
  simp only [numerator, denominator, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  rfl

private theorem graph_action (g : Sp n) (Z : Siegel n) (u : Fin n → ℂ) :
    extendReal (symplecticEquiv n g).val (graphVector Z.val u) =
      graphVector (g • Z).val (denominator g Z *ᵥ u) := by
  have ht : extendReal (symplecticEquiv n g).val (graphVector Z.val u) ∈ (ofSiegel (g • Z)).val 1 := by
    rw [ofSiegel_smul, smul_step]
    exact ⟨_, show graphVector Z.val u ∈ graphSpace Z.val from ⟨u, rfl⟩, rfl⟩
  apply congrArg Subtype.val (show (⟨_, ht⟩ : (ofSiegel (g • Z)).val 1) =
    ⟨_, show graphVector (g • Z).val (denominator g Z *ᵥ u) ∈ graphSpace (g • Z).val from
      ⟨_, rfl⟩⟩ from ?_)
  apply (graphEquiv _).injective
  funext i
  exact congrFun (block_action g Z u) (.inr i)

theorem denominator_isUnit (g : Sp n) (Z : Siegel n) : IsUnit (denominator g Z) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v h
  have he : graphVector Z.val u = graphVector Z.val v := by
    apply (extension (symplecticEquiv n g).val).injective
    exact (graph_action g Z u).trans (by rw [h, ← graph_action]; rfl)
  exact funext fun i ↦ congrArg Prod.snd (congrFun he i)

/-- The transported action has exactly the conventional formula `(AZ+B)(CZ+D)⁻¹`. -/
theorem siegel_fractional (g : Sp n) (Z : Siegel n) :
    Matrix.of (g • Z).val = numerator g Z * (denominator g Z)⁻¹ := by
  have he : Matrix.of (g • Z).val * denominator g Z = numerator g Z := by
    apply Matrix.mulVec_injective
    funext u
    rw [← Matrix.mulVec_mulVec]
    funext i
    have h := block_action g Z u
    rw [graph_action] at h
    exact congrFun h (.inl i)
  rw [← he, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (denominator_isUnit g Z)), Matrix.mul_one]

/-- Standard integral symplectic quotient with its quotient topology. -/
abbrev SiegelTarget (n : ℕ) := Quotient (MulAction.orbitRel (Sp n) (Siegel n))

def siegelQuotient (Z : Siegel n) : SiegelTarget n := Quotient.mk _ Z

theorem siegelQuotient_eq_iff {Z W : Siegel n} :
    siegelQuotient Z = siegelQuotient W ↔ ∃ g : Sp n, g • W = Z := by
  rw [siegelQuotient, siegelQuotient, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

theorem siegel_orbit_iff {P Q : PeriodDomain n} :
    siegelQuotient (siegelHomeomorph n P) = siegelQuotient (siegelHomeomorph n Q) ↔
      quotient P = quotient Q := by
  rw [siegelQuotient_eq_iff, quotient_eq_iff]
  simp only [siegel_smul, (siegelHomeomorph n).injective.eq_iff]
  exact ((symplecticEquiv n).surjective.exists (p := fun g ↦ g • Q = P)).symm

def orbitHomeomorph (n : ℕ) : PeriodTarget n ≃ₜ SiegelTarget n where
  toFun := Quotient.lift (fun P ↦ siegelQuotient (siegelHomeomorph n P))
    fun _ _ h ↦ siegel_orbit_iff.mpr (Quotient.sound h)
  invFun := Quotient.lift (fun Z ↦ quotient (ofSiegel Z)) fun Z W h ↦ by
    obtain ⟨g, hg⟩ := siegelQuotient_eq_iff.mp (show siegelQuotient Z = siegelQuotient W from
      Quotient.sound h)
    exact quotient_eq_iff.mpr ⟨symplecticEquiv n g, (ofSiegel_smul g W).symm.trans (congrArg _ hg)⟩
  left_inv q := by
    obtain ⟨P, rfl⟩ := Quotient.exists_rep q
    exact congrArg quotient ((siegelHomeomorph n).symm_apply_apply P)
  right_inv q := by
    obtain ⟨Z, rfl⟩ := Quotient.exists_rep q
    exact congrArg siegelQuotient ((siegelHomeomorph n).apply_symm_apply Z)
  continuous_toFun := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact continuous_quotient_mk'.comp (siegelHomeomorph n).continuous
  continuous_invFun := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact continuous_quotient_mk'.comp (siegelHomeomorph n).symm.continuous

@[simp] theorem orbitHomeomorph_quotient (F : PeriodDomain n) :
    orbitHomeomorph n (quotient F) = siegelQuotient (siegelHomeomorph n F) := rfl

/-- The product map in standard coordinates is represented by the diagonal period matrix. -/
theorem orbitHomeomorph_diagonal (z : Domain n) :
    ∃ Z : Siegel n, Matrix.of Z.val = Matrix.diagonal (fun i ↦ (z i : ℂ)) ∧
      orbitHomeomorph n (compare n (project z)) = siegelQuotient Z := by
  refine ⟨siegelHomeomorph n (diagonal z), ?_, rfl⟩
  ext i j
  rw [Matrix.diagonal_apply]
  exact matrix_diagonal z i j

section Standard
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
  {S : Set E} {f : E → PeriodTarget n}

/-- A holomorphic lift in the ordinary Siegel coordinates. -/
def SiegelLiftAt (S : Set E) (k : E → SiegelTarget n) (x : E) : Prop :=
  ∃ Z : E → Siegel n, (∀ i j, AnalyticAt ℂ (fun y ↦ (Z y).val i j) x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ S → k y = siegelQuotient (Z y)

theorem siegelLift_iff : SiegelLiftAt S (orbitHomeomorph n ∘ f) x ↔ FlagLiftAt S f x := by
  rw [flagLift_iff_siegel]
  have he (Z : Siegel n) : siegelQuotient Z = orbitHomeomorph n (quotient (ofSiegel Z)) :=
    congrArg siegelQuotient ((siegelHomeomorph n).apply_symm_apply Z).symm
  simp only [SiegelLiftAt, Function.comp_apply, he, (orbitHomeomorph n).injective.eq_iff]

theorem siegel_horizontal {Z : E → Siegel n}
    (h : ∀ i j, AnalyticAt ℂ (fun y ↦ (Z y).val i j) x) :
    HasSectionsAt (fun y ↦ (grading (ofSiegel (Z y))).step) x ∧
      HorizontalAt (fun y ↦ (grading (ofSiegel (Z y))).step) x := by
  have e : (fun y ↦ (grading (ofSiegel (Z y))).step) = (fun y ↦ (ofSiegel (Z y)).val) :=
    funext fun y ↦ funext (grading_step _)
  rw [e]
  refine ⟨MatrixAnalyticAt.sections (F := ofSiegel ∘ Z) ?_, horizontal (ofSiegel ∘ Z) x⟩
  intro i j
  simpa only [Function.comp_apply, matrix_ofSiegel] using h i j

theorem siegel_action_analytic {Z : E → Siegel n}
    (h : ∀ i j, AnalyticAt ℂ (fun y ↦ (Z y).val i j) x) (g : Sp n) (i j : Fin n) :
    AnalyticAt ℂ (fun y ↦ (g • Z y).val i j) x := by
  have ha : MatrixAnalyticAt (ofSiegel ∘ Z) x := by
    intro k l
    simpa only [Function.comp_apply, matrix_ofSiegel] using h k l
  simpa only [Function.comp_apply, ← ofSiegel_smul, matrix_ofSiegel] using
    (ha.sections.translate (symplecticEquiv n g)).matrix_analytic i j

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem siegel_finite (h : ∀ q, {y ∈ S | f y = q}.Finite) (q : SiegelTarget n) :
    {y ∈ S | (orbitHomeomorph n ∘ f) y = q}.Finite := by
  obtain ⟨r, rfl⟩ := (orbitHomeomorph n).surjective q
  simpa only [Function.comp_apply, (orbitHomeomorph n).injective.eq_iff] using h r

end Standard

abbrev surfaceSiegel := orbitHomeomorph 2 ∘ surfaceMap
abbrev coneSiegel := orbitHomeomorph 3 ∘ coneMap

open Surface in
theorem surface_siegel :
    ContinuousOn surfaceSiegel X ∧ (∀ q, {x ∈ X | surfaceSiegel x = q}.Finite) ∧
    (∀ q, {y ∈ Y | surfaceSiegel (resolve y) = q}.Finite) ∧
    (∀ y ∈ Y, SiegelLiftAt Y (surfaceSiegel ∘ resolve) y) ∧
    (∀ x ∈ X, SiegelLiftAt X surfaceSiegel x ↔ x ≠ singular (1/4)) ∧
    ¬ SiegelLiftAt X surfaceSiegel (singular (1/4)) := by
  obtain ⟨_, hc, hf, _, hr, _, hl, _⟩ := surface_comparison
  exact ⟨(orbitHomeomorph 2).continuous.comp_continuousOn hc, siegel_finite hf,
    siegel_finite hr.finite, fun y hy ↦ siegelLift_iff.mpr (flagAtlas_iff.mp hr.toFlagAtlas y hy),
    fun x hx ↦ siegelLift_iff.trans (hl x hx), fun h ↦ surface_no_lift (siegelLift_iff.mp h)⟩

open Cone in
theorem cone_siegel :
    ContinuousOn coneSiegel X ∧ (∀ q, {x ∈ X | coneSiegel x = q}.Finite) ∧
    (∀ i, ∀ y ∈ Y i, SiegelLiftAt (Y i) (coneSiegel ∘ resolve) y) ∧
    (∀ i q, {y ∈ offExceptional i | coneSiegel (resolve y) = q}.Finite) ∧
    (¬ {y ∈ Y true | coneSiegel (resolve y) = coneSiegel (vertex (1/4))}.Countable) ∧
    (∀ x ∈ X, SiegelLiftAt X coneSiegel x ↔ x ≠ vertex (1/4)) ∧
    ¬ SiegelLiftAt X coneSiegel (vertex (1/4)) := by
  obtain ⟨_, hc, hf, _, hr, ho, _, _, hl, _⟩ := cone_comparison
  refine ⟨(orbitHomeomorph 3).continuous.comp_continuousOn hc, siegel_finite hf,
    fun i y hy ↦ siegelLift_iff.mpr (flagAtlas_iff.mp (hr i) y hy),
    fun i ↦ siegel_finite (ho i).finite, ?_, fun x hx ↦ siegelLift_iff.trans (hl x hx),
    fun h ↦ cone_no_lift (siegelLift_iff.mp h)⟩
  simpa only [coneSiegel, coneMap, Function.comp_apply, (orbitHomeomorph 3).injective.eq_iff,
    (compare 3).injective.eq_iff] using uncountable_resolved_fiber

end Q478.Twelve.LegendreProduct.PolarizedOrbit
