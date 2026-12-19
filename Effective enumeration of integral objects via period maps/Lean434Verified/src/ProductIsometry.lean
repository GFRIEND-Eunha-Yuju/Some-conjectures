import Q478.LegendreProduct
import Q478.HodgeLocal

/-!
# Real polarized product periods in Section 7

The marked real space is the direct sum of `n` real planes. We identify its scalar
extension, alternating form and changes of marking with the complex data used by
`LegendreProduct`. The group includes the permutations of all factors.
-/

noncomputable section
open Filter Topology Set UpperHalfPlane Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups ComplexConjugate TensorProduct
open Q478.Hodge.HodgeGrading

namespace Q478.Twelve.LegendreProduct
open WeightOne

variable {n : ℕ}

/-! ## Real polarization and its complexification -/

abbrev RealSpace (n : ℕ) := Fin n → ℝ × ℝ

/-- The same sign convention as `WeightOne.form`. -/
def blockForm (K : Type) [Field K] (n : ℕ) : LinearMap.BilinForm K (Fin n → K × K) where
  toFun v :=
    { toFun := fun w ↦ ∑ i, ((v i).2 * (w i).1 - (v i).1 * (w i).2)
      map_add' := by
        intro x y
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
        ring
      map_smul' := by
        intro a x
        simp only [RingHom.id_apply, smul_eq_mul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro v
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Prod.fst_add,
      Prod.snd_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro v
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

abbrev realForm (n : ℕ) : LinearMap.BilinForm ℝ (RealSpace n) := blockForm ℝ n
abbrev complexForm (n : ℕ) : LinearMap.BilinForm ℂ (Space n) := blockForm ℂ n

theorem complexForm_apply (v w : Space n) : complexForm n v w = sumForm v w := rfl

theorem blockForm_alt (K : Type) [Field K] (n : ℕ) : (blockForm K n).IsAlt := by
  intro v
  change ∑ i, ((v i).2 * (v i).1 - (v i).1 * (v i).2) = 0
  exact Finset.sum_eq_zero fun i _ ↦ sub_eq_zero.mpr (mul_comm (v i).2 (v i).1)

theorem blockForm_nondegenerate (K : Type) [Field K] (n : ℕ) :
    (blockForm K n).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro v h
  funext i
  have hv (a b : K) : (v i).2 * a - (v i).1 * b = 0 := by
    let w : Fin n → K × K := fun j ↦ if j = i then (a,b) else 0
    have e := h w
    change ∑ j, ((v j).2 * (w j).1 - (v j).1 * (w j).2) = 0 at e
    rw [Finset.sum_eq_single i] at e
    · simpa [w] using e
    · intro j _ hj
      simp [w,hj]
    · simp
  exact Prod.ext (by simpa using hv 0 1) (by simpa using hv 1 0)

theorem realSpace_rank (n : ℕ) : Module.finrank ℝ (RealSpace n) = n * 2 := by
  simp [RealSpace, Module.finrank_pi_fintype, Module.finrank_prod]

theorem space_rank (n : ℕ) : Module.finrank ℂ (Space n) = n * 2 := by
  simp [Space, V, Module.finrank_pi_fintype, Module.finrank_prod]

/-- Inclusion of the real part of the complexified space. -/
def includeReal (n : ℕ) : RealSpace n →ₗ[ℝ] Space n where
  toFun v i := ((v i).1, (v i).2)
  map_add' := by intro x y; funext i; simp
  map_smul' := by intro a x; funext i; simp [Complex.real_smul]

theorem includeReal_injective (n : ℕ) : Function.Injective (includeReal n) := by
  intro x y h
  funext i
  simpa [includeReal, Prod.ext_iff] using congrFun h i

theorem includeReal_form (v w : RealSpace n) :
    complexForm n (includeReal n v) (includeReal n w) = (realForm n v w : ℂ) := by
  simp [complexForm, realForm, blockForm, includeReal]

theorem includeReal_fixed (v : RealSpace n) :
    realStructure (includeReal n v) = includeReal n v := by
  funext i
  simp [realStructure, includeReal, bar]

theorem lift_includeReal_surjective (n : ℕ) :
    Function.Surjective ((includeReal n).liftBaseChange ℂ) := by
  intro v
  let a : RealSpace n := fun i ↦ ((v i).1.re, (v i).2.re)
  let b : RealSpace n := fun i ↦ ((v i).1.im, (v i).2.im)
  refine ⟨1 ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b, ?_⟩
  rw [map_add, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul]
  funext i
  apply Prod.ext <;> simp [a, b, includeReal, mul_comm Complex.I, Complex.re_add_im]

/-- The scalar extension identifies the actual tensor product with `Space n`. -/
def complexify (n : ℕ) : (ℂ ⊗[ℝ] RealSpace n) ≃ₗ[ℂ] Space n :=
  LinearEquiv.ofBijective ((includeReal n).liftBaseChange ℂ) (by
    have h : Module.finrank ℂ (ℂ ⊗[ℝ] RealSpace n) = Module.finrank ℂ (Space n) := by
      rw [Module.finrank_baseChange, realSpace_rank, space_rank]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mpr
      (lift_includeReal_surjective n), lift_includeReal_surjective n⟩)

@[simp] theorem complexify_tmul (a : ℂ) (v : RealSpace n) :
    complexify n (a ⊗ₜ[ℝ] v) = a • includeReal n v := rfl

theorem complexify_conj (a : ℂ) (v : RealSpace n) :
    realStructure (complexify n (a ⊗ₜ[ℝ] v)) = complexify n (conj a ⊗ₜ[ℝ] v) := by
  funext i
  simp [complexify_tmul, realStructure, includeReal, bar]

theorem complexify_form (x y : ℂ ⊗[ℝ] RealSpace n) :
    complexForm n (complexify n x) (complexify n y) = (realForm n).baseChange ℂ x y := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul a v =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul b w =>
      rw [complexify_tmul, complexify_tmul, map_smul, map_smul, LinearMap.smul_apply,
        includeReal_form, LinearMap.BilinForm.baseChange_tmul, Complex.real_smul]
      simp only [smul_eq_mul]
      ring

/-- A bundled isometry with the scalar extension of the real polarization. -/
def complexifiedPolarization (n : ℕ) :
    ((realForm n).baseChange ℂ).IsometryEquiv (complexForm n) where
  toLinearEquiv := complexify n
  map_app' := complexify_form

/-! ## A faithful representation by real linear isometries -/

/-- Independent real matrices act after relabelling the source factors. -/
def realChange (γ : Γ n) : RealSpace n →ₗ[ℝ] RealSpace n where
  toFun v i :=
    let g := (γ.left i).val.val
    let w := v (γ.right.symm i)
    (g 0 0 * w.1 + g 0 1 * w.2, g 1 0 * w.1 + g 1 1 * w.2)
  map_add' := by
    intro x y
    funext i
    apply Prod.ext <;> simp <;> ring
  map_smul' := by
    intro a x
    funext i
    apply Prod.ext <;> simp <;> ring

theorem includeReal_change (γ : Γ n) (v : RealSpace n) :
    includeReal n (realChange γ v) = change γ (includeReal n v) := by
  funext i
  simp [includeReal, realChange, change, act]

theorem realChange_mul (γ δ : Γ n) (v : RealSpace n) :
    realChange (γ * δ) v = realChange γ (realChange δ v) := by
  apply includeReal_injective n
  simp only [includeReal_change, change_mul]

theorem realChange_one (v : RealSpace n) : realChange 1 v = v := by
  apply includeReal_injective n
  rw [includeReal_change, change_one]

def realRepresentation (n : ℕ) : Γ n →* (RealSpace n ≃ₗ[ℝ] RealSpace n) where
  toFun γ := LinearEquiv.ofLinearMap (realChange γ) (realChange γ⁻¹)
    (by apply LinearMap.ext; intro v; simp [← realChange_mul, realChange_one])
    (by apply LinearMap.ext; intro v; simp [← realChange_mul, realChange_one])
  map_one' := LinearEquiv.ext realChange_one
  map_mul' γ δ := LinearEquiv.ext (realChange_mul γ δ)

@[simp] theorem realRepresentation_apply (γ : Γ n) (v : RealSpace n) :
    realRepresentation n γ v = realChange γ v := rfl

theorem real_isometry (γ : Γ n) (v w : RealSpace n) :
    realForm n (realRepresentation n γ v) (realRepresentation n γ w) = realForm n v w := by
  apply Complex.ofReal_injective
  rw [← includeReal_form, ← includeReal_form, realRepresentation_apply, realRepresentation_apply,
    includeReal_change, includeReal_change, complexForm_apply, complexForm_apply, change_isometry]

def realIsometry (γ : Γ n) : (realForm n).IsometryEquiv (realForm n) where
  toLinearEquiv := realRepresentation n γ
  map_app' := real_isometry γ

/-- The action on the marked space is faithful even though the induced action on
flags has a kernel. Constant test vectors recover the matrices, and supported
vectors then recover the permutation. -/
theorem realRepresentation_injective (n : ℕ) : Function.Injective (realRepresentation n) := by
  rw [injective_iff_map_eq_one]
  intro γ h
  have he (v : RealSpace n) (i : Fin n) : realChange γ v i = v i := by
    change realRepresentation n γ v i = v i
    rw [h]
    rfl
  have hm (i : Fin n) : γ.left i = 1 := by
    have hx := he (fun _ ↦ (1,0)) i
    have hy := he (fun _ ↦ (0,1)) i
    simp [realChange] at hx hy
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.ext
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hx, hy]
  apply SemidirectProduct.ext (funext hm)
  apply Equiv.ext
  intro i
  suffices h : γ.right.symm i = i by
    exact (congrArg γ.right h).symm.trans (γ.right.apply_symm_apply i)
  by_contra hne
  have hi := he (fun j ↦ if j = i then (1,0) else 0) i
  simp [realChange, hne] at hi

/-- Conjugate a real map's scalar extension by the fixed tensor identification. -/
def extendReal (g : RealSpace n ≃ₗ[ℝ] RealSpace n) : Space n →ₗ[ℂ] Space n :=
  (complexify n).toLinearMap ∘ₗ g.toLinearMap.baseChange ℂ ∘ₗ (complexify n).symm.toLinearMap

theorem complexify_change (γ : Γ n) (x : ℂ ⊗[ℝ] RealSpace n) :
    complexify n ((realRepresentation n γ).toLinearMap.baseChange ℂ x) =
      change γ (complexify n x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v => simp [includeReal_change]

theorem extendReal_eq_change (γ : Γ n) : extendReal (realRepresentation n γ) = change γ := by
  apply LinearMap.ext
  intro v
  change complexify n ((realRepresentation n γ).toLinearMap.baseChange ℂ
    ((complexify n).symm v)) = _
  rw [complexify_change, LinearEquiv.apply_symm_apply]

/-- The actual subgroup of real linear automorphisms used for all overlaps. -/
def markingGroup (n : ℕ) : Subgroup (RealSpace n ≃ₗ[ℝ] RealSpace n) :=
  (realRepresentation n).range

theorem countable_markingGroup (n : ℕ) : Countable (markingGroup n) := by
  let : Countable (Γ n) := countable_Γ n
  exact Set.countable_range (realRepresentation n)

theorem marking_isometry {g : RealSpace n ≃ₗ[ℝ] RealSpace n} (hg : g ∈ markingGroup n)
    (v w : RealSpace n) : realForm n (g v) (g w) = realForm n v w := by
  obtain ⟨γ, rfl⟩ := hg
  exact real_isometry γ v w

/-! ## Pure filtrations and the real marking group -/

theorem fixed_iff_real (v : Space n) :
    realStructure v = v ↔ ∃ u : RealSpace n, includeReal n u = v := by
  constructor
  · intro h
    refine ⟨fun i ↦ ((v i).1.re, (v i).2.re), ?_⟩
    funext i
    exact Prod.ext (Complex.conj_eq_iff_re.mp (congrArg Prod.fst (congrFun h i)))
      (Complex.conj_eq_iff_re.mp (congrArg Prod.snd (congrFun h i)))
  · rintro ⟨u, rfl⟩
    exact includeReal_fixed u

theorem conjugate_rank (z : Domain n) : Module.finrank ℂ (conjugate z) = n := by
  have h := Submodule.finrank_add_eq_of_isCompl (hodge_split z)
  rw [hodge_rank, space_rank] at h
  omega

/-- Recover the product domain intrinsically among subspaces of the direct sum. -/
def ProductPlane (L : Submodule ℂ (Space n)) : Prop :=
  ∃ P : Fin n → Submodule ℂ V, (∀ i, Polarized (P i)) ∧ Submodule.pi univ P = L

theorem productPlane_iff {L : Submodule ℂ (Space n)} :
    ProductPlane L ↔ ∃! z : Domain n, hodge z = L := by
  constructor
  · rintro ⟨P, h, rfl⟩
    choose z hz using fun i ↦ (exists_unique_coordinate (h i)).exists
    have he : hodge z = Submodule.pi univ P := congrArg (Submodule.pi univ) (funext hz)
    exact ⟨z, he, fun _ e ↦ hodge_injective (e.trans he.symm)⟩
  · rintro ⟨z, rfl, _⟩
    exact ⟨fun i ↦ line (z i), fun i ↦ polarized (z i), rfl⟩

/-- All steps, with the indexing convention used by `flags`. -/
def periodFlag (z : Domain n) : ℤ → Submodule ℂ (Space n) := flags id z

theorem periodFlag_one (z : Domain n) : periodFlag z 1 = hodge z := flag_one id z

/-- The weight-one Hodge numbers are `(n,n)` and the sign convention is `iQ(v,v̅)>0`. -/
structure PureWeightOne (F : ℤ → Submodule ℂ (Space n)) : Prop where
  decreasing : Antitone F
  exhaustive : ∀ p, p ≤ 0 → F p = ⊤
  separated : ∀ p, 1 < p → F p = ⊥
  rank : Module.finrank ℂ (F 1) = n
  opposed : ∃ W : Submodule ℂ (Space n), IsCompl (F 1) W ∧ Module.finrank ℂ W = n ∧
    ∀ v, realStructure v ∈ W ↔ v ∈ F 1
  isotropic : ∀ v ∈ F 1, ∀ w ∈ F 1, complexForm n v w = 0
  positive : ∀ v ∈ F 1, v ≠ 0 → ∃ r : ℝ, 0 < r ∧ Complex.I * complexForm n v (realStructure v) = r

theorem pure_periodFlag (z : Domain n) : PureWeightOne (periodFlag z) := by
  have h₀ (p : ℤ) (hp : p ≤ 0) : periodFlag z p = ⊤ := by simp [periodFlag, flags, hp]
  have h₂ (p : ℤ) (hp : 1 < p) : periodFlag z p = ⊥ := by
    simp [periodFlag, flags, show ¬ p ≤ 0 by omega, show p ≠ 1 by omega]
  refine ⟨?_, h₀, h₂, by rw [periodFlag_one, hodge_rank], ?_, ?_, ?_⟩
  · intro p q hpq
    by_cases hp : p ≤ 0
    · rw [h₀ p hp]
      exact le_top
    by_cases hq : 1 < q
    · rw [h₂ q hq]
      exact bot_le
    exact le_of_eq (congrArg _ (show q = p by omega))
  · rw [periodFlag_one]
    exact ⟨conjugate z, hodge_split z, conjugate_rank z, conjugate_iff_mem z⟩
  · rw [periodFlag_one]
    exact fun _ hv _ hw ↦ sum_isotropic hv hw
  · rw [periodFlag_one]
    intro v hv hne
    refine ⟨_, sum_positive hv hne, ?_⟩
    rw [complexForm_apply, sumForm, Finset.mul_sum, Complex.re_sum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change Complex.I * form (v i) (bar (v i)) = _
    simp only [realStructure, polarization_formula (hv i (mem_univ _)), Complex.ofReal_re]

theorem change_periodFlag (γ : Γ n) (z : Domain n) (p : ℤ) :
    (periodFlag z p).map (change γ) = periodFlag (γ • z) p := by
  by_cases hp : p ≤ 0
  · rw [(pure_periodFlag z).exhaustive p hp, (pure_periodFlag _).exhaustive p hp,
      Submodule.map_top, LinearMap.range_eq_top]
    exact (sumRepresentation n γ).surjective
  by_cases h : p = 1
  · rw [h, periodFlag_one, periodFlag_one, change_hodge]
  have h₂ : 1 < p := by omega
  rw [(pure_periodFlag z).separated p h₂, (pure_periodFlag _).separated p h₂, Submodule.map_bot]

theorem change_conjugate (γ : Γ n) (z : Domain n) :
    (conjugate z).map (change γ) = conjugate (γ • z) := by
  have hi (v : Space n) : realStructure (realStructure v) = v := by
    funext i
    simp [realStructure, bar]
  have hm (δ : Γ n) (w : Domain n) (v : Space n) (hv : v ∈ conjugate w) :
      change δ v ∈ conjugate (δ • w) := by
    have hr : realStructure v ∈ hodge w := (conjugate_iff_mem w _).mp (by rwa [hi])
    have he : change δ (realStructure v) ∈ (hodge w).map (change δ) := ⟨_, hr, rfl⟩
    rw [change_hodge, change_real] at he
    simpa only [hi] using (conjugate_iff_mem _ _).mpr he
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact hm γ z v hv
  · intro v hv
    exact ⟨change γ⁻¹ v, by
      change change γ⁻¹ v ∈ conjugate z
      simpa only [inv_smul_smul] using hm γ⁻¹ _ v hv,
      by rw [← change_mul, mul_inv_cancel, change_one]⟩

/-- A single member of a fixed countable real isometry group transports every
filtration step. This also characterizes equality in the original product quotient. -/
theorem project_eq_iff_real {z w : Domain n} : project z = project w ↔
    ∃ g ∈ markingGroup n, ∀ p, (periodFlag w p).map (extendReal g) = periodFlag z p := by
  constructor
  · intro h
    obtain ⟨γ, hγ⟩ := project_eq_iff_hodge.mp h
    rw [change_hodge, hodge_injective.eq_iff] at hγ
    refine ⟨realRepresentation n γ, ⟨γ, rfl⟩, fun p ↦ ?_⟩
    rw [extendReal_eq_change, change_periodFlag, hγ]
  · rintro ⟨g, ⟨γ, rfl⟩, hg⟩
    apply project_eq_iff_hodge.mpr
    exact ⟨γ, by simpa only [periodFlag_one, extendReal_eq_change] using hg 1⟩

/-- The fixed domain data in Definition 1.2, shared by every chart of a product. -/
structure RealPolarizedDomain (n : ℕ) : Prop where
  dimension : Module.finrank ℝ (RealSpace n) = n * 2
  alternating : (realForm n).IsAlt
  nondegenerate : (realForm n).Nondegenerate
  complexification : ∀ x y, complexForm n (complexify n x) (complexify n y) =
    (realForm n).baseChange ℂ x y
  realPart : ∀ v : Space n, realStructure v = v ↔ ∃ u, includeReal n u = v
  faithful : Function.Injective (realRepresentation n)
  countable : Countable (markingGroup n)
  isometries : ∀ g ∈ markingGroup n, ∀ v w, realForm n (g v) (g w) = realForm n v w
  pure : ∀ z : Domain n, PureWeightOne (periodFlag z)
  equivariant : ∀ (γ : Γ n) (z : Domain n) p,
    (periodFlag z p).map (extendReal (realRepresentation n γ)) = periodFlag (γ • z) p
  orbits : ∀ z w : Domain n, project z = project w ↔
    ∃ g ∈ markingGroup n, ∀ p, (periodFlag w p).map (extendReal g) = periodFlag z p

theorem real_polarized_domain (n : ℕ) : RealPolarizedDomain n :=
  ⟨realSpace_rank n, blockForm_alt _ _, blockForm_nondegenerate _ _, complexify_form,
    fixed_iff_real, realRepresentation_injective n, countable_markingGroup n,
    fun _ hg ↦ marking_isometry hg, pure_periodFlag,
    fun γ z p ↦ by rw [extendReal_eq_change, change_periodFlag], fun _ _ ↦ project_eq_iff_real⟩

/-! ## Analytic open covers, arbitrary choices of charts and discrete fibres -/

section Charts
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Set E} {f : E → Target n}

/-- A representative holomorphic on an ambient open set. Only the quotient
identity is restricted to the analytic locus `S`. -/
structure PeriodPatch (S : Set E) (f : E → Target n) where
  U : Set E
  isOpen : IsOpen U
  lift : E → Domain n
  analytic : ∀ x ∈ U, AnalyticLift lift x
  projects : ∀ x ∈ U, x ∈ S → f x = project (lift x)

def PeriodPatch.source (C : PeriodPatch S f) := C.U ∩ S

theorem patch_iff_lift {x : E} : (∃ C : PeriodPatch S f, x ∈ C.U) ↔ LiftAt S f x := by
  constructor
  · rintro ⟨C, hx⟩
    exact ⟨C.lift, C.analytic x hx, (C.isOpen.eventually_mem hx).mono (C.projects · ·)⟩
  · intro h
    obtain ⟨l, hl⟩ := horizontalLiftAt_iff.mpr h
    obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp hl
    exact ⟨⟨U, ho, l, fun _ hy ↦ (hu hy).1, fun _ hy ↦ (hu hy).2.2.2.2⟩, hx⟩

/-- Any two lifts, possibly on different spaces, are related by a real isometry
at exactly the pairs of points having equal quotient period. -/
theorem PeriodPatch.orbit_iff {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {T : Set E'} {k : E' → Target n} (C : PeriodPatch S f) (D : PeriodPatch T k)
    {x : E} {y : E'} (hx : x ∈ C.source) (hy : y ∈ D.source) :
    f x = k y ↔ ∃ g ∈ markingGroup n, ∀ p,
      (flags D.lift y p).map (extendReal g) = flags C.lift x p := by
  rw [C.projects x hx.1 hx.2, D.projects y hy.1 hy.2]
  exact project_eq_iff_real

theorem PeriodPatch.finite_flags (C : PeriodPatch S f)
    (hf : ∀ q, {x ∈ S | f x = q}.Finite) (L : ℤ → Submodule ℂ (Space n)) :
    {x ∈ C.source | flags C.lift x = L}.Finite := by
  rcases ({x ∈ C.source | flags C.lift x = L}).eq_empty_or_nonempty with h | ⟨y, _, rfl⟩
  · rw [h]
    exact finite_empty
  refine (hf (project (C.lift y))).subset ?_
  rintro x ⟨hx, he⟩
  have h := congrFun he 1
  rw [flag_one, flag_one, hodge_injective.eq_iff] at h
  exact ⟨hx.2, (C.projects x hx.1 hx.2).trans (congrArg project h)⟩

theorem PeriodPatch.isolated (C : PeriodPatch S f) (hf : ∀ q, {x ∈ S | f x = q}.Finite) :
    Q478.Hodge.isolatedFibres (fun x : C.source ↦ flags C.lift x.val) := by
  intro x
  let B := {y ∈ C.source | flags C.lift y = flags C.lift x.val} \ {x.val}
  have hc : IsClosed B := (C.finite_flags hf _).sdiff.isClosed
  refine ⟨Subtype.val ⁻¹' Bᶜ, hc.isOpen_compl.preimage continuous_subtype_val,
    fun h ↦ h.2 rfl, ?_⟩
  intro y hy he
  apply Subtype.ext
  by_contra h
  exact hy ⟨⟨y.property, he⟩, h⟩

/-- A relative open cover with horizontal pure lifts and orbit compatibility.
This part also holds along the exceptional divisor of the threefold. -/
structure RealPeriodAtlas (S : Set E) (f : E → Target n) : Prop where
  domain : RealPolarizedDomain n
  cover : (⋃ C : PeriodPatch S f, C.source) = S
  openSource : ∀ C : PeriodPatch S f, IsOpen ((Subtype.val : S → E) ⁻¹' C.U)
  horizontal : ∀ (C : PeriodPatch S f) x, x ∈ C.U → AnalyticLift C.lift x ∧
    PureWeightOne (flags C.lift x) ∧ HasSectionsAt (flags C.lift) x ∧ HorizontalAt (flags C.lift) x
  arrows : ∀ (C D : PeriodPatch S f) x y, x ∈ C.source → y ∈ D.source →
    (f x = f y ↔ ∃ g ∈ markingGroup n, ∀ p,
      (flags D.lift y p).map (extendReal g) = flags C.lift x p)

/-- The finite-fibre case of Definition 1.2 on the given complex locus.
The last field is the upstream pointwise isolated-fibre predicate. -/
structure FinitePeriodAtlas (S : Set E) (f : E → Target n) : Prop extends RealPeriodAtlas S f where
  finite : ∀ q, {x ∈ S | f x = q}.Finite
  discrete : ∀ (C : PeriodPatch S f) L, {x ∈ C.source | flags C.lift x = L}.Finite ∧
    IsDiscrete {x ∈ C.source | flags C.lift x = L}
  isolated : ∀ C : PeriodPatch S f,
    Q478.Hodge.isolatedFibres (fun x : C.source ↦ flags C.lift x.val)

theorem real_atlas_of_lifts (hl : ∀ x ∈ S, HorizontalLiftAt S f x) : RealPeriodAtlas S f := by
  refine ⟨real_polarized_domain n, ?_, fun C ↦ C.isOpen.preimage continuous_subtype_val,
    fun C x hx ↦ ⟨C.analytic x hx, pure_periodFlag (C.lift x), sections_flags (C.analytic x hx),
      horizontal_flags _ _⟩, fun C D _ _ hx hy ↦ C.orbit_iff D hx hy⟩
  ext x
  constructor
  · intro h
    obtain ⟨_, hx⟩ := mem_iUnion.mp h
    exact hx.2
  · intro hx
    obtain ⟨C, h⟩ := patch_iff_lift.mpr (horizontalLiftAt_iff.mp (hl x hx))
    exact mem_iUnion.mpr ⟨C, h, hx⟩

theorem finite_atlas_of_lifts (hf : ∀ q, {x ∈ S | f x = q}.Finite)
    (hl : ∀ x ∈ S, HorizontalLiftAt S f x) : FinitePeriodAtlas S f :=
  ⟨real_atlas_of_lifts hl, hf, fun C L ↦ ⟨C.finite_flags hf L, (C.finite_flags hf L).isDiscrete⟩,
    fun C ↦ C.isolated hf⟩

/-- A cover using only patches with discrete lift fibres. We allow arbitrary choices
of patches and require no global finiteness for this predicate. -/
def DiscretePeriodCover (S : Set E) (f : E → Target n) : Prop :=
  ∀ x ∈ S, ∃ C : PeriodPatch S f, x ∈ C.U ∧
    ∀ L, IsDiscrete {y ∈ C.source | flags C.lift y = L}

theorem FinitePeriodAtlas.discrete_cover (h : FinitePeriodAtlas S f) :
    DiscretePeriodCover S f := by
  intro x hx
  rw [← h.cover] at hx
  obtain ⟨C, hC⟩ := mem_iUnion.mp hx
  exact ⟨C, hC.1, fun L ↦ (h.discrete C L).2⟩

/-- Second countability and countability of the marking group force every
quotient fibre of a discrete lift atlas to be countable. -/
theorem DiscretePeriodCover.countable_fibers [SecondCountableTopology E]
    (h : DiscretePeriodCover S f) (q : Target n) : {x ∈ S | f x = q}.Countable := by
  let : Countable (Γ n) := countable_Γ n
  let P := {C : PeriodPatch S f // ∀ L, IsDiscrete {y ∈ C.source | flags C.lift y = L}}
  have hc : S ⊆ ⋃ C : P, C.val.U := by
    intro x hx
    obtain ⟨C, hU, hd⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨C, hd⟩, hU⟩
  obtain ⟨r, hr, hcov⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    (fun C : P ↦ C.val.U) (fun C ↦ C.val.isOpen) hc
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  let F (C : P) (γ : Γ n) := {x ∈ C.val.source | flags C.val.lift x = periodFlag (γ • z)}
  have hf (C : P) (γ : Γ n) : (F C γ).Countable :=
    (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete (C.property _)
  refine (hr.biUnion (fun C _ ↦ countable_iUnion (hf C))).mono ?_
  rintro x ⟨hx, he⟩
  obtain ⟨C, hC, hu⟩ := mem_iUnion₂.mp (hcov hx)
  have hp : project (C.val.lift x) = project z := (C.val.projects x hu hx).symm.trans he
  rw [project, project, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hp
  obtain ⟨γ, hγ⟩ := hp
  exact mem_iUnion₂.mpr ⟨C, hC, mem_iUnion.mpr ⟨γ, ⟨hu, hx⟩, congrArg periodFlag hγ.symm⟩⟩

end Charts

/-! ## The actual open set of Legendre parameters -/

def parameterDomain (n : ℕ) : Set (Fin n → ℂ) := {t | ∀ i, Valid (t i)}

theorem isOpen_parameterDomain (n : ℕ) : IsOpen (parameterDomain n) := by
  rw [parameterDomain, ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_ne_fun (continuous_apply i) continuous_const).inter
    (isOpen_ne_fun (continuous_apply i) continuous_const)

/-- Every matching of the unordered factors contributes at most six parameters
per entry. Repeated invariants can only reduce the size of the union. -/
theorem product_fiber_bound (q : Target n) :
    {t ∈ parameterDomain n | productPeriod t = q}.ncard ≤ n.factorial * 6 ^ n := by
  classical
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  let A (i : Fin n) := (legendreFiber_finite (LegendrePeriod.modularJ (z i))).toFinset
  let B (σ : Equiv.Perm (Fin n)) : Finset (Fin n → ℂ) := Fintype.piFinset (fun i ↦ A (σ i))
  have hs : {t ∈ parameterDomain n | productPeriod t = project z} ⊆
      ⋃ σ, (B σ : Set (Fin n → ℂ)) := by
    rintro t ⟨ht, he⟩
    obtain ⟨σ, hσ⟩ := coarse_eq_project_iff.mp he
    refine mem_iUnion.mpr ⟨σ, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    exact (legendreFiber_finite _).mem_toFinset.mpr ⟨(ht i).1, (ht i).2, hσ i⟩
  refine (Set.ncard_le_ncard hs (finite_iUnion fun σ ↦ (B σ).finite_toSet)).trans ?_
  refine (Set.ncard_iUnion_le_of_fintype (fun σ ↦ (B σ : Set (Fin n → ℂ)))).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), 6 ^ n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Set.ncard_coe_finset, Fintype.card_piFinset]
      calc
        _ ≤ ∏ _ : Fin n, 6 := by
          apply Finset.prod_le_prod
          intro i _
          exact (Set.ncard_eq_toFinset_card _ (legendreFiber_finite _)).symm.le.trans
            (legendreFiber_ncard_le _)
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm]

theorem continuous_productPeriod (n : ℕ) : ContinuousOn productPeriod (parameterDomain n) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  apply (continuous_coarse n).continuousAt.comp
    (f := fun x : Fin n → ℂ ↦ fun i ↦ Branch.legendreJ (x i))
  apply continuousAt_pi.mpr
  intro i
  have h : (1 : ℂ) - t i ≠ 0 := sub_ne_zero.mpr (ht i).2.symm
  unfold Branch.legendreJ
  exact ContinuousAt.div (by fun_prop) (by fun_prop)
    (mul_ne_zero (pow_ne_zero _ (ht i).1) (pow_ne_zero _ h))

/-- Definition 1.2 on the product of punctured lines, including a uniform bound. -/
theorem product_isometry (n : ℕ) :
    IsOpen (parameterDomain n) ∧ ContinuousOn productPeriod (parameterDomain n) ∧
    FinitePeriodAtlas (parameterDomain n) productPeriod ∧
    ∀ q : Target n, {t ∈ parameterDomain n | productPeriod t = q}.ncard ≤ n.factorial * 6 ^ n := by
  refine ⟨isOpen_parameterDomain n, continuous_productPeriod n,
    finite_atlas_of_lifts product_fibers ?_, product_fiber_bound⟩
  intro t ht
  apply local_product id _ ht (Eventually.of_forall fun _ _ ↦ rfl)
  intro i
  exact (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt t

theorem surface_normalization_atlas :
    FinitePeriodAtlas Surface.Y (Surface.periodMap ∘ Surface.resolve) :=
  finite_atlas_of_lifts Surface.finite_resolved_fibers fun _ ↦ Surface.resolved_lift

theorem cone_resolution_atlas (i : Bool) :
    RealPeriodAtlas (Cone.Y i) (Cone.periodMap ∘ Cone.resolve) :=
  real_atlas_of_lifts fun _ ↦ Cone.resolved_lift

/-- The two resolution charts use the very same real isometries at all arrows
lying over a common point, including arrows on the exceptional divisor. -/
theorem cone_resolution_arrows {i j : Bool}
    (C : PeriodPatch (Cone.Y i) (Cone.periodMap ∘ Cone.resolve))
    (D : PeriodPatch (Cone.Y j) (Cone.periodMap ∘ Cone.resolve))
    {x y : ℂ × Cone.Ambient} (hx : x ∈ C.source) (hy : y ∈ D.source)
    (h : Cone.resolve x = Cone.resolve y) :
    ∃ g ∈ markingGroup 3, ∀ p, (flags D.lift y p).map (extendReal g) = flags C.lift x p :=
  (C.orbit_iff D hx hy).mp (congrArg Cone.periodMap h)

/-! ## The precise locus of lifting on the original spaces

On a chart where `q ≠ 0` and `u² = q (1 - 4s)`, a local analytic square root
of `q` turns `u` into a square root of `1 - 4s`. This works on the branch
hyperplane as long as an auxiliary coordinate is nonzero.
-/

section Parameters
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E} {x : E}

private theorem local_parameter (hx : x ∈ S) {s q u : E → ℂ} (hs : s x ≠ 0)
    (hq : AnalyticAt ℂ q x) (hu : AnalyticAt ℂ u x) (hne : q x ≠ 0)
    (he : ∀ y ∈ S, u y ^ 2 = q y * (1 - 4 * s y)) :
    ∃ t : E → ℂ, AnalyticAt ℂ t x ∧ Valid (t x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ S → branchJ (s y) = Branch.legendreJ (t y) := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (q x) (by decide : 0 < 2)
  have hv₀ : v ≠ 0 := fun h ↦ hne (by rw [← hv, h, zero_pow (by decide : 2 ≠ 0)])
  have hp : AnalyticAt ℂ (fun a : ℂ ↦ a ^ 2) v := analyticAt_id.fun_pow 2
  have hd : deriv (fun a : ℂ ↦ a ^ 2) v ≠ 0 := by rw [deriv_pow_field]; norm_num [hv₀]
  obtain ⟨r, hr, hr₀, hr₂⟩ : ∃ r : E → ℂ, AnalyticAt ℂ r x ∧ r x = v ∧
      ∀ᶠ y in 𝓝 x, r y ^ 2 = q y := by
    refine ⟨_, (hp.analyticAt_localInverse hd).comp_of_eq hq hv.symm, ?_, ?_⟩
    · rw [Function.comp_apply, ← hv]
      exact (hp.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
    · have ht : Tendsto q (𝓝 x) (𝓝 (v ^ 2)) := by rw [hv]; exact hq.continuousAt
      exact ht.eventually (hp.hasStrictDerivAt.eventually_right_inverse hd)
  have hrne : r x ≠ 0 := hr₀ ▸ hv₀
  let t := fun y ↦ (1 + u y / r y) / 2
  have ht : ∀ᶠ y in 𝓝 x, y ∈ S → t y * (1 - t y) = s y := by
    filter_upwards [hr₂, hr.continuousAt.eventually_ne hrne] with y hy hne' hS
    apply (Branch.surfaceChartInverse two_ne_zero _).1
    rw [div_pow, he y hS, ← hy, mul_div_cancel_left₀ _ (pow_ne_zero _ hne')]
  have htx : t x * (1 - t x) ≠ 0 := by rw [ht.self_of_nhds hx]; exact hs
  refine ⟨t, ?_, ⟨(mul_ne_zero_iff.mp htx).1,
    fun e ↦ (mul_ne_zero_iff.mp htx).2 (by rw [e, sub_self])⟩, ?_⟩
  · unfold t
    fun_prop (disch := first | exact hrne | norm_num)
  · filter_upwards [ht] with y hy hS
    rw [← hy hS, branchJ_param]

private theorem away_parameter (hx : x ∈ S) {s : E → ℂ} (ha : AnalyticAt ℂ s x)
    (hs : s x ≠ 0) (hn : s x ≠ 1/4) :
    ∃ t : E → ℂ, AnalyticAt ℂ t x ∧ Valid (t x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ S → branchJ (s y) = Branch.legendreJ (t y) := by
  have hd : AnalyticAt ℂ (fun y ↦ 1 - 4 * s y) x := by fun_prop
  apply local_parameter hx hs hd hd
  · intro h
    apply hn
    linear_combination -h/4
  · intro y _
    exact sq _

private theorem punctured_atlas {f : E → Target n} (b : E)
    (hf : ∀ q, {x ∈ S | f x = q}.Finite)
    (hl : ∀ x ∈ S, x ≠ b → HorizontalLiftAt S f x) :
    FinitePeriodAtlas (S \ {b}) f := by
  refine finite_atlas_of_lifts (fun q ↦ (hf q).subset ?_) ?_
  · exact fun _ h ↦ ⟨h.1.1, h.2⟩
  · intro x hx
    obtain ⟨l, ha, he⟩ := horizontalLiftAt_iff.mp (hl x hx.1 hx.2)
    exact horizontalLiftAt_iff.mpr ⟨l, ha, he.mono fun _ h hy ↦ h hy.1⟩

end Parameters

section Projections
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {f : E → F × G} {x : E}

private theorem analytic_proj_fst (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y ↦ (f y).1) x := ((ContinuousLinearMap.fst ℂ F G).analyticAt _).comp h

private theorem analytic_proj_snd (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y ↦ (f y).2) x := ((ContinuousLinearMap.snd ℂ F G).analyticAt _).comp h
end Projections
attribute [local fun_prop] analytic_proj_fst analytic_proj_snd

namespace Surface

/-- On the original nonnormal surface only the specified branch point fails. -/
theorem horizontal_iff {x : Ambient} (hx : x ∈ X) :
    HorizontalLiftAt X periodMap x ↔ x ≠ singular (1/4) := by
  constructor
  · rintro h rfl
    exact not_lift (horizontalLiftAt_iff.mp h)
  intro h
  obtain ⟨t, ht, hv, he⟩ : ∃ t : Ambient → ℂ, AnalyticAt ℂ t x ∧ Valid (t x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ X → branchJ y.1 = Branch.legendreJ (t y) := by
    by_cases hs : x.1 = 1/4
    · have hu : x.2.1 ≠ 3 := by
        intro hu
        have hz : x.2.2 = 0 := sq_eq_zero_iff.mp (by rw [hx.2.2, hu, sub_self]; ring)
        exact h (Prod.ext hs (Prod.ext hu hz))
      exact local_parameter hx (s := Prod.fst) (q := fun y ↦ (y.2.1 - 3)^2)
        (u := fun y ↦ y.2.2) hx.1 (by fun_prop) (by fun_prop)
        (pow_ne_zero _ (sub_ne_zero.mpr hu)) (fun _ hy ↦ hy.2.2)
    · exact away_parameter hx (s := Prod.fst) (by fun_prop) hx.1 hs
  apply local_product (fun y : Ambient ↦ ![t y, y.2.1])
  · intro i
    fin_cases i <;> simp <;> fun_prop
  · intro i
    fin_cases i
    · exact hv
    · exact hx.2.1
  · filter_upwards [he] with y hy hY
    apply congrArg (coarse (n := 2))
    funext i
    fin_cases i
    · exact hy hY
    · rfl

theorem punctured : FinitePeriodAtlas (X \ {singular (1/4)}) periodMap :=
  punctured_atlas _ finite_fibers fun _ hx ↦ (horizontal_iff hx).mpr

end Surface

namespace Cone

private def qc (x : Ambient) := x.1.2.1 ^ 2 + x.1.2.2 ^ 2
private def qd (x : Ambient) := x.1.2.1 ^ 2 + 2 * x.1.2.2 ^ 2

private theorem mixed_c (x : Ambient) (hx : x ∈ X) :
    x.2.2.1 ^ 2 = qc x * (1 - 4 * x.1.1) := by
  obtain ⟨p, hp, rfl⟩ := hx
  simp only [invariants, qc, mul_pow, hp.2.1]
  ring

private theorem mixed_d (x : Ambient) (hx : x ∈ X) :
    x.2.2.2 ^ 2 = qd x * (1 - 4 * x.1.1) := by
  obtain ⟨p, hp, rfl⟩ := hx
  simp only [invariants, qd, mul_pow, hp.2.2]
  ring

private theorem vertex_of_zero {x : Ambient} (hx : x ∈ X) (hc : qc x = 0) (hd : qd x = 0) :
    x = vertex x.1.1 := by
  obtain ⟨p, hp, rfl⟩ := hx
  have h₁ : p.2.1 = 0 := sq_eq_zero_iff.mp (hp.2.1.trans hc)
  have h₂ : p.2.2 = 0 := sq_eq_zero_iff.mp (hp.2.2.trans hd)
  simp only [invariants, qc, qd] at hc hd
  have hb : p.1.2.2 = 0 := sq_eq_zero_iff.mp (by linear_combination hd - hc)
  have ha : p.1.2.1 = 0 := sq_eq_zero_iff.mp (by linear_combination 2 * hc - hd)
  simp [invariants, vertex, h₁, h₂, Prod.ext_iff, ha, hb]

private theorem valid_on_X {x : Ambient} (hx : x ∈ X) :
    x.1.1 ≠ 0 ∧ Valid (x.1.2.1 ^ 2 + 3) ∧ Valid (x.1.2.2 ^ 2 + 4) := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact ⟨mul_ne_zero hp.1.1.1 (sub_ne_zero.mpr hp.1.1.2.symm), hp.1.2⟩

private theorem cone_parameter {x : Ambient} (hx : x ∈ X) (h : x ≠ vertex (1/4)) :
    ∃ t : Ambient → ℂ, AnalyticAt ℂ t x ∧ Valid (t x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ X → branchJ y.1.1 = Branch.legendreJ (t y) := by
  have hs := (valid_on_X hx).1
  by_cases e : x.1.1 = 1/4
  · by_cases hc : qc x = 0
    · have hd : qd x ≠ 0 := fun hd ↦ h ((vertex_of_zero hx hc hd).trans (congrArg vertex e))
      exact local_parameter hx (s := fun y ↦ y.1.1) (u := fun y ↦ y.2.2.2) hs
        (by unfold qd; fun_prop) (by fun_prop) hd mixed_d
    · exact local_parameter hx (s := fun y ↦ y.1.1) (u := fun y ↦ y.2.2.1) hs
        (by unfold qc; fun_prop) (by fun_prop) hc mixed_c
  · exact away_parameter hx (s := fun y ↦ y.1.1) (by fun_prop) hs e

set_option maxHeartbeats 600000 in
/-- The only obstruction on the invariant coordinate image is the vertex at `s = 1/4`. -/
theorem horizontal_iff {x : Ambient} (hx : x ∈ X) :
    HorizontalLiftAt X periodMap x ↔ x ≠ vertex (1/4) := by
  constructor
  · rintro h rfl
    exact not_lift (horizontalLiftAt_iff.mp h)
  intro h
  obtain ⟨t, ht, hv, he⟩ := cone_parameter hx h
  apply local_product (fun y : Ambient ↦ ![t y, y.1.2.1 ^ 2 + 3, y.1.2.2 ^ 2 + 4])
  · intro i
    fin_cases i <;> simp <;> fun_prop
  · intro i
    fin_cases i
    · exact hv
    · exact (valid_on_X hx).2.1
    · exact (valid_on_X hx).2.2
  · filter_upwards [he] with y hy hY
    apply congrArg (coarse (n := 3))
    funext i
    fin_cases i
    · exact hy hY
    · rfl
    · rfl

theorem punctured : FinitePeriodAtlas (X \ {vertex (1/4)}) periodMap :=
  punctured_atlas _ finite_fibers fun _ hx ↦ (horizontal_iff hx).mpr

/-- Remove the exceptional divisor in each of the two resolution charts. -/
def offExceptional (i : Bool) := {x ∈ Y i | x.1 ≠ 0}

private def radius (i : Bool) (x : Ambient) := if i then x.1.2.1 else x.1.2.2

private def recover (i : Bool) (x : Ambient) : ℂ × Ambient :=
  let r := radius i x
  (r, (x.1.1, x.1.2.1 / r, x.1.2.2 / r), x.2.1 / r^2, x.2.2.1 / r, x.2.2.2 / r)

private theorem recover_resolve {i : Bool} {x : ℂ × Ambient} (hx : x ∈ offExceptional i) :
    recover i (resolve x) = x := by
  have he : radius i (resolve x) = x.1 := by
    obtain ⟨y, hy, rfl⟩ := hx.1
    have h := hy.1
    cases i <;> simp [normalized] at h <;> simp [radius, resolve, chartProjection, invariants, h]
  simp only [recover, he]
  simp [resolve, mul_div_cancel_left₀ _ hx.2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hx.2)]

theorem off_exceptional_atlas (i : Bool) :
    FinitePeriodAtlas (offExceptional i) (periodMap ∘ resolve) := by
  apply finite_atlas_of_lifts
  · intro q
    refine ((finite_fibers q).image (recover i)).subset ?_
    rintro x ⟨hx, he⟩
    refine ⟨resolve x, ⟨?_, he⟩, recover_resolve hx⟩
    rw [← image_resolve]
    exact mem_iUnion.mpr ⟨i, mem_image_of_mem resolve hx.1⟩
  · intro x hx
    obtain ⟨l, ha, he⟩ := horizontalLiftAt_iff.mp (resolved_lift hx.1)
    exact horizontalLiftAt_iff.mpr ⟨l, ha, he.mono fun _ h hy ↦ h hy.1⟩

/-- Already the slice `a = 1` in the exceptional divisor surjects onto the
complex line by the coordinate `b`. This rules out a discrete lift cover. -/
theorem uncountable_resolved_fiber :
    ¬ {x ∈ Y true | periodMap (resolve x) = periodMap (vertex (1/4))}.Countable := by
  intro h
  apply Set.not_countable_univ (α := ℝ)
  refine (h.image (fun x ↦ x.2.1.2.2.re)).mono ?_
  intro a _
  let b : ℂ := a
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (1^2 + b^2) (by decide : 0 < 2)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (1^2 + 2*b^2) (by decide : 0 < 2)
  let p : ℂ × Upstairs := (0, ((1/2, 1, b), c, d))
  have hp : p ∈ chartCover true := by
    refine ⟨rfl, ⟨hc, hd⟩, ?_⟩
    norm_num [p, scale, cover, Quadrics, OpenParams, Valid]
  have he : resolve (chartProjection p) = vertex (1/4) := by
    rw [resolve_projection]
    norm_num [p, scale, invariants, vertex]
  exact ⟨chartProjection p, ⟨mem_image_of_mem _ hp, congrArg periodMap he⟩, rfl⟩

theorem no_discrete_cover : ¬ DiscretePeriodCover (Y true) (periodMap ∘ resolve) :=
  fun h ↦ uncountable_resolved_fiber (h.countable_fibers (periodMap (vertex (1/4))))

end Cone

/-! ## Section 7, with the original quotient and the original lift predicates -/

theorem surface_isometry :
    RealPolarizedDomain 2 ∧ ContinuousOn Surface.periodMap Surface.X ∧
    (∀ q, {x ∈ Surface.X | Surface.periodMap x = q}.Finite) ∧
    Surface.resolve '' Surface.Y = Surface.X ∧
    FinitePeriodAtlas Surface.Y (Surface.periodMap ∘ Surface.resolve) ∧
    Surface.singular (1/4) ∈ Surface.X ∧
    (∀ x ∈ Surface.X, LiftAt Surface.X Surface.periodMap x ↔ x ≠ Surface.singular (1/4)) ∧
    FinitePeriodAtlas (Surface.X \ {Surface.singular (1/4)}) Surface.periodMap :=
  ⟨real_polarized_domain _, Surface.continuous_period, Surface.finite_fibers,
    Surface.image_resolve, surface_normalization_atlas, Surface.singular_mem (by norm_num),
    fun _ hx ↦ horizontalLiftAt_iff.symm.trans (Surface.horizontal_iff hx), Surface.punctured⟩

theorem cone_isometry :
    RealPolarizedDomain 3 ∧ ContinuousOn Cone.periodMap Cone.X ∧
    (∀ q, {x ∈ Cone.X | Cone.periodMap x = q}.Finite) ∧
    (⋃ i, Cone.resolve '' Cone.Y i) = Cone.X ∧
    (∀ i, RealPeriodAtlas (Cone.Y i) (Cone.periodMap ∘ Cone.resolve)) ∧
    (∀ i, FinitePeriodAtlas (Cone.offExceptional i) (Cone.periodMap ∘ Cone.resolve)) ∧
    ¬ DiscretePeriodCover (Cone.Y true) (Cone.periodMap ∘ Cone.resolve) ∧
    Cone.vertex (1/4) ∈ Cone.X ∧
    (∀ x ∈ Cone.X, LiftAt Cone.X Cone.periodMap x ↔ x ≠ Cone.vertex (1/4)) ∧
    FinitePeriodAtlas (Cone.X \ {Cone.vertex (1/4)}) Cone.periodMap :=
  ⟨real_polarized_domain _, Cone.continuous_period, Cone.finite_fibers, Cone.image_resolve,
    cone_resolution_atlas, Cone.off_exceptional_atlas, Cone.no_discrete_cover,
    Cone.vertex_mem (by norm_num),
    fun _ hx ↦ horizontalLiftAt_iff.symm.trans (Cone.horizontal_iff hx), Cone.punctured⟩

end Q478.Twelve.LegendreProduct
