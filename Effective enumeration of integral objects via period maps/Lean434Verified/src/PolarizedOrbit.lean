import ProductIsometry
import Q478.HodgeBaire

/-!
# Section 7 in the full polarized weight-one orbit space

The domain consists of *all* pure polarized filtrations on the fixed real space.
The group used for the quotient is the stabilizer of the standard integral lattice
in the group of real isometries. No block condition is imposed on its elements.
-/
noncomputable section
open Filter Topology Set UpperHalfPlane Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups ComplexConjugate TensorProduct
open Q478.Hodge.HodgeGrading

namespace Q478.Twelve.LegendreProduct.PolarizedOrbit
open WeightOne LegendrePeriod

variable {n : ℕ}

abbrev Aut (n : ℕ) := RealSpace n ≃ₗ[ℝ] RealSpace n

/-- All real linear isometries of the alternating form. -/
def realSp (n : ℕ) : Subgroup (Aut n) where
  carrier := {g | ∀ v w, realForm n (g v) (g w) = realForm n v w}
  one_mem' := fun _ _ ↦ rfl
  mul_mem' {g h} hg hh := fun v w ↦ (hg (h v) (h w)).trans (hh v w)
  inv_mem' {g} hg := by
    intro v w
    simpa using (hg (g.symm v) (g.symm w)).symm

/-- Membership in the standard lattice, in the order `(x₁,y₁), … ,(xₙ,yₙ)`. -/
def integral (v : RealSpace n) : Prop :=
  ∀ i, ∃ a b : ℤ, v i = ((a : ℝ), (b : ℝ))

/-- The full integral symplectic group in its defining real representation. -/
def integralSp (n : ℕ) : Subgroup (Aut n) where
  carrier := {g | g ∈ realSp n ∧ ∀ v, integral (g v) ↔ integral v}
  one_mem' := ⟨(realSp n).one_mem, fun _ ↦ Iff.rfl⟩
  mul_mem' {g h} hg hh := ⟨(realSp n).mul_mem hg.1 hh.1,
    fun v ↦ (hg.2 (h v)).trans (hh.2 v)⟩
  inv_mem' {g} hg := ⟨(realSp n).inv_mem hg.1, fun v ↦ by
    simpa using (hg.2 (g.symm v)).symm⟩

theorem integral_le_real (n : ℕ) : integralSp n ≤ realSp n := fun _ h ↦ h.1

private theorem integral_change (γ : Γ n) {v : RealSpace n} (hv : integral v) :
    integral (realRepresentation n γ v) := by
  intro i
  obtain ⟨a, b, hab⟩ := hv (γ.right.symm i)
  obtain ⟨M, hM⟩ := (γ.left i).property
  refine ⟨M.val 0 0 * a + M.val 0 1 * b, M.val 1 0 * a + M.val 1 1 * b, ?_⟩
  simp [realChange, hab, ← hM]

theorem marking_le_integral (n : ℕ) : markingGroup n ≤ integralSp n := by
  rintro g ⟨γ, rfl⟩
  refine ⟨real_isometry γ, fun v ↦ ⟨fun h ↦ ?_, integral_change γ⟩⟩
  have h' := integral_change γ⁻¹ h
  rwa [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h'

/-- The inclusion of the original semidirect product in the arithmetic group. -/
def inclusion (n : ℕ) : Γ n →* integralSp n :=
  (realRepresentation n).codRestrict (integralSp n) fun γ ↦ marking_le_integral n ⟨γ, rfl⟩

theorem inclusion_injective (n : ℕ) : Function.Injective (inclusion n) :=
  fun _ _ h ↦ realRepresentation_injective n (congrArg Subtype.val h)

/-! ## Complexification of the whole real isometry group -/

theorem extend_include (g : Aut n) (v : RealSpace n) :
    extendReal g (includeReal n v) = includeReal n (g v) := by
  have he : includeReal n v = complexify n (1 ⊗ₜ[ℝ] v) := by simp
  rw [he]
  simp only [extendReal, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.baseChange_tmul]
  simp

private theorem split_real (v : Space n) :
    ∃ a b : RealSpace n, v = includeReal n a + Complex.I • includeReal n b := by
  refine ⟨fun i ↦ ((v i).1.re, (v i).2.re), fun i ↦ ((v i).1.im, (v i).2.im), ?_⟩
  funext i
  apply Prod.ext <;> simp [includeReal, mul_comm Complex.I, Complex.re_add_im]

theorem extend_mul (g h : Aut n) :
    extendReal (g * h) = (extendReal g).comp (extendReal h) := by
  apply LinearMap.ext
  intro v
  obtain ⟨a, b, rfl⟩ := split_real v
  simp only [LinearMap.comp_apply, map_add, map_smul, extend_include, LinearEquiv.mul_apply]

theorem extend_one (n : ℕ) : extendReal (1 : Aut n) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  obtain ⟨a, b, rfl⟩ := split_real v
  simp only [map_add, map_smul, extend_include, LinearMap.id_apply]
  rfl

def extension (g : Aut n) : Space n ≃ₗ[ℂ] Space n :=
  LinearEquiv.ofLinearMap (extendReal g) (extendReal g⁻¹)
    (by rw [← extend_mul, mul_inv_cancel, extend_one])
    (by rw [← extend_mul, inv_mul_cancel, extend_one])

theorem extend_conj (g : Aut n) (v : Space n) :
    extendReal g (realStructure v) = realStructure (extendReal g v) := by
  have hc (a b : RealSpace n) :
      realStructure (includeReal n a + Complex.I • includeReal n b) =
        includeReal n a + (-Complex.I) • includeReal n b := by
    funext i
    simp [includeReal, realStructure, bar]
  obtain ⟨a, b, rfl⟩ := split_real v
  simp only [hc, map_add, map_smul, extend_include]

theorem extend_isometry {g : Aut n} (hg : g ∈ realSp n) (v w : Space n) :
    complexForm n (extendReal g v) (extendReal g w) = complexForm n v w := by
  obtain ⟨a, b, rfl⟩ := split_real v
  obtain ⟨c, d, rfl⟩ := split_real w
  simp only [map_add, map_smul, extend_include, LinearMap.add_apply, LinearMap.smul_apply,
    includeReal_form, show ∀ x y, realForm n (g x) (g y) = realForm n x y from hg]

/-- All polarized pure weight-one flags, including the non-product ones. -/
abbrev PeriodDomain (n : ℕ) := {F : ℤ → Submodule ℂ (Space n) // PureWeightOne F}

theorem translate_pure {g : Aut n} (hg : g ∈ realSp n) (F : PeriodDomain n) :
    PureWeightOne (fun p ↦ (F.val p).map (extendReal g)) := by
  have hi : Function.Injective (extendReal g) := (extension g).injective
  have hs : Function.Surjective (extendReal g) := (extension g).surjective
  have ht : (⊤ : Submodule ℂ (Space n)).map (extendReal g) = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr hs]
  have hd (L : Submodule ℂ (Space n)) :
      Module.finrank ℂ (L.map (extendReal g)) = Module.finrank ℂ L :=
    ((extension g).submoduleMap L).finrank_eq.symm
  refine ⟨fun _ _ h ↦ Submodule.map_mono (F.property.decreasing h),
    fun p h ↦ by rw [F.property.exhaustive p h, ht],
    fun p h ↦ by rw [F.property.separated p h, Submodule.map_bot],
    (hd _).trans F.property.rank, ?_, ?_, ?_⟩
  · obtain ⟨W, hW, hr, hw⟩ := F.property.opposed
    refine ⟨W.map (extendReal g), ?_, (hd _).trans hr, ?_⟩
    · rw [isCompl_iff, disjoint_iff, codisjoint_iff, ← Submodule.map_inf _ hi,
        ← Submodule.map_sup, hW.inf_eq_bot, hW.sup_eq_top, Submodule.map_bot, ht]
      exact ⟨rfl, rfl⟩
    · intro v
      obtain ⟨u, rfl⟩ := hs v
      rw [← extend_conj]
      constructor
      · rintro ⟨w, hw', he⟩
        exact ⟨u, (hw u).mp (hi he ▸ hw'), rfl⟩
      · rintro ⟨w, hw', he⟩
        exact ⟨_, (hw w).mpr hw', by rw [hi he]⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [extend_isometry hg, F.property.isotropic _ hv _ hw]
  · rintro _ ⟨v, hv, rfl⟩ hne
    rw [← extend_conj, extend_isometry hg]
    exact F.property.positive _ hv (fun h ↦ hne (by rw [h, map_zero]))

instance realAction (n : ℕ) : MulAction (realSp n) (PeriodDomain n) where
  smul g F := ⟨_, translate_pure g.property F⟩
  one_smul F := by
    apply Subtype.ext
    funext p
    change (F.val p).map (extendReal 1) = F.val p
    rw [extend_one, Submodule.map_id]
  mul_smul g h F := by
    apply Subtype.ext
    funext p
    change (F.val p).map (extendReal (g.val * h.val)) =
      ((F.val p).map (extendReal h.val)).map (extendReal g.val)
    rw [extend_mul, Submodule.map_comp]

instance integralAction (n : ℕ) : MulAction (integralSp n) (PeriodDomain n) :=
  MulAction.compHom _ (Subgroup.inclusion (integral_le_real n))

theorem smul_step (g : integralSp n) (F : PeriodDomain n) (p : ℤ) :
    (g • F).val p = (F.val p).map (extendReal g.val) := rfl

/-- The orbit space of the full domain under the lattice-preserving isometries. -/
abbrev PeriodTarget (n : ℕ) := Quotient (MulAction.orbitRel (integralSp n) (PeriodDomain n))

def quotient (F : PeriodDomain n) : PeriodTarget n := Quotient.mk _ F

theorem quotient_eq_iff {F G : PeriodDomain n} :
    quotient F = quotient G ↔ ∃ g : integralSp n, g • G = F := by
  rw [quotient, quotient, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

def diagonal (z : Domain n) : PeriodDomain n := ⟨periodFlag z, pure_periodFlag z⟩

theorem diagonal_equivariant (γ : Γ n) (z : Domain n) :
    inclusion n γ • diagonal z = diagonal (γ • z) := by
  apply Subtype.ext
  funext p
  change (periodFlag z p).map (extendReal (realRepresentation n γ)) = _
  rw [extendReal_eq_change, change_periodFlag]
  rfl

/-! ## Integral two-by-two blocks -/

private def e (j : Fin n) : RealSpace n := Pi.single j (1, 0)
private def f (j : Fin n) : RealSpace n := Pi.single j (0, 1)

private theorem expansion (g : Aut n) (v : RealSpace n) (i : Fin n) :
    g v i = ∑ j, ((v j).1 • g (e j) i + (v j).2 • g (f j) i) := by
  have hv : v = ∑ j, ((v j).1 • e j + (v j).2 • f j) := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [e, f]
    · intro j _ hj
      simp [e, f, Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  conv => lhs; rw [hv, map_sum, Finset.sum_apply]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply]

private theorem integral_e (j : Fin n) : integral (e j) := by
  intro i
  by_cases h : i = j
  · exact ⟨1, 0, by simp [e, h]⟩
  · exact ⟨0, 0, by simp [e, Pi.single_eq_of_ne h]; rfl⟩

private theorem integral_f (j : Fin n) : integral (f j) := by
  intro i
  by_cases h : i = j
  · exact ⟨0, 1, by simp [f, h]⟩
  · exact ⟨0, 0, by simp [f, Pi.single_eq_of_ne h]; rfl⟩

private theorem has_block (g : integralSp n) (i j : Fin n) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      g.val (e j) i = ((M 0 0 : ℝ), (M 1 0 : ℝ)) ∧
      g.val (f j) i = ((M 0 1 : ℝ), (M 1 1 : ℝ)) := by
  obtain ⟨a, c, hac⟩ := (g.property.2 _).mpr (integral_e j) i
  obtain ⟨b, d, hbd⟩ := (g.property.2 _).mpr (integral_f j) i
  exact ⟨!![a, b; c, d], hac, hbd⟩

def block (g : integralSp n) (i j : Fin n) : Matrix (Fin 2) (Fin 2) ℤ :=
  (has_block g i j).choose

private theorem block_e (g : integralSp n) (i j : Fin n) :
    g.val (e j) i = ((block g i j 0 0 : ℝ), (block g i j 1 0 : ℝ)) :=
  (has_block g i j).choose_spec.1

private theorem block_f (g : integralSp n) (i j : Fin n) :
    g.val (f j) i = ((block g i j 0 1 : ℝ), (block g i j 1 1 : ℝ)) :=
  (has_block g i j).choose_spec.2

theorem block_injective (n : ℕ) : Function.Injective (block (n := n)) := by
  intro g h he
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  funext i
  rw [expansion g.val, expansion h.val]
  simp only [block_e, block_f, he]

instance countable_integralSp (n : ℕ) : Countable (integralSp n) :=
  let _ : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  (block_injective n).countable

/-- The symplectic pairing of the two vectors of each source plane is one. -/
theorem sum_det_block (g : integralSp n) (j : Fin n) :
    ∑ i, (block g i j).det = 1 := by
  have he : realForm n (f j) (e j) = 1 := by
    change ∑ i, ((f j i).2 * (e j i).1 - (f j i).1 * (e j i).2) = 1
    rw [Finset.sum_eq_single j]
    · simp [e, f]
    · intro i _ hij
      simp [e, f, Pi.single_eq_of_ne hij]
    · simp
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum, Int.cast_one, ← he, ← g.property.1 (f j) (e j)]
  change _ = ∑ i, ((g.val (f j) i).2 * (g.val (e j) i).1 -
    (g.val (f j) i).1 * (g.val (e j) i).2)
  apply Finset.sum_congr rfl
  intro i _
  rw [block_e, block_f, Matrix.det_fin_two]
  push_cast
  ring

private theorem column_line {g : integralSp n} {z w : Domain n}
    (hg : g • diagonal z = diagonal w) (i j : Fin n) :
    (block g i j 0 0 : ℂ) * z j + block g i j 0 1 =
      ((block g i j 1 0 : ℂ) * z j + block g i j 1 1) * w i := by
  have he := congrArg (fun F : PeriodDomain n ↦ F.val 1) hg
  change (periodFlag z 1).map (extendReal g.val) = periodFlag w 1 at he
  rw [periodFlag_one, periodFlag_one] at he
  let v := (z j : ℂ) • includeReal n (e j) + includeReal n (f j)
  have hv : v ∈ hodge z := by
    intro k _
    apply mem_line.mpr
    by_cases h : k = j
    · simp [v, includeReal, e, f, h]
    · simp [v, includeReal, e, f, Pi.single_eq_of_ne h]
  have hw : extendReal g.val v ∈ hodge w := he ▸ Submodule.mem_map_of_mem hv
  have hm := mem_line.mp (hw i (mem_univ i))
  simp only [v, map_add, map_smul, extend_include, Pi.add_apply, Pi.smul_apply,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hm
  simp [includeReal, block_e, block_f] at hm
  simpa only [mul_comm (z j : ℂ)] using hm

private theorem positive_or_zero (z w : ℍ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : (M 0 0 : ℂ) * z + M 0 1 = ((M 1 0 : ℂ) * z + M 1 1) * w) :
    0 < M.det ∨ M = 0 := by
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp [Complex.mul_im, Complex.mul_re] at hi hr
  by_cases hz : M 1 0 = 0 ∧ M 1 1 = 0
  · right
    obtain ⟨hc, hd⟩ := hz
    have ha : M 0 0 = 0 := by
      simpa [hc, hd, z.im_pos.ne'] using hi
    have hb : M 0 1 = 0 := by simpa [ha, hc, hd] using hr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  left
  have hpos : 0 < ((M 1 0 : ℝ) * z.re + M 1 1)^2 + ((M 1 0 : ℝ) * z.im)^2 := by
    by_cases hc : M 1 0 = 0
    · have hd : M 1 1 ≠ 0 := fun e ↦ hz ⟨hc, e⟩
      simp only [hc, Int.cast_zero, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      exact sq_pos_of_ne_zero (by exact_mod_cast hd)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (mul_ne_zero (by exact_mod_cast hc) z.im_pos.ne'))
  have hm : (M.det : ℝ) * z.im =
      (((M 1 0 : ℝ) * z.re + M 1 1)^2 + ((M 1 0 : ℝ) * z.im)^2) * w.im := by
    rw [Matrix.det_fin_two]
    push_cast
    linear_combination ((M 1 0 : ℝ) * z.re + M 1 1) * hi - ((M 1 0 : ℝ) * z.im) * hr
  have hd : 0 < (M.det : ℝ) := pos_of_mul_pos_left (hm.symm ▸ mul_pos hpos w.im_pos) z.im_pos.le
  exact_mod_cast hd

/-- A nonzero Hodge block has strictly positive integral degree. -/
theorem block_degree {g : integralSp n} {z w : Domain n} (hg : g • diagonal z = diagonal w)
    (i j : Fin n) : 0 < (block g i j).det ∨ block g i j = 0 :=
  positive_or_zero (z j) (w i) _ (column_line hg i j)

private theorem unique_block {g : integralSp n} {z w : Domain n}
    (hg : g • diagonal z = diagonal w) (j : Fin n) :
    ∃ i, (block g i j).det = 1 ∧ ∀ k, k ≠ i → block g k j = 0 := by
  have hpos (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) :
      0 ≤ (block g i j).det := by
    rcases block_degree hg i j with h | h
    · exact h.le
    · simp [h]
  have hs := sum_det_block g j
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  have hu := Finset.single_le_sum hpos hi
  have h1 : (block g i j).det = 1 := by have := hpos i hi; omega
  refine ⟨i, h1, fun k hk ↦ ?_⟩
  have he := Finset.sum_erase_add _ (fun l ↦ (block g l j).det) hi
  rw [h1, hs, add_eq_right] at he
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ hpos l (Finset.mem_univ _))).mp
    he k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
  exact (block_degree hg k j).resolve_left (by omega)

/-- The decomposition argument of §7 at the level of polarized integral Hodge structures.
Even one diagonal-to-diagonal arrow already belongs to the product group. -/
theorem diagonal_arrow {g : integralSp n} {z w : Domain n} (hg : g • diagonal z = diagonal w) :
    ∃ γ : Γ n, inclusion n γ = g := by
  choose σ hσ using unique_block hg
  have hs : Function.Surjective σ := by
    intro i
    by_contra! h
    obtain ⟨v, hv⟩ := g.val.surjective (e i)
    have he := expansion g.val v i
    rw [hv] at he
    have hz : e i i = 0 := he.trans (Finset.sum_eq_zero fun j _ ↦ by
      rw [block_e, block_f, (hσ j).2 i (h j).symm]
      simp)
    simpa [e] using congrArg Prod.fst hz
  let π := Equiv.ofBijective σ ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  have hd (i : Fin n) : (block g i (π.symm i)).det = 1 := by
    have h := (hσ (π.symm i)).1
    rwa [show σ (π.symm i) = i from π.apply_symm_apply i] at h
  let M (i : Fin n) : SL(2, ℤ) := ⟨block g i (π.symm i), hd i⟩
  let γ : Γ n := ⟨fun i ↦ ⟨mapGL ℝ (M i), M i, rfl⟩, π⟩
  refine ⟨γ, Subtype.ext ?_⟩
  change realRepresentation n γ = g.val
  apply LinearEquiv.ext
  intro v
  funext i
  rw [expansion g.val v i, Finset.sum_eq_single (π.symm i)]
  · rw [block_e, block_f]
    have hval (a b : Fin 2) : (γ.left i).val.val a b = (block g i (π.symm i) a b : ℝ) := rfl
    have hp : γ.right.symm i = π.symm i := rfl
    apply Prod.ext <;> simp only [realRepresentation_apply, realChange, LinearMap.coe_mk,
      AddHom.coe_mk, hval, hp, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  · intro j _ hj
    have hij : i ≠ σ j := fun h ↦ hj ((congrArg π.symm h).trans (π.symm_apply_apply j)).symm
    rw [block_e, block_f, (hσ j).2 i hij]
    simp
  · simp

theorem diagonal_injective (n : ℕ) : Function.Injective (diagonal (n := n)) := by
  intro z w h
  have he : periodFlag z 1 = periodFlag w 1 := congrArg (fun F : PeriodDomain n ↦ F.val 1) h
  rwa [periodFlag_one, periodFlag_one, hodge_injective.eq_iff] at he

/-- All arrows between product periods, including stabilizers, are accounted for. -/
theorem diagonal_arrow_iff {g : integralSp n} {z w : Domain n} :
    g • diagonal z = diagonal w ↔ ∃! γ : Γ n, inclusion n γ = g ∧ γ • z = w := by
  constructor
  · intro hg
    obtain ⟨γ, rfl⟩ := diagonal_arrow hg
    rw [diagonal_equivariant, (diagonal_injective n).eq_iff] at hg
    exact ⟨γ, ⟨rfl, hg⟩, fun _ h ↦ inclusion_injective n h.1⟩
  · rintro ⟨γ, ⟨rfl, rfl⟩, _⟩
    exact diagonal_equivariant γ z

theorem quotient_diagonal_iff {z w : Domain n} :
    quotient (diagonal z) = quotient (diagonal w) ↔ project z = project w := by
  rw [quotient_eq_iff, project, project, Quotient.eq, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨γ, ⟨_, he⟩, _⟩ := diagonal_arrow_iff.mp h
    exact ⟨γ, he⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨_, diagonal_equivariant γ w⟩

/-- The product orbit space embeds into the full arithmetic orbit space. -/
def compare (n : ℕ) : Target n ↪ PeriodTarget n where
  toFun := Quotient.lift (fun z ↦ quotient (diagonal z))
    fun _ _ h ↦ quotient_diagonal_iff.mpr (Quotient.sound h)
  inj' := by
    intro q r
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    obtain ⟨w, rfl⟩ := Quotient.exists_rep r
    exact quotient_diagonal_iff.mp

@[simp] theorem compare_project (z : Domain n) :
    compare n (project z) = quotient (diagonal z) := rfl

theorem compare_coarse_iff {j k : Fin n → ℂ} :
    compare n (coarse j) = compare n (coarse k) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i, j i = k (σ i) := by
  rw [(compare n).injective.eq_iff, coarse_eq_iff]

/-! ## The global graph chart of the full domain -/

private def sndProjection (F : PeriodDomain n) : F.val 1 →ₗ[ℂ] (Fin n → ℂ) where
  toFun v i := (v.val i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Positivity makes the projection onto the second coordinates an isomorphism. -/
def graphEquiv (F : PeriodDomain n) : F.val 1 ≃ₗ[ℂ] (Fin n → ℂ) := by
  have hi : Function.Injective (sndProjection F) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    obtain ⟨r, hr, he⟩ := F.property.positive v.val v.property (fun h ↦ hn (Subtype.ext h))
    have hz (i : Fin n) : (v.val i).2 = 0 := congrFun hv i
    simp [complexForm_apply, sumForm, form, realStructure, bar, hz] at he
    exact hr.ne (by exact_mod_cast he)
  exact LinearEquiv.ofBijective _ ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [F.property.rank]; simp)).mp hi⟩

def column (F : PeriodDomain n) (j : Fin n) : Space n :=
  ((graphEquiv F).symm (Pi.single j 1)).val

theorem column_mem (F : PeriodDomain n) (j : Fin n) : column F j ∈ F.val 1 :=
  ((graphEquiv F).symm (Pi.single j 1)).property

theorem column_snd (F : PeriodDomain n) (j i : Fin n) :
    (column F j i).2 = if i = j then 1 else 0 := by
  rw [← Pi.single_apply]
  exact congrFun ((graphEquiv F).apply_symm_apply (Pi.single j 1)) i

/-- The normalized period matrix has columns `(Z₋ⱼ, eⱼ)`. -/
def matrix (F : PeriodDomain n) : Fin n → Fin n → ℂ := fun i j ↦ (column F j i).1

theorem matrix_symmetric (F : PeriodDomain n) (i j : Fin n) : matrix F i j = matrix F j i := by
  have h := F.property.isotropic _ (column_mem F i) _ (column_mem F j)
  simp [complexForm_apply, sumForm, form, column_snd, Finset.sum_sub_distrib] at h
  exact sub_eq_zero.mp h

theorem matrix_im_pos (F : PeriodDomain n) (i : Fin n) : 0 < (matrix F i i).im := by
  have hn : column F i ≠ 0 := by
    intro h
    have he := column_snd F i i
    simp [h] at he
  obtain ⟨r, hr, he⟩ := F.property.positive _ (column_mem F i) hn
  have h := congrArg Complex.re he
  simp [complexForm_apply, sumForm, form, column_snd, realStructure, bar,
    Finset.sum_sub_distrib] at h
  unfold matrix
  linarith

/-- Every diagonal entry lies in the upper half-plane, whether or not the
filtration itself belongs to the product locus. -/
def entries (F : PeriodDomain n) : Domain n := fun i ↦ ⟨matrix F i i, matrix_im_pos F i⟩

theorem matrix_diagonal (z : Domain n) (i j : Fin n) :
    matrix (diagonal z) i j = if i = j then (z i : ℂ) else 0 := by
  have h : column (diagonal z) j ∈ hodge z := by
    rw [← periodFlag_one]
    exact column_mem (diagonal z) j
  unfold matrix
  rw [mem_line.mp (h i (mem_univ _)), column_snd]
  split <;> simp

theorem flags_ext {F G : PeriodDomain n} (h : F.val 1 = G.val 1) : F = G := by
  apply Subtype.ext
  funext p
  by_cases hp : p ≤ 0
  · rw [F.property.exhaustive p hp, G.property.exhaustive p hp]
  by_cases he : p = 1
  · rwa [he]
  have ht : 1 < p := by omega
  rw [F.property.separated p ht, G.property.separated p ht]

theorem matrix_injective (n : ℕ) : Function.Injective (matrix (n := n)) := by
  intro F G h
  apply flags_ext
  apply Submodule.eq_of_le_of_finrank_eq _ (F.property.rank.trans G.property.rank.symm)
  intro v hv
  have he (j : Fin n) : column F j = column G j := by
    funext i
    exact Prod.ext (congrFun (congrFun h i) j) (by rw [column_snd, column_snd])
  let w := ∑ j, (v j).2 • column F j
  have hw : w ∈ F.val 1 := Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (column_mem F j)
  have e : v = w := by
    apply congrArg Subtype.val (show (⟨v, hv⟩ : F.val 1) = ⟨w, hw⟩ from ?_)
    apply (graphEquiv F).injective
    funext i
    change (v i).2 = (w i).2
    simp [w, Finset.sum_apply, Prod.snd_sum, column_snd]
  rw [e]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (he j ▸ column_mem G j)

/-- Topology in the global graph chart. The orbit target uses the quotient topology. -/
instance domainTopology (n : ℕ) : TopologicalSpace (PeriodDomain n) :=
  TopologicalSpace.induced matrix inferInstance

theorem continuous_diagonal (n : ℕ) : Continuous (diagonal (n := n)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [Function.comp_apply, matrix_diagonal]
  split <;> fun_prop

theorem continuous_compare (n : ℕ) : Continuous (compare n) := by
  rw [isQuotientMap_quotient_mk'.continuous_iff]
  exact continuous_quotient_mk'.comp (continuous_diagonal n)

/-! ## Recognizing the product locus by analytic equations -/

/-- Each projected plane is isotropic separately. This is stronger than isotropy
for the sum and cuts out the diagonal locus inside the full domain. -/
def Split (F : PeriodDomain n) : Prop :=
  ∀ v ∈ F.val 1, ∀ w ∈ F.val 1, ∀ i, form (v i) (w i) = 0

theorem split_iff {F : PeriodDomain n} : Split F ↔ F = diagonal (entries F) := by
  constructor
  · intro h
    apply matrix_injective
    funext i j
    rw [matrix_diagonal]
    by_cases he : i = j
    · subst j
      simp [entries]
    · simp only [he, ↓reduceIte]
      have e := h _ (column_mem F i) _ (column_mem F j) i
      simpa [form, column_snd, he, matrix] using e
  · intro he
    have h (z : Domain n) : Split (diagonal z) := by
      unfold Split
      change ∀ v ∈ periodFlag z 1, ∀ w ∈ periodFlag z 1, ∀ i, form (v i) (w i) = 0
      rw [periodFlag_one]
      exact fun _ hv _ hw i ↦ isotropic (hv i (mem_univ _)) (hw i (mem_univ _))
    rw [he]
    exact h _

theorem split_diagonal (z : Domain n) : Split (diagonal z) := by
  apply split_iff.mpr
  congr 1
  funext i
  apply UpperHalfPlane.ext
  change (z i : ℂ) = matrix (diagonal z) i i
  simp [matrix_diagonal]

private theorem split_of_frame {F : PeriodDomain n} {g : integralSp n}
    {s : Fin n → Space n} (hs : Submodule.span ℂ (range s) = F.val 1)
    (h : ∀ j k i, form (extendReal g.val (s j) i) (extendReal g.val (s k) i) = 0) :
    Split (g • F) := by
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ i
  rw [← hs] at hv hw
  change bilinear (extendReal g.val v i) (extendReal g.val w i) = 0
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := s) (x := v)).mp hv
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := s) (x := w)).mp hw
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  have he (j k : Fin n) :
      bilinear (extendReal g.val (s j) i) (extendReal g.val (s k) i) = 0 := h j k i
  simp [he]

section Lift
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Set E} {x : E} {F : E → PeriodDomain n} {u : E → Target n}

/-- The same intrinsic analytic section test as for the product, now on arbitrary flags. -/
def SectionsAt (F : E → PeriodDomain n) (x : E) := HasSectionsAt (fun y ↦ (F y).val) x

set_option maxHeartbeats 900000 in
private theorem frame_exists (h : SectionsAt F x) :
    ∃ s : Fin n → E → Space n, ∀ᶠ y in 𝓝 x,
      (∀ j, AnalyticAt ℂ (s j) y) ∧
      Submodule.span ℂ (range (fun j ↦ s j y)) = (F y).val 1 := by
  let B := Module.finBasisOfFinrankEq ℂ ((F x).val 1) (F x).property.rank
  choose s ha hm he using fun j ↦ h 1 (B j).val (B j).property
  have hi : LinearIndependent ℂ (fun j ↦ s j x) := by
    simp only [he]
    exact B.linearIndependent.map' ((F x).val 1).subtype
      (LinearMap.ker_eq_bot.mpr ((F x).val 1).subtype_injective)
  have hc : ContinuousAt (fun y j ↦ s j y) x :=
    continuousAt_pi.mpr fun j ↦ (ha j).continuousAt
  refine ⟨s, ?_⟩
  filter_upwards [hc.eventually hi.eventually, eventually_all.mpr hm,
    eventually_all.mpr (fun j ↦ (ha j).eventually_analyticAt)] with y hy hy' hy''
  refine ⟨hy'', Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact hy' j
  · rw [finrank_span_eq_card hy, Fintype.card_fin, (F y).property.rank]

private theorem analytic_components {s : E → Space n} (ha : AnalyticAt ℂ s x)
    (g : integralSp n) (i : Fin n) :
    AnalyticAt ℂ (fun y ↦ (extendReal g.val (s y) i).1) x ∧
      AnalyticAt ℂ (fun y ↦ (extendReal g.val (s y) i).2) x := by
  let T := (extendReal g.val).toContinuousLinearMap
  have h : AnalyticAt ℂ (fun y ↦ extendReal g.val (s y) i) x :=
    ((ContinuousLinearMap.proj i : Space n →L[ℂ] V).analyticAt _).comp
      ((T.analyticAt _).comp ha)
  exact ⟨((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp h,
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp h⟩

/-- The change of marking is constant on a whole neighbourhood. The given flag germ
need not have product values, nor is a lift to the smaller orbit space assumed. -/
theorem split_germ [CompleteSpace E] (h : SectionsAt F x)
    (hu : ∀ᶠ y in 𝓝 x, quotient (F y) ∈ range (compare n)) :
    ∃ g : integralSp n, ∀ᶠ y in 𝓝 x, Split (g • F y) := by
  obtain ⟨s, hs⟩ := frame_exists h
  obtain ⟨D, ⟨ho, hx, hc⟩, hD⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp
    (show {y | _} ∈ 𝓝 x from hs.and hu)
  let _ : BaireSpace D := ho.baireSpace
  let test (g : integralSp n) (y : E) (j k i : Fin n) :=
    form (extendReal g.val (s j y) i) (extendReal g.val (s k y) i)
  have ha (g : integralSp n) : AnalyticOnNhd ℂ (test g) D := by
    intro y hy
    apply AnalyticAt.pi
    intro j
    apply AnalyticAt.pi
    intro k
    apply AnalyticAt.pi
    intro i
    have a := analytic_components ((hD hy).1.1 j) g i
    have b := analytic_components ((hD hy).1.1 k) g i
    exact (a.2.fun_mul b.1).fun_sub (a.1.fun_mul b.2)
  have he (y : E) (hy : y ∈ D) : ∃ g : integralSp n, test g y = 0 := by
    obtain ⟨q, hq⟩ := (hD hy).2
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    obtain ⟨g, hg⟩ := quotient_eq_iff.mp (show quotient (diagonal z) = quotient (F y) from hq)
    have hm (j : Fin n) : extendReal g.val (s j y) ∈ (diagonal z).val 1 := by
      rw [← hg, smul_step, ← (hD hy).1.2]
      exact ⟨_, Submodule.subset_span (mem_range_self j), rfl⟩
    exact ⟨g, funext fun j ↦ funext fun k ↦ funext fun i ↦
      split_diagonal z _ (hm j) _ (hm k) i⟩
  obtain ⟨g, hg⟩ := Q478.Hodge.exists_analytic_change ho hc ha
    (target := fun _ ↦ 0) (fun _ _ ↦ analyticAt_const) he
  exact ⟨g, (ho.eventually_mem hx).mono fun y hy ↦ split_of_frame (hD hy).1.2
    (fun j k i ↦ congrFun (congrFun (congrFun (hg hy) j) k) i)⟩
