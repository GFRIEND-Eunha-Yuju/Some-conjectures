import Q478.HodgeProjection
import Q478.HodgeCentral
import Q478.HodgeRank

/-!
# The centralizer on one period chart (Lemma 4.1)

We use the original integer grading, with no choices of projectors in the input.
On the complex fibre the endomorphism degree is target index minus source index.
The centralizer is constant on the chart. Its decreasing filtration is the pullback
of the Hom filtration, so sections can be differentiated in a fixed vector space.
-/

noncomputable section
namespace Q478.Hodge.HodgeGrading

open Module

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable (D : HodgeGrading K E) {H : Set (E →ₗ[K] E)}

/-- The submodule with precisely the membership predicate of `centralizer`. -/
def commutant (H : Set (E →ₗ[K] E)) : Submodule K (E →ₗ[K] E) where
  carrier := centralizer H
  zero_mem' := by intro h _; simp
  add_mem' := by
    intro S T hS hT h hh
    rw [LinearMap.add_comp, LinearMap.comp_add, hS h hh, hT h hh]
  smul_mem' := by
    intro c T hT h hh
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hT h hh]

/-- Relate the fibre used below to the pointwise group-action equations of `HodgeCentral`. -/
theorem mem_commutant_image_iff {G : Type*} [Group G] [DistribMulAction G E]
    [SMulCommClass G K E] (S : Set G) (ρ : G → E →ₗ[K] E)
    (act : ∀ g x, ρ g x = g • x) (T : E →ₗ[K] E) :
    T ∈ commutant (ρ '' S) ↔ commutesWith S T := by
  constructor
  · intro h g hg x
    simpa only [LinearMap.comp_apply, act] using
      DFunLike.congr_fun (h (ρ g) ⟨g, hg, rfl⟩) x
  · rintro h _ ⟨g, hg, rfl⟩
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.comp_apply, act] using h g hg x

/-- Upper steps of the Hodge filtration, indexed by the first Hodge degree. -/
def step (p : ℤ) : Submodule K E := ⨆ i ≥ p, D.piece i

theorem piece_le_step {p i : ℤ} (h : p ≤ i) : D.piece i ≤ D.step p :=
  le_iSup₂_of_le i h le_rfl

theorem step_antitone : Antitone D.step := by
  intro p q hpq
  exact iSup₂_le fun i hi ↦ D.piece_le_step (hpq.trans hi)

/-- The Hom filtration on `End(E)`. -/
def endStep (F : ℤ → Submodule K E) (r : ℤ) : Submodule K (E →ₗ[K] E) where
  carrier := {T | ∀ p x, x ∈ F p → T x ∈ F (p + r)}
  zero_mem' := fun p _ _ ↦ (F (p + r)).zero_mem
  add_mem' := fun {_ _} h k p x hx ↦ (F (p + r)).add_mem (h p x hx) (k p x hx)
  smul_mem' := fun c _ h p x hx ↦ (F (p + r)).smul_mem c (h p x hx)

/-- Homogeneous maps of degree `r` in the centralizer. -/
def centralPiece (H : Set (E →ₗ[K] E)) (r : ℤ) : Submodule K (commutant H) where
  carrier := {T | ∀ p x, x ∈ D.piece p → T.val x ∈ D.piece (p + r)}
  zero_mem' := fun p _ _ ↦ (D.piece (p + r)).zero_mem
  add_mem' := fun {_ _} h k p x hx ↦ (D.piece (p + r)).add_mem (h p x hx) (k p x hx)
  smul_mem' := fun c _ h p x hx ↦ (D.piece (p + r)).smul_mem c (h p x hx)

/-- A linear endomorphism of the centralizer, with codomain restricted as well. -/
def commutator (A : commutant H) : commutant H →ₗ[K] commutant H where
  toFun T := ⟨A.val.comp T.val - T.val.comp A.val, (commutant H).sub_mem
    (comp_mem_centralizer A.property T.property) (comp_mem_centralizer T.property A.property)⟩
  map_add' S T := by
    apply Subtype.ext
    change A.val.comp (S.val + T.val) - (S.val + T.val).comp A.val =
      (A.val.comp S.val - S.val.comp A.val) + (A.val.comp T.val - T.val.comp A.val)
    rw [LinearMap.comp_add, LinearMap.add_comp, add_sub_add_comm]
  map_smul' c T := by
    apply Subtype.ext
    change A.val.comp (c • T.val) - (c • T.val).comp A.val =
      c • (A.val.comp T.val - T.val.comp A.val)
    rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]

theorem commutator_degree {a b : ℤ} {A T : commutant H}
    (ha : A ∈ D.centralPiece H a) (ht : T ∈ D.centralPiece H b) :
    commutator A T ∈ D.centralPiece H (a + b) := by
  intro i x hx
  have h₁ := ha _ _ (ht i x hx)
  have h₂ := ht _ _ (ha i x hx)
  rw [add_assoc, add_comm b a] at h₁
  rw [add_assoc] at h₂
  exact (D.piece _).sub_mem h₁ h₂

section Splitting
variable [CharZero K]

/-- In characteristic zero the integer eigenvalues already enforce directness. -/
theorem internal : DirectSum.IsInternal D.piece := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · apply ((Module.End.eigenspaces_iSupIndep D.degree).comp (Int.cast_injective (α := K))).mono
    intro p x hx
    exact Module.End.mem_eigenspace_iff.mpr (D.homogeneous p x hx)
  · apply top_unique
    intro x _
    obtain ⟨s, v, hv, rfl⟩ := D.decompose x
    exact Submodule.sum_mem _ fun p hp ↦ Submodule.mem_iSup_of_mem p (hv p hp)

/-- Spectral projections obtained from `HodgeGrading` alone. -/
def proj (i : ℤ) : E →ₗ[K] E :=
  letI := DirectSum.IsInternal.chooseDecomposition D.piece D.internal
  (D.piece i).subtype.comp ((DirectSum.component K ℤ (fun j ↦ ↥(D.piece j)) i).comp
    (DirectSum.decomposeLinearEquiv D.piece).toLinearMap)

theorem proj_mem (i : ℤ) (x : E) : D.proj i x ∈ D.piece i := by
  let _ := DirectSum.IsInternal.chooseDecomposition D.piece D.internal
  exact (DirectSum.decompose D.piece x i).property

theorem proj_piece (i p : ℤ) (x : E) (hx : x ∈ D.piece p) :
    D.proj i x = if i = p then x else 0 := by
  let _ := DirectSum.IsInternal.chooseDecomposition D.piece D.internal
  change (DirectSum.decompose D.piece x i : E) = _
  split
  · subst i
    exact DirectSum.decompose_of_mem_same D.piece hx
  · exact DirectSum.decompose_of_mem_ne D.piece hx (Ne.symm ‹i ≠ p›)

theorem proj_below {p i : ℤ} (h : i < p) {x : E} (hx : x ∈ D.step p) : D.proj i x = 0 := by
  suffices D.step p ≤ LinearMap.ker (D.proj i) from this hx
  refine iSup₂_le fun j hj y hy ↦ LinearMap.mem_ker.mpr ?_
  rw [D.proj_piece i j _ hy, ite_eq_right (h.trans_le hj).ne]

variable [FiniteDimensional K E]

theorem sum_proj : ∃ s : Finset ℤ, ∀ x : E, ∑ i ∈ s, D.proj i x = x := by
  classical
  have hf := (Module.End.finite_hasEigenvalue D.degree).preimage (Int.cast_injective (α := K)).injOn
  let s := hf.toFinset
  have he : ∑ i ∈ s, D.proj i = LinearMap.id := by
    apply D.ext_on_pieces
    intro p x hx
    by_cases h : x = 0
    · simp [h]
    have hp : p ∈ s := hf.mem_toFinset.mpr
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (D.homogeneous p x hx), h⟩)
    simp only [LinearMap.sum_apply, fun i ↦ D.proj_piece i p x hx, Finset.sum_ite_eq',
      ite_eq_left hp, LinearMap.id_apply]
  exact ⟨s, fun x ↦ by rw [← LinearMap.sum_apply, he, LinearMap.id_apply]⟩

variable (preserves : ∀ h ∈ H, ∀ p x, x ∈ D.piece p → h x ∈ D.piece p)

/-- The `(i,j)` matrix block, with both source and target in the centralizer. -/
def block (T : commutant H) (i j : ℤ) : commutant H :=
  ⟨(D.proj i).comp (T.val.comp (D.proj j)),
    D.block_mem preserves D.proj D.proj_piece T.property i j⟩

omit [FiniteDimensional K E] in
theorem block_homogeneous (T : commutant H) (i j : ℤ) :
    D.block preserves T i j ∈ D.centralPiece H (i - j) := by
  intro p x hx
  change D.proj i (T.val (D.proj j x)) ∈ D.piece (p + (i - j))
  rw [D.proj_piece j p x hx]
  split
  · rw [show p + (i - j) = i by omega]
    exact D.proj_mem _ _
  · simp

omit [FiniteDimensional K E] in
theorem block_zero_of_lt {T : commutant H} {r i j : ℤ}
    (hT : T.val ∈ endStep D.step r) (h : i - j < r) :
    D.block preserves T i j = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact D.proj_below (show i < j + r by omega)
    (hT j _ (D.piece_le_step le_rfl (D.proj_mem j x)))

/-- To check a submodule contains `T`, it suffices to check its homogeneous blocks. -/
theorem mem_of_blocks (M : Submodule K (commutant H)) (T : commutant H)
    (hm : ∀ i j, D.block preserves T i j ∈ M) : T ∈ M := by
  obtain ⟨s, hs⟩ := D.sum_proj
  have he : ∑ j ∈ s, ∑ i ∈ s, D.block preserves T i j = T := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    simp only [Submodule.coe_sum, LinearMap.sum_apply, block, LinearMap.comp_apply, hs]
    rw [← map_sum, hs]
  rw [← he]
  exact M.sum_mem fun j _ ↦ M.sum_mem fun i _ ↦ hm i j

/-- The weight-zero grading on the centralizer, with degree operator `[P,-]`. -/
def centralGrading : HodgeGrading K (commutant H) where
  piece := D.centralPiece H
  degree := commutator ⟨D.degree, D.degree_mem preserves⟩
  homogeneous := by
    intro d T ht
    apply Subtype.ext
    apply D.ext_on_pieces
    intro p x hx
    change D.degree (T.val x) - T.val (D.degree x) = (d : K) • T.val x
    rw [D.homogeneous _ _ (ht p x hx), D.homogeneous _ _ hx, map_smul,
      ← sub_smul, Int.cast_add, add_sub_cancel_left]
  decompose := by
    intro T
    have h : T ∈ ⨆ d, D.centralPiece H d := by
      apply D.mem_of_blocks preserves
      exact fun i j ↦ Submodule.mem_iSup_of_mem (i - j) (D.block_homogeneous preserves T i j)
    obtain ⟨f, hf, he⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ T).mp h
    exact ⟨f.support, f, fun i _ ↦ hf i, he.symm⟩

/-- The filtration of the constructed grading is the intersection with the End
filtration. In particular, the reverse inclusion is not a strictness assumption. -/
theorem centralGrading_step (r : ℤ) :
    (D.centralGrading preserves).step r = (endStep D.step r).comap (commutant H).subtype := by
  apply le_antisymm
  · refine iSup₂_le fun d hd T ht p ↦ ?_
    suffices h : D.step p ≤ (D.step (p + r)).comap T.val from fun _ hx ↦ h hx
    exact iSup₂_le fun q hq x hx ↦ D.piece_le_step (show p + r ≤ q + d by omega) (ht q x hx)
  · intro T hT
    apply D.mem_of_blocks preserves
    intro i j
    by_cases h : r ≤ i - j
    · exact (D.centralGrading preserves).piece_le_step h (D.block_homogeneous preserves T i j)
    · rw [D.block_zero_of_lt preserves (T := T) (r := r) hT (lt_of_not_ge h)]
      exact Submodule.zero_mem _

/-- Restriction of a degree projector on End to the centralizer, evaluated on `Eʲ`. -/
theorem central_proj_on_piece (d : ℤ) (T : commutant H) {j : ℤ} {v : E}
    (hv : v ∈ D.piece j) :
    (((D.centralGrading preserves).proj d) T).val v = D.proj (j + d) (T.val v) := by
  let G := D.centralGrading preserves
  obtain ⟨s, f, hf, rfl⟩ := G.decompose T
  change (G.proj d _).val v = _
  rw [map_sum, Submodule.coe_sum, LinearMap.sum_apply, Submodule.coe_sum,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have he : (f i).val v ∈ D.piece (j + i) := hf i hi j v hv
  rw [G.proj_piece d i _ (hf i hi), D.proj_piece _ _ _ he]
  by_cases e : d = i <;> simp [e]

/-- The central projector has an explicit formula in terms of the original ones. -/
theorem central_proj_sum (d : ℤ) (T : commutant H) (s : Finset ℤ)
    (hs : ∀ v : E, ∑ i ∈ s, D.proj i v = v) (v : E) :
    (((D.centralGrading preserves).proj d) T).val v =
      ∑ j ∈ s, D.proj (j + d) (T.val (D.proj j v)) := by
  conv_lhs => rw [← hs v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ D.central_proj_on_piece preserves d T (D.proj_mem j v)

end Splitting

/-- The original splitting provides a commuting projection onto each step at a point. -/
theorem step_projection [CharZero K] [FiniteDimensional K E]
    (preserves : ∀ h ∈ H, ∀ p x, x ∈ D.piece p → h x ∈ D.piece p) (p : ℤ) :
    ∃ P : E →ₗ[K] E, P ∈ commutant H ∧ LinearMap.IsProj (D.step p) P := by
  obtain ⟨s, hs⟩ := D.sum_proj
  let P := ∑ i ∈ s with p ≤ i, D.proj i
  refine ⟨P, (commutant H).sum_mem (fun i _ ↦ D.projection_mem preserves D.proj D.proj_piece i),
    ?_, ?_⟩
  · intro v
    unfold P
    rw [LinearMap.sum_apply]
    exact (D.step p).sum_mem fun i hi ↦
      D.piece_le_step (Finset.mem_filter.mp hi).2 (D.proj_mem i v)
  · intro v hv
    unfold P
    rw [LinearMap.sum_apply]
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ s) ?_) (hs v)
    intro i hi hpi
    exact D.proj_below (lt_of_not_ge fun h ↦ hpi (Finset.mem_filter.mpr ⟨hi, h⟩)) hv

section Ranks

variable {Y : Type*} [TopologicalSpace Y]

/-- A family of projections with continuous coefficients in a fixed ambient
space has locally constant rank, even when the fibre has no chosen norm. -/
theorem rank_of_continuous_projections
    {U W : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (L : U →ₗ[ℂ] W) (hinj : Function.Injective L)
    (F : Y → Submodule ℂ U) (P : Y → U →ₗ[ℂ] U)
    (hp : ∀ y, LinearMap.IsProj (F y) (P y)) (hc : ∀ u, Continuous fun y ↦ L (P y u))
    (x : Y) : ∃ O : Set Y, IsOpen O ∧ x ∈ O ∧
      ∀ y ∈ O, finrank ℂ (F y) = finrank ℂ (F x) := by
  classical
  obtain ⟨R, hR⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have tr : Continuous fun y ↦ LinearMap.trace ℂ U (P y) := by
    let b := Module.finBasis ℂ U
    simp only [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.diag_apply,
      LinearMap.toMatrix_apply]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have h := ((b.coord i).comp R).continuous_of_finiteDimensional.comp (hc (b i))
    have hRL (v : U) : R (L v) = v := DFunLike.congr_fun hR v
    simpa only [Function.comp_def, LinearMap.comp_apply, hRL, Basis.coord_apply] using h
  let n := finrank ℂ U
  let rank : Y → Fin (n + 1) := fun y ↦
    ⟨finrank ℂ (F y), Nat.lt_succ_of_le (F y).finrank_le⟩
  have hi : Function.Injective (fun i : Fin (n + 1) ↦ (i.val : ℂ)) :=
    fun _ _ h ↦ Fin.ext (Nat.cast_injective (R := ℂ) h)
  obtain ⟨O, ho, hx, hr⟩ := rank_neighbourhood (rank := rank) hi tr (fun y ↦ (hp y).trace) x
  exact ⟨O, ho, hx, fun y hy ↦ congrArg Fin.val (hr y hy)⟩

/-- On a chart of fixed Hodge types the original continuous projectors suffice.
Neither continuity of the central projections nor the trace-rank identity is assumed. -/
theorem central_rank_neighbourhood {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (D : Y → HodgeGrading ℂ V) {H : Set (V →ₗ[ℂ] V)}
    (preserves : ∀ y, ∀ h ∈ H, ∀ p v, v ∈ (D y).piece p → h v ∈ (D y).piece p)
    (s : Finset ℤ) (hs : ∀ y v, ∑ i ∈ s, (D y).proj i v = v)
    (hc : ∀ i v, Continuous fun y ↦ (D y).proj i v) (d : ℤ) (x : Y) :
    ∃ O : Set Y, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O,
      finrank ℂ ((D y).centralPiece H d) = finrank ℂ ((D x).centralPiece H d) := by
  let G := fun y ↦ (D y).centralGrading (preserves y)
  let L : commutant H →ₗ[ℂ] V →L[ℂ] V :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (commutant H).subtype
  have hi : Function.Injective L := fun _ _ h ↦
    Subtype.ext (LinearMap.toContinuousLinearMap.injective h)
  refine rank_of_continuous_projections L hi (fun y ↦ (D y).centralPiece H d)
    (fun y ↦ (G y).proj d) ?_ ?_ x
  · intro y
    refine ⟨(G y).proj_mem d, fun v hv ↦ ?_⟩
    rw [(G y).proj_piece d d _ hv, ite_eq_left rfl]
  · intro T
    apply continuous_clm_apply.mpr
    intro v
    change Continuous fun y ↦ ((((D y).centralGrading (preserves y)).proj d) T).val v
    simp_rw [fun y ↦ (D y).central_proj_sum (preserves y) d T s (hs y) v]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have hP : Continuous fun y ↦ LinearMap.toContinuousLinearMap ((D y).proj (j + d)) :=
      continuous_clm_apply.mpr (hc (j + d))
    exact hP.clm_apply (T.val.continuous_of_finiteDimensional.comp (hc j v))

end Ranks

section Variation
open Filter Topology

variable {X V C : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup C] [NormedSpace ℂ C]

/-- The filtration drops by at most `k` in direction `u`. For `k = 0` this
is the kernel condition for the differential of the filtration. -/
def DropsAt (F : X → ℤ → Submodule ℂ V) (x u : X) (k : ℤ) : Prop :=
  ∀ p (s : X → V), AnalyticAt ℂ s x → (∀ᶠ y in 𝓝 x, s y ∈ F y p) →
    fderiv ℂ s x u ∈ F x (p - k)

/-- Griffiths transversality in a flat chart, tested on germs of analytic sections. -/
def HorizontalAt (F : X → ℤ → Submodule ℂ V) (x : X) : Prop :=
  ∀ u, DropsAt F x u 1

/-- Local analytic sections of each filtration step span its fibre at `x`. -/
def HasSectionsAt (F : X → ℤ → Submodule ℂ V) (x : X) : Prop :=
  ∀ p v, v ∈ F x p → ∃ s : X → V, AnalyticAt ℂ s x ∧
    (∀ᶠ y in 𝓝 x, s y ∈ F y p) ∧ s x = v

variable {F : X → ℤ → Submodule ℂ V} {x : X}

/-- Local analytic retractions of the original filtration give the section hypothesis. -/
theorem hasSectionsAt_of_projections
    (h : ∀ p, ∃ R : X → V →L[ℂ] V, AnalyticAt ℂ R x ∧
      ∀ᶠ y in 𝓝 x, LinearMap.IsProj (F y p) (R y)) : HasSectionsAt F x := by
  intro p v hv
  obtain ⟨R, hR, hp⟩ := h p
  refine ⟨fun y ↦ R y v, ?_, hp.mono fun y hy ↦ hy.map_mem v, hp.self_of_nhds.map_id v hv⟩
  exact ((ContinuousLinearMap.apply ℂ V v).analyticAt _).comp hR

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ C]

/-- The Hom rule and its restriction to any constant subspace in one statement.
For a germ `T` of degree at least `r`, extend `v ∈ Fᵖ` to `s`. Both `d(Ts)` and
`T(ds)` land in `F^(p+r-k)`, so their difference `dT(v)` does too. -/
theorem dropsAt_endStep {u : X} {k : ℤ} (hF : DropsAt F x u k) (hs : HasSectionsAt F x)
    (L : C →ₗ[ℂ] V →ₗ[ℂ] V) :
    DropsAt (fun y r ↦ (endStep (F y) r).comap L) x u k := by
  let B : C →L[ℂ] V →L[ℂ] V := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp L)
  intro r T hT hTm p v hv
  obtain ⟨s, hsa, hsm, rfl⟩ := hs p v hv
  have ha : AnalyticAt ℂ (fun y ↦ B (T y) (s y)) x :=
    (B.analyticAt_bilinear _).comp (hT.prod hsa)
  have hm : ∀ᶠ y in 𝓝 x, B (T y) (s y) ∈ F y (p + r) := by
    filter_upwards [hTm, hsm] with y hTy hsy
    exact hTy p _ hsy
  have hprod := hF (p + r) _ ha hm
  have hd := ((B.hasFDerivAt.comp x hT.differentiableAt.hasFDerivAt).clm_apply
    hsa.differentiableAt.hasFDerivAt).fderiv
  change fderiv ℂ (fun y ↦ (B ∘ T) y (s y)) x u ∈ F x (p + r - k) at hprod
  rw [hd] at hprod
  change B (T x) (fderiv ℂ s x u) + B (fderiv ℂ T x u) (s x) ∈ F x (p + r - k) at hprod
  have hfirst : B (T x) (fderiv ℂ s x u) ∈ F x (p + r - k) := by
    rw [show p + r - k = p - k + r by omega]
    exact hTm.self_of_nhds (p - k) _ (hF p s hsa hsm)
  change B (fderiv ℂ T x u) (s x) ∈ F x (p + (r - k))
  rw [show p + (r - k) = p + r - k by omega]
  simpa only [add_sub_cancel_left] using (F x _).sub_mem hprod hfirst

theorem horizontalAt_endStep (hF : HorizontalAt F x) (hs : HasSectionsAt F x)
    (L : C →ₗ[ℂ] V →ₗ[ℂ] V) :
    HorizontalAt (fun y r ↦ (endStep (F y) r).comap L) x :=
  fun u ↦ dropsAt_endStep (hF u) hs L

/-- If the original steps have local analytic projections in the chosen constant
space of endomorphisms, testing just those sections of degree zero detects the
reverse implication. This works simultaneously for the kernel and horizontality. -/
theorem dropsAt_endStep_iff (L : C →ₗ[ℂ] V →ₗ[ℂ] V) (hF : ∀ y, Antitone (F y))
    (hR : ∀ p, ∃ R : X → C, AnalyticAt ℂ R x ∧
      ∀ᶠ y in 𝓝 x, LinearMap.IsProj (F y p) (L (R y))) (u : X) {k : ℤ} (hk : 0 ≤ k) :
    DropsAt (fun y r ↦ (endStep (F y) r).comap L) x u k ↔ DropsAt F x u k := by
  let B : C →L[ℂ] V →L[ℂ] V := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp L)
  constructor
  · intro h p s hs hm
    obtain ⟨R, ha, hp⟩ := hR p
    have hr : ∀ᶠ y in 𝓝 x, R y ∈ (endStep (F y) 0).comap L := by
      filter_upwards [hp] with y hy
      intro q v hv
      change L (R y) v ∈ F y (q + 0)
      rw [add_zero]
      rcases le_total q p with hq | hq
      · exact hF y hq (hy.map_mem v)
      · rw [hy.map_id v (hF y hq hv)]
        exact hv
    have he : (fun y ↦ (B ∘ R) y (s y)) =ᶠ[𝓝 x] s := by
      filter_upwards [hp, hm] with y hy hsy
      exact hy.map_id _ hsy
    have hd := ((B.hasFDerivAt.comp x ha.differentiableAt.hasFDerivAt).clm_apply
      hs.differentiableAt.hasFDerivAt).fderiv
    have heq : L (R x) (fderiv ℂ s x u) + L (fderiv ℂ R x u) (s x) = fderiv ℂ s x u :=
      DFunLike.congr_fun (hd.symm.trans (he.fderiv_eq (𝕜 := ℂ))) u
    have h₁ := hF x (show p - k ≤ p by omega) (hp.self_of_nhds.map_mem (fderiv ℂ s x u))
    have h₂ : L (fderiv ℂ R x u) (s x) ∈ F x (p - k) := by
      rw [show p - k = p + (0 - k) by omega]
      exact h 0 R ha hr p _ hm.self_of_nhds
    rw [← heq]
    exact (F x _).add_mem h₁ h₂
  · intro h
    refine dropsAt_endStep h ?_ L
    apply hasSectionsAt_of_projections
    intro p
    obtain ⟨R, ha, hp⟩ := hR p
    refine ⟨B ∘ R, (B.analyticAt _).comp ha, ?_⟩
    exact hp.mono fun y hy ↦ ⟨hy.map_mem, hy.map_id⟩

/-- Change the kernel of a local projection to the fixed complement `ker P`.
Both the moving subspace and that complement are invariant, which forces
commutation even when the supplied analytic projection `R` is not equivariant. -/
theorem analytic_commuting_projection {M : X → Submodule ℂ V} {H : Set (V →ₗ[ℂ] V)}
    (hM : ∀ y, ∀ h ∈ H, ∀ v, v ∈ M y → h v ∈ M y)
    (P : V →L[ℂ] V) (hP : LinearMap.IsProj (M x) P) (hc : P.toLinearMap ∈ commutant H)
    (R : X → V →L[ℂ] V) (ha : AnalyticAt ℂ R x) (hr : ∀ᶠ y in 𝓝 x, LinearMap.IsProj (M y) (R y)) :
    ∃ Q : X → V →L[ℂ] V, AnalyticAt ℂ Q x ∧ ∀ᶠ y in 𝓝 x,
      (Q y).toLinearMap ∈ commutant H ∧ LinearMap.IsProj (M y) (Q y) := by
  let A := fun y ↦ P * R y + (1 - P) * (1 - R y)
  have hA : AnalyticAt ℂ A x :=
    (analyticAt_const.mul ha).add ((analyticAt_const.sub analyticAt_const).mul
      (analyticAt_const.sub ha))
  have hu : IsUnit (A x) := by
    have hp (v : V) : P (R x v) = R x v := hP.map_id _ (hr.self_of_nhds.map_mem _)
    have hrp (v : V) : R x (P v) = P v := hr.self_of_nhds.map_id _ (hP.map_mem _)
    have hpp (v : V) : P (P v) = P v := hP.map_id _ (hP.map_mem _)
    have hrr (v : V) : R x (R x v) = R x v := hr.self_of_nhds.map_id _ (hr.self_of_nhds.map_mem _)
    refine isUnit_iff_exists.mpr ⟨1 + P - R x, ?_, ?_⟩ <;> ext v <;>
      simp only [A, mul_apply_eq_comp, add_apply,
        sub_apply, one_apply_eq_self, map_sub, map_add,
        hp, hrp, hpp, hrr] <;> abel
  have hne : ∀ᶠ y in 𝓝 x, IsUnit (A y) :=
    hA.continuousAt (Units.isOpen.mem_nhds hu)
  let Q := fun y ↦ Ring.inverse (A y) * P
  have ha' : AnalyticAt ℂ Ring.inverse (A x) := analyticAt_inverse hu.unit
  refine ⟨Q, (ha'.comp hA).mul analyticAt_const, ?_⟩
  filter_upwards [hr, hne] with y hy hunit
  have hinj : Function.Injective (A y) := by
    have hi : Function.LeftInverse (Ring.inverse (A y) : V →L[ℂ] V) (A y) :=
      fun v ↦ DFunLike.congr_fun (Ring.inverse_mul_cancel _ hunit) v
    exact hi.injective
  have hq (v : V) : A y (Q y v) = P v :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hunit) (P v)
  have hfix (v : V) (hv : v ∈ M y) : A y v = P v := by
    simp only [A, add_apply, mul_apply_eq_comp,
      sub_apply, one_apply_eq_self, hy.map_id _ hv,
      sub_self, map_zero, add_zero]
  have hpr (v : V) : P (A y v) = P (R y v) := by
    have hpp (w : V) : P (P w) = P w := hP.map_id _ (hP.map_mem _)
    simp only [A, add_apply, mul_apply_eq_comp,
      sub_apply, one_apply_eq_self, map_sub, map_add, hpp,
      sub_self, add_zero]
  have hm (v : V) : Q y v ∈ M y := by
    have he : R y (Q y v) = Q y v := by
      apply hinj
      rw [hfix _ (hy.map_mem _), ← hpr, hq, hP.map_id _ (hP.map_mem _)]
    exact he ▸ hy.map_mem (Q y v)
  refine ⟨?_, hm, fun v hv ↦ hinj ((hq v).trans (hfix v hv).symm)⟩
  intro h hh
  have hc' (w : V) : P (h w) = h (P w) := DFunLike.congr_fun (hc h hh) w
  apply LinearMap.ext
  intro v
  change Q y (h v) = h (Q y v)
  apply hinj
  rw [hq, hfix _ (hM y h hh _ (hm _)), hc', hc', ← hfix _ (hm v), hq]

/-- Equivariant analytic projections on the original filtration are automatic
from ordinary analytic projections and preservation of the Hodge summands. -/
theorem analytic_step_projections (D : X → HodgeGrading ℂ V) {H : Set (V →ₗ[ℂ] V)}
    (preserves : ∀ y, ∀ h ∈ H, ∀ p v, v ∈ (D y).piece p → h v ∈ (D y).piece p)
    (hR : ∀ p, ∃ R : X → V →L[ℂ] V, AnalyticAt ℂ R x ∧
      ∀ᶠ y in 𝓝 x, LinearMap.IsProj ((D y).step p) (R y)) (p : ℤ) :
    ∃ Q : X → V →L[ℂ] V, AnalyticAt ℂ Q x ∧ ∀ᶠ y in 𝓝 x,
      (Q y).toLinearMap ∈ commutant H ∧ LinearMap.IsProj ((D y).step p) (Q y) := by
  obtain ⟨P, hc, hp⟩ := (D x).step_projection (preserves x) p
  obtain ⟨R, ha, hr⟩ := hR p
  refine analytic_commuting_projection (M := fun y ↦ (D y).step p) ?_
    (LinearMap.toContinuousLinearMap P) ⟨hp.map_mem, hp.map_id⟩ hc R ha hr
  intro y h hh
  suffices hs : (D y).step p ≤ ((D y).step p).comap h from fun _ hv ↦ hs hv
  exact iSup₂_le fun i hi v hv ↦ (D y).piece_le_step hi (preserves y h hh i v hv)

omit [FiniteDimensional ℂ C] in
/-- An analytic germ in the ambient endomorphism space taking values in the
centralizer lifts analytically to any finite dimensional normed model. -/
theorem lift_analytic_commuting {H : Set (V →ₗ[ℂ] V)} (e : C ≃ₗ[ℂ] commutant H)
    {S : X → V →L[ℂ] V} (ha : AnalyticAt ℂ S x)
    (hs : ∀ᶠ y in 𝓝 x, (S y).toLinearMap ∈ commutant H) :
    ∃ T : X → C, AnalyticAt ℂ T x ∧ ∀ᶠ y in 𝓝 x, (e (T y)).val = (S y).toLinearMap := by
  let L : C →ₗ[ℂ] V →L[ℂ] V := LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((commutant H).subtype.comp e.toLinearMap)
  have hi : Function.Injective L := fun _ _ he ↦
    e.injective (Subtype.ext (LinearMap.toContinuousLinearMap.injective he))
  obtain ⟨B, hB⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨B ∘ S, ((LinearMap.toContinuousLinearMap B).analyticAt _).comp ha, ?_⟩
  filter_upwards [hs] with y hy
  obtain ⟨v, hv⟩ := e.surjective ⟨(S y).toLinearMap, hy⟩
  have he : L v = S y := by
    change LinearMap.toContinuousLinearMap (e v).val = S y
    rw [hv]
    rfl
  have he' : B (S y) = v := he ▸ (show B (L v) = v from DFunLike.congr_fun hB v)
  simp only [Function.comp_apply, he', hv]

/-- Normed realization of the same centralizer for differentiation. -/
def normedCommutant (H : Set (V →ₗ[ℂ] V)) : Submodule ℂ (V →L[ℂ] V) :=
  (commutant H).map LinearMap.toContinuousLinearMap.toLinearMap

def toCommutant (H : Set (V →ₗ[ℂ] V)) : normedCommutant H ≃ₗ[ℂ] commutant H :=
  (LinearMap.toContinuousLinearMap.submoduleMap (commutant H)).symm

/-- Transversality for the filtration of the actual centralizer grading, using
only the original local sections, original horizontality and the fixed action.
Any normed model works, in particular `e := toCommutant H`. -/
theorem horizontalAt_centralGrading (D : X → HodgeGrading ℂ V) {H : Set (V →ₗ[ℂ] V)}
    (preserves : ∀ y, ∀ h ∈ H, ∀ p v, v ∈ (D y).piece p → h v ∈ (D y).piece p)
    (e : C ≃ₗ[ℂ] commutant H)
    (hF : HorizontalAt (fun y ↦ (D y).step) x) (hs : HasSectionsAt (fun y ↦ (D y).step) x) :
    HorizontalAt (fun y r ↦ (((D y).centralGrading (preserves y)).step r).comap
      e.toLinearMap) x := by
  simp only [centralGrading_step, ← Submodule.comap_comp]
  exact horizontalAt_endStep (C := C) (F := fun y ↦ (D y).step) hF hs
    ((commutant H).subtype.comp e.toLinearMap)

/-- In particular, with `k = 0` the original period differential and the one on
its centralizer have the same kernel in the analytic-section formulation. The
projection germs on `V` need not commute with the stabilizer. -/
theorem dropsAt_centralGrading_iff (D : X → HodgeGrading ℂ V) {H : Set (V →ₗ[ℂ] V)}
    (preserves : ∀ y, ∀ h ∈ H, ∀ p v, v ∈ (D y).piece p → h v ∈ (D y).piece p)
    (e : C ≃ₗ[ℂ] commutant H)
    (hR : ∀ p, ∃ R : X → V →L[ℂ] V, AnalyticAt ℂ R x ∧
      ∀ᶠ y in 𝓝 x, LinearMap.IsProj ((D y).step p) (R y)) (u : X) {k : ℤ} (hk : 0 ≤ k) :
    DropsAt (fun y r ↦ (((D y).centralGrading (preserves y)).step r).comap e.toLinearMap) x u k ↔
      DropsAt (fun y ↦ (D y).step) x u k := by
  simp only [centralGrading_step, ← Submodule.comap_comp]
  refine dropsAt_endStep_iff (C := C) (F := fun y ↦ (D y).step)
    ((commutant H).subtype.comp e.toLinearMap) (fun y ↦ (D y).step_antitone) ?_ u hk
  intro p
  obtain ⟨Q, ha, hq⟩ := analytic_step_projections D preserves hR p
  obtain ⟨T, ht, he⟩ := lift_analytic_commuting e ha (hq.mono fun _ hy ↦ hy.1)
  refine ⟨T, ht, ?_⟩
  filter_upwards [hq, he] with y hy hty
  change LinearMap.IsProj ((D y).step p) (e (T y)).val
  rw [hty]
  exact ⟨hy.2.map_mem, hy.2.map_id⟩

end Variation

section AnalyticFiltration
open Filter Topology

/-- Finiteness of the original grading gives a bounded exhaustive filtration. -/
theorem step_bounds [CharZero K] [FiniteDimensional K E] :
    ∃ (a : ℤ) (n : ℕ), D.step a = ⊤ ∧ D.step (a + n) = ⊥ := by
  obtain ⟨s, hs⟩ := D.sum_proj
  obtain ⟨a, ha⟩ := s.bddBelow
  obtain ⟨b, hb⟩ := s.bddAbove
  refine ⟨a, (b + 1 - a).toNat, Submodule.eq_top_iff'.mpr ?_, (Submodule.eq_bot_iff _).mpr ?_⟩
  · intro v
    rw [← hs v]
    exact (D.step a).sum_mem fun i hi ↦ D.piece_le_step (ha hi) (D.proj_mem i v)
  · intro v hv
    rw [← hs v]
    refine Finset.sum_eq_zero fun i hi ↦ D.proj_below ?_ hv
    have : i ≤ b := hb hi
    omega

variable {X V C : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ C] {x : X}

/-- For a family of projections, a full or zero fibre persists near a point.
Applied to just the two endpoint steps, this makes bounds locally uniform. -/
theorem local_step_bounds (D : X → HodgeGrading ℂ V)
    (hR : ∀ p, ∃ R : X → V →L[ℂ] V, AnalyticAt ℂ R x ∧
      ∀ᶠ y in 𝓝 x, LinearMap.IsProj ((D y).step p) (R y)) :
    ∃ (a : ℤ) (n : ℕ), ∀ᶠ y in 𝓝 x, (D y).step a = ⊤ ∧ (D y).step (a + n) = ⊥ := by
  obtain ⟨a, n, ha, hn⟩ := (D x).step_bounds
  obtain ⟨P, hp, hp'⟩ := hR a
  obtain ⟨Q, hq, hq'⟩ := hR (a + n)
  have hp1 : P x = 1 := by
    ext v
    exact hp'.self_of_nhds.map_id v (by rw [ha]; exact Submodule.mem_top)
  have hq0 : Q x = 0 := by
    ext v
    have hm := hq'.self_of_nhds.map_mem v
    rw [hn] at hm
    exact hm
  have hu : ∀ᶠ y in 𝓝 x, IsUnit (P y) :=
    hp.continuousAt (Units.isOpen.mem_nhds (show IsUnit (P x) by rw [hp1]; exact isUnit_one))
  have hv : ∀ᶠ y in 𝓝 x, IsUnit (1 - Q y) :=
    (continuousAt_const.sub hq.continuousAt) (Units.isOpen.mem_nhds
      (show IsUnit (1 - Q x) by rw [hq0, sub_zero]; exact isUnit_one))
  refine ⟨a, n, ?_⟩
  filter_upwards [hp', hq', hu, hv] with y hy hy' hyu hyv
  constructor
  · refine Submodule.eq_top_iff'.mpr fun v ↦ ?_
    obtain ⟨T, hT⟩ := hyu.exists_right_inv
    have he : P y (T v) = v := DFunLike.congr_fun hT v
    exact he ▸ hy.map_mem (T v)
  · refine (Submodule.eq_bot_iff _).mpr fun v hmem ↦ ?_
    have hz : (1 - Q y) v = 0 := by rw [sub_apply, one_apply_eq_self, hy'.map_id v hmem, sub_self]
    have he : Ring.inverse (1 - Q y) ((1 - Q y) v) = v :=
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ hyv) v
    rw [hz, map_zero] at he
    exact he.symm

/-- A telescoping projection on the Hom filtration. No compatibility between
successive retractions is needed. -/
def homProj (Q : ℤ → V →L[ℂ] V) (a : ℤ) (n : ℕ) (r : ℤ) :
    (V →L[ℂ] V) →L[ℂ] (V →L[ℂ] V) :=
  ∑ i ∈ Finset.range n, ContinuousLinearMap.mulLeftRight ℂ (V →L[ℂ] V)
    (Q (a + i + r)) (Q (a + i) - Q (a + (i + 1 : ℕ)))

omit [FiniteDimensional ℂ V] in
theorem homProj_spec {F : ℤ → Submodule ℂ V} (hf : Antitone F)
    {H : Set (V →ₗ[ℂ] V)} {a r : ℤ} {n : ℕ} (ha : F a = ⊤) (hn : F (a + n) = ⊥)
    (Q : ℤ → V →L[ℂ] V)
    (hQ : ∀ i ∈ Finset.range n, ((Q (a + i)).toLinearMap ∈ commutant H ∧
        LinearMap.IsProj (F (a + i)) (Q (a + i))) ∧
      ((Q (a + (i + 1 : ℕ))).toLinearMap ∈ commutant H ∧
        LinearMap.IsProj (F (a + (i + 1 : ℕ))) (Q (a + (i + 1 : ℕ)))) ∧
      ((Q (a + i + r)).toLinearMap ∈ commutant H ∧
        LinearMap.IsProj (F (a + i + r)) (Q (a + i + r))))
    (hqa : LinearMap.IsProj (F a) (Q a)) (hqn : LinearMap.IsProj (F (a + n)) (Q (a + n)))
    (T : V →L[ℂ] V) (ht : T.toLinearMap ∈ commutant H) :
    (homProj Q a n r T).toLinearMap ∈ commutant H ∧
    (homProj Q a n r T).toLinearMap ∈ endStep F r ∧
    (T.toLinearMap ∈ endStep F r → homProj Q a n r T = T) := by
  have he (v : V) : homProj Q a n r T v = ∑ i ∈ Finset.range n,
      Q (a + i + r) (T (Q (a + i) v - Q (a + (i + 1 : ℕ)) v)) := by
    simp only [homProj, sum_apply, ContinuousLinearMap.mulLeftRight_apply,
      mul_apply_eq_comp, sub_apply]
  refine ⟨?_, ?_, ?_⟩
  · unfold homProj
    rw [sum_apply]
    change ContinuousLinearMap.toLinearMapRingHom _ ∈ commutant H
    rw [map_sum]
    refine (commutant H).sum_mem fun i hi ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hQ i hi
    exact comp_mem_centralizer (comp_mem_centralizer h3.1 ht) ((commutant H).sub_mem h1.1 h2.1)
  · intro p v hv
    change homProj Q a n r T v ∈ F _
    rw [he]
    refine (F _).sum_mem fun i hi ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hQ i hi
    by_cases h : p ≤ a + i
    · exact hf (show p + r ≤ a + i + r by omega) (h3.2.map_mem _)
    rw [h1.2.map_id v (hf (by omega) hv), h2.2.map_id v (hf (by omega) hv),
      sub_self, map_zero, map_zero]
    exact (F _).zero_mem
  · intro ht'
    ext v
    rw [he]
    calc
      _ = ∑ i ∈ Finset.range n, (T (Q (a + i) v) - T (Q (a + (i + 1 : ℕ)) v)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨h1, h2, h3⟩ := hQ i hi
        rw [← map_sub]
        exact h3.2.map_id _ (ht' (a + i) _ ((F _).sub_mem (h1.2.map_mem v)
          (hf (by omega) (h2.2.map_mem v))))
      _ = T v := by
        rw [Finset.sum_range_sub' (fun i : ℕ ↦ T (Q (a + i) v)) n]
        have ht0 : Q (a + n) v = 0 := (Submodule.eq_bot_iff _).mp hn _ (hqn.map_mem v)
        rw [Nat.cast_zero, add_zero, hqa.map_id v (by rw [ha]; exact Submodule.mem_top),
          ht0, map_zero, sub_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Holomorphic subbundles on the centralizer, exhibited by local analytic
projections. The only projection germs in the hypotheses are for the original
filtration. No centralizer rank hypothesis or uniform grading bounds are used. -/
theorem analytic_centralGrading_projections (D : X → HodgeGrading ℂ V) {H : Set (V →ₗ[ℂ] V)}
    (preserves : ∀ y, ∀ h ∈ H, ∀ p v, v ∈ (D y).piece p → h v ∈ (D y).piece p)
    (e : C ≃ₗ[ℂ] commutant H)
    (hR : ∀ p, ∃ R : X → V →L[ℂ] V, AnalyticAt ℂ R x ∧
      ∀ᶠ y in 𝓝 x, LinearMap.IsProj ((D y).step p) (R y)) (r : ℤ) :
    ∃ P : X → C →L[ℂ] C, AnalyticAt ℂ P x ∧ ∀ᶠ y in 𝓝 x,
      LinearMap.IsProj ((((D y).centralGrading (preserves y)).step r).comap e.toLinearMap) (P y) := by
  obtain ⟨a, n, hb⟩ := local_step_bounds D hR
  choose Q ha hq using analytic_step_projections D preserves hR
  let B := fun y ↦ homProj (fun i ↦ Q i y) a n r
  have hB : AnalyticAt ℂ B x := by
    unfold B homProj
    refine Finset.analyticAt_fun_sum _ fun i _ ↦ ?_
    exact (ContinuousLinearMap.analyticAt_bilinear (G := (V →L[ℂ] V) →L[ℂ] V →L[ℂ] V)
      (ContinuousLinearMap.mulLeftRight ℂ (V →L[ℂ] V)) _).comp
      ((ha (a + i + r)).prod ((ha (a + i)).sub (ha (a + (i + 1 : ℕ)))))
  let L : C →L[ℂ] V →L[ℂ] V := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp ((commutant H).subtype.comp e.toLinearMap))
  have hi : Function.Injective L.toLinearMap := fun _ _ he ↦
    e.injective (Subtype.ext (LinearMap.toContinuousLinearMap.injective he))
  obtain ⟨J, hj⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let A := LinearMap.toContinuousLinearMap J
  have hid (v : C) : A (L v) = v := DFunLike.congr_fun hj v
  have hl (S : V →L[ℂ] V) (hs : S.toLinearMap ∈ commutant H) : (e (A S)).val = S.toLinearMap := by
    obtain ⟨v, hv⟩ := e.surjective ⟨S.toLinearMap, hs⟩
    have hv' : L v = S := by
      change LinearMap.toContinuousLinearMap (e v).val = S
      rw [hv]
      rfl
    rw [← hv', hid]
    rfl
  refine ⟨fun y ↦ A.comp ((B y).comp L), ?_, ?_⟩
  · let pre := (ContinuousLinearMap.compL ℂ C (V →L[ℂ] V) (V →L[ℂ] V)).flip L
    let post := ContinuousLinearMap.compL ℂ C (V →L[ℂ] V) C A
    exact ((post.comp pre).analyticAt _).comp hB
  · let ok := fun i y ↦ (Q i y).toLinearMap ∈ commutant H ∧
        LinearMap.IsProj ((D y).step i) (Q i y)
    have hall : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range n, ok (a + i) y ∧
        ok (a + (i + 1 : ℕ)) y ∧ ok (a + i + r) y :=
      (eventually_all_finset _).mpr fun i _ ↦ (hq _).and ((hq _).and (hq _))
    filter_upwards [hb, hq a, hq (a + n), hall] with y hy hy0 hyn hall'
    rw [centralGrading_step]
    have hspec (v : C) := homProj_spec (D y).step_antitone hy.1 hy.2 (fun i ↦ Q i y)
      (H := H) (r := r) hall' hy0.2 hyn.2 (L v) (e v).property
    constructor
    · intro v
      change (e (A (B y (L v)))).val ∈ endStep (D y).step r
      rw [hl _ (hspec v).1]
      exact (hspec v).2.1
    · intro v hv
      change A (B y (L v)) = v
      have he : B y (L v) = L v := (hspec v).2.2 hv
      rw [he, hid]

end AnalyticFiltration

end Q478.Hodge.HodgeGrading
end
