import PolarizedHiggs

/-!
# The Higgs field on the complexified real stalk and detection by one column

We use the actual period frame coordinates. A chart fixer need only act on
these flags. No auxiliary invariant lattice in the original representation
is required. Evaluation at the original grading element recovers the
entire original lowering operator, including on the rank-drop locus.
-/
noncomputable section
open Filter Topology Set Module
open scoped TensorProduct
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Hodge.PeriodTransport
open Positive.HodgeAdapter Positive.PeriodDifferential Positive.TransportAdapter
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
namespace Q478.Twelve.PolarizedDetection
open PeriodFrames PolarizedFrames CentralPolarization PolarizedDifferential

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}

/-- Commuting consecutive blocks imply the endomorphism-valued Higgs equation. -/
theorem lowering_integrable {F : E → Flag M} {z : E} {u v : E}
    (hi : ∀ p, (theta F z (p-1) u).comp (theta F z p v) =
      (theta F z (p-1) v).comp (theta F z p u)) :
    (lowering F z u).comp (lowering F z v) = (lowering F z v).comp (lowering F z u) := by
  apply (grading (F z)).ext_on_pieces
  intro p w hw
  let t : (F z).grade p := ⟨w,hw⟩
  have he (a c : E) : lowering F z a (lowering F z c w) =
      (theta F z (p-1) a (theta F z p c t)).val := by
    rw [lowering_on_grade (F := F) (x := z) c (p := p) hw]
    exact lowering_on_grade (F := F) (x := z) a (theta F z p c t).property
  rw [LinearMap.comp_apply,LinearMap.comp_apply,he,he]
  exact congrArg Subtype.val (DFunLike.congr_fun (hi p) t)

section Frames
variable {W G Y Z B : Type} [AddCommGroup W] [Module ℝ W] [Group G] [MulAction G Y]
  [DistribMulAction G W] [SMulCommClass G ℝ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} (D : Datum b G Y M)
  {L : PeriodLocal.Model E G Y Z B} {S : Set E} (P : Patches L S)
  (i x : S) (hx : x ∈ P.U i)

/-- At a point of the patch the orthogonal grading agrees with the grading
obtained by complexifying the real commutant. -/
theorem frame_grade (d : ℤ) :
    (centralFlag D P i x.val).grade d =
      ((grading (flags D P i x.val)).centralPiece (operators b P i) d).comap
        (toCommutant (operators b P i)).toLinearMap := by
  let e := toCommutant (operators b P i)
  let A := PeriodHodge.pullGrading e
    ((grading (flags D P i x.val)).centralGrading (preserves D P i _))
  have hf : (centralFlag D P i x.val).fil = A.step := by
    funext p
    exact (central_step e (preserves D P i) x.val p).symm.trans
      (CentralVariation.pull_step e _ p).symm
  change (centralFlag D P i x.val).fil d ⊓
    ((centralFlag D P i x.val).fil (d+1)).orthogonalBilin (centralForm M e) = _
  rw [hf]
  exact (central_polarizes (flags D P i x.val) e (preserves D P i _)).grade_eq d

variable [CompleteSpace E] [CompleteSpace Z] [Countable G]

theorem coord_grade (d : ℤ) (w : ℂ ⊗[ℝ] P.Space W x) :
    coordinates P b i x hx w ∈ (centralFlag D P i x.val).grade d ↔
      w ∈ (stalkGrading D P i x hx).piece d := by
  rw [frame_grade]
  let e := toCommutant (operators b P i)
  let T := (grading (flags D P i x.val)).centralPiece (operators b P i) d
  change e (e.symm (flat b P i x hx w)) ∈ T ↔ flat b P i x hx w ∈ T
  rw [e.apply_symm_apply]

theorem coord_proj (d : ℤ) (w : ℂ ⊗[ℝ] P.Space W x) :
    coordinates P b i x hx ((stalkGrading D P i x hx).proj d w) =
      (centralFlag D P i x.val).Q d (coordinates P b i x hx w) := by
  obtain ⟨I,f,hf,rfl⟩ := (stalkGrading D P i x hx).decompose w
  rw [map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [(stalkGrading D P i x hx).proj_piece d j _ (hf j hj),
    Q_on_grade _ _ ((coord_grade D P i x hx j _).mpr (hf j hj))]
  split <;> simp

/-- The entire Higgs operator on the actual complexified real stalk. -/
def stalkField : E →ₗ[ℂ] End ℂ (ℂ ⊗[ℝ] P.Space W x) :=
  (coordinates P b i x hx).symm.conj.toLinearMap.comp
    (lowering (centralFlag D P i) x.val)

theorem coord_field (u : E) (w : ℂ ⊗[ℝ] P.Space W x) :
    coordinates P b i x hx (stalkField D P i x hx u w) =
      lowering (centralFlag D P i) x.val u (coordinates P b i x hx w) := by
  let c := coordinates P b i x hx
  change c (c.symm (lowering (centralFlag D P i) x.val u (c w))) = _
  exact c.apply_symm_apply _

theorem stalkField_degree (u : E) (d : ℤ) {w : ℂ ⊗[ℝ] P.Space W x}
    (hw : w ∈ (stalkGrading D P i x hx).piece d) :
    stalkField D P i x hx u w ∈ (stalkGrading D P i x hx).piece (d-1) := by
  rw [← coord_grade,coord_field]
  exact lowering_degree _ _ _ d _ ((coord_grade D P i x hx d w).mpr hw)

variable (h : Horizontal (original D P i) x.val)
include h in
/-- The value of a graded arrow is the projected derivative of any lift of
its class in the original chart filtration. -/
theorem stalkField_section {d : ℤ} {s : E → normedCommutant (operators b P i)}
    (hs : IsSection (chartFil D P i) x.val d s) (u : E) :
    let c := coordinates P b i x hx
    let A := stalkGrading D P i x hx
    stalkField D P i x hx u (A.proj d (c.symm (s x.val))) =
      A.proj (d-1) (c.symm (fderiv ℂ s x.val u)) := by
  have he := centralFlag_germ D P i x hx
  have hc := (chart_variation D P i x hx h).2.1.congr he.symm
  have hs' : IsSection (fun y ↦ (centralFlag D P i y).fil) x.val d s := by
    refine ⟨hs.hol,?_⟩
    filter_upwards [hs.mem,he] with y hy ey
    rwa [ey]
  dsimp only
  apply (coordinates P b i x hx).injective
  rw [coord_field,coord_proj,coord_proj,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact lowering_section (F := centralFlag D P i) hc hs' u

include h in
/-- Every homogeneous stalk vector has a holomorphic lift. -/
theorem stalk_lift {d : ℤ} {w : ℂ ⊗[ℝ] P.Space W x}
    (hw : w ∈ (stalkGrading D P i x hx).piece d) :
    ∃ s, IsSection (chartFil D P i) x.val d s ∧ s x.val = coordinates P b i x hx w := by
  have hm := (stalkGrading D P i x hx).piece_le_step le_rfl hw
  rw [stalk_step] at hm
  obtain ⟨s,hs,he,_⟩ := (chart_variation D P i x hx h).2.1.lift d _ hm
  exact ⟨s,hs,he⟩

/-- Realization as endomorphisms of the original polarized vector space. -/
def readFrame (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (i x : S) (hx : x ∈ P.U i) :
    (ℂ ⊗[ℝ] P.Space W x) →ₗ[ℂ] End ℂ V :=
  (commutant (operators b P i)).subtype.comp (flat b P i x hx).toLinearMap

theorem readFrame_coord (w : ℂ ⊗[ℝ] P.Space W x) :
    (toCommutant (operators b P i) (coordinates P b i x hx w)).val = readFrame P b i x hx w :=
  congrArg Subtype.val ((toCommutant (operators b P i)).apply_symm_apply _)

include h in
private theorem field_piece (u : E) {d : ℤ} {w : ℂ ⊗[ℝ] P.Space W x}
    (hw : w ∈ (stalkGrading D P i x hx).piece d) :
    let A := lowering (flags D P i) x.val u
    let T := readFrame P b i x hx w
    readFrame P b i x hx (stalkField D P i x hx u w) = A.comp T - T.comp A := by
  let e := toCommutant (operators b P i)
  let c := coordinates P b i x hx
  let J := (grading (flags D P i x.val)).centralGrading (preserves D P i _)
  let f := flat b P i x hx
  have hh := h.congr ((flags_eq D P i x hx).symm.fun_comp Flag.fil)
  obtain ⟨s,hs,he⟩ := stalk_lift D P i x hx h hw
  have ht := stalkField_section D P i x hx h hs u
  dsimp only at ht
  rw [he, LinearEquiv.symm_apply_apply, (stalkGrading D P i x hx).proj_piece d d w hw,
    ite_eq_left rfl] at ht
  have hp (z : ℂ ⊗[ℝ] P.Space W x) (j : ℤ) :
      f ((stalkGrading D P i x hx).proj j z) = J.proj j (f z) := by
    obtain ⟨I,t,hf,rfl⟩ := (stalkGrading D P i x hx).decompose z
    rw [map_sum,map_sum,map_sum,map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [J.proj_piece j k (f (t k)) (hf k hk), (stalkGrading D P i x hx).proj_piece _ _ _ (hf k hk)]
    split <;> simp
  have hc (v : normedCommutant (operators b P i)) : f (c.symm v) = e v := f.apply_symm_apply _
  let R : normedCommutant (operators b P i) →L[ℂ] V →L[ℂ] V :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
      ((commutant (operators b P i)).subtype.comp e.toLinearMap))
  have hm : ∀ᶠ y in 𝓝 x.val, ((R ∘ s) y).toLinearMap ∈ endStep (flags D P i y).fil d := by
    filter_upwards [hs.mem,flags_eq D P i x hx] with y hy ey
    rw [ey]
    exact hy
  have hd : OfDegree (flags D P i x.val) d ((R ∘ s) x.val).toLinearMap := by
    change OfDegree _ _ (e (s x.val)).val
    rw [he,readFrame_coord]
    exact hw
  dsimp only
  rw [ht]
  apply (grading (flags D P i x.val)).ext_on_pieces
  intro p v hv
  have ha := commutator_section (F := flags D P i) hh ((R.analyticAt _).comp hs.hol)
    hm hd u (p := p) hv
  rw [fderiv_comp _ R.differentiableAt hs.hol.differentiableAt, R.fderiv] at ha
  change (flags D P i x.val).Q (p+d-1) ((e (fderiv ℂ s x.val u)).val v) =
    lowering (flags D P i) x.val u ((e (s x.val)).val v) -
      (e (s x.val)).val (lowering (flags D P i) x.val u v) at ha
  rw [he, readFrame_coord] at ha
  change (f ((stalkGrading D P i x hx).proj (d-1) (c.symm (fderiv ℂ s x.val u)))).val v = _
  rw [hp,hc,central_proj_on_piece _ _ _ _ hv, grading_proj, ← add_sub_assoc]
  exact ha

include h in
/-- The induced differential is the commutator on every actual stalk vector. -/
theorem stalkField_commutator (u : E) (w : ℂ ⊗[ℝ] P.Space W x) :
    let A := lowering (flags D P i) x.val u
    let T := readFrame P b i x hx w
    readFrame P b i x hx (stalkField D P i x hx u w) = A.comp T - T.comp A := by
  obtain ⟨I,t,ht,rfl⟩ := (stalkGrading D P i x hx).decompose w
  dsimp only
  rw [map_sum,map_sum,map_sum]
  apply LinearMap.ext
  intro v
  rw [LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j hj ↦ DFunLike.congr_fun (field_piece D P i x hx h u (ht j hj)) v

/-- The original degree operator is a vector in the complexified real stalk. -/
def degreeElement : ℂ ⊗[ℝ] P.Space W x :=
  (flat b P i x hx).symm ⟨_,(grading (flags D P i x.val)).degree_mem (preserves D P i _)⟩

theorem read_degree : readFrame P b i x hx (degreeElement D P i x hx) =
    (grading (flags D P i x.val)).degree :=
  congrArg Subtype.val ((flat b P i x hx).apply_symm_apply _)

theorem degreeElement_mem : degreeElement D P i x hx ∈ (stalkGrading D P i x hx).piece 0 := by
  intro p v hv
  change readFrame P b i x hx (degreeElement D P i x hx) v ∈ (grading (flags D P i x.val)).piece (p+0)
  rw [read_degree, add_zero, (grading (flags D P i x.val)).homogeneous p _ hv]
  exact Submodule.smul_mem _ _ hv

/-- A single degree-zero column of the actual stalk field. -/
def stalkColumn : E →ₗ[ℂ] ℂ ⊗[ℝ] P.Space W x :=
  (stalkField D P i x hx).flip (degreeElement D P i x hx)

theorem stalkColumn_mem (u : E) : stalkColumn D P i x hx u ∈ (stalkGrading D P i x hx).piece (-1) :=
  stalkField_degree D P i x hx u 0 (degreeElement_mem D P i x hx)

include h in
theorem read_column (u : E) : readFrame P b i x hx (stalkColumn D P i x hx u) =
    lowering (flags D P i) x.val u := by
  change readFrame _ _ _ _ _ (stalkField D P i x hx u (degreeElement D P i x hx)) = _
  rw [stalkField_commutator D P i x hx h, read_degree, lowering_recover]

set_option maxHeartbeats 250000
include h in
theorem stalkColumn_ker : LinearMap.ker (stalkColumn D P i x hx) =
    invisible (original D P i) x.val := by
  have he : original D P i =ᶠ[𝓝 x.val] (fun y ↦ (flags D P i y).fil) :=
    (flags_eq D P i x hx).symm.fun_comp Flag.fil
  rw [invisible_congr he, ← lowering_ker (F := flags D P i) (h.congr he)]
  ext u
  rw [LinearMap.mem_ker,LinearMap.mem_ker,← read_column D P i x hx h]
  exact ⟨fun hu ↦ by rw [hu,map_zero],fun hu ↦ (flat b P i x hx).injective
    (Subtype.ext (hu.trans (map_zero (readFrame P b i x hx)).symm))⟩

include h in
theorem stalkField_ker : LinearMap.ker (stalkField D P i x hx) =
    invisible (original D P i) x.val := by
  rw [← stalkColumn_ker D P i x hx h]
  ext u
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hu
    exact DFunLike.congr_fun hu (degreeElement D P i x hx)
  · intro hu
    have ha := read_column D P i x hx h u
    rw [hu, map_zero] at ha
    apply LinearMap.ext
    intro w
    apply (flat b P i x hx).injective
    apply Subtype.ext
    change readFrame P b i x hx (stalkField D P i x hx u w) = readFrame P b i x hx (0 : ℂ ⊗[ℝ] P.Space W x)
    rw [stalkField_commutator D P i x hx h, ← ha, LinearMap.zero_comp,LinearMap.comp_zero,
      sub_zero,map_zero]

/-- The Higgs equation on the real system after scalar extension. -/
theorem stalkField_integrable (hh : ∀ᶠ y in 𝓝 x.val, Horizontal (original D P i) y) (u v : E) :
    (stalkField D P i x hx u).comp (stalkField D P i x hx v) =
      (stalkField D P i x hx v).comp (stalkField D P i x hx u) := by
  have hg := lowering_integrable (F := centralFlag D P i) (z := x.val) (u := u) (v := v)
    (fun p ↦ central_integrable D P i x hx hh p u v)
  apply LinearMap.ext
  intro w
  apply (coordinates P b i x hx).injective
  rw [LinearMap.comp_apply,LinearMap.comp_apply,coord_field,coord_field,coord_field,coord_field]
  exact DFunLike.congr_fun hg (coordinates P b i x hx w)

include h in
/-- A genuine holomorphic section realizing the single detecting column. -/
theorem exists_degree_section :
    ∃ s, IsSection (chartFil D P i) x.val 0 s ∧
      s x.val = coordinates P b i x hx (degreeElement D P i x hx) ∧
      ∀ u, (stalkGrading D P i x hx).proj (-1)
        ((coordinates P b i x hx).symm (fderiv ℂ s x.val u)) = stalkColumn D P i x hx u := by
  obtain ⟨s,hs,he⟩ := stalk_lift D P i x hx h (degreeElement_mem D P i x hx)
  refine ⟨s,hs,he,fun u ↦ ?_⟩
  have ht := stalkField_section D P i x hx h hs u
  dsimp only at ht
  rw [he, LinearEquiv.symm_apply_apply, (stalkGrading D P i x hx).proj_piece 0 0 _
    (degreeElement_mem D P i x hx), ite_eq_left rfl] at ht
  exact ht.symm

/-- In particular, the open dense locus is detected by the single column,
without either an immersion hypothesis or input sections on the commutant. -/
theorem stalk_open_dense [FiniteDimensional ℂ E] {t : Set E} (ot : IsOpen t)
    (ht : t ⊆ Subtype.val '' P.U i) (hh : ∀ y ∈ t, Horizontal (original D P i) y)
    (hi : ∀ y ∈ t, ∀ᶠ z in 𝓝 y, D.flag (P.F i z) = D.flag (P.F i y) → z = y) :
    ∃ good : Set E, IsOpen good ∧ good ⊆ t ∧ t ⊆ closure good ∧
      ∀ x : S, ∀ hx : x ∈ P.U i, x.val ∈ good → Function.Injective (stalkColumn D P i x hx) ∧
        Function.Injective (stalkField D P i x hx) := by
  obtain ⟨ho,hd⟩ := theta_open_dense D P i ot ht hh hi
  refine ⟨_,ho,fun _ hy ↦ hy.1,hd,?_⟩
  intro y hy hgood
  have hk := (theta_ker D P i y hy (hh _ hgood.1)).symm.trans hgood.2
  exact ⟨LinearMap.ker_eq_bot.mp ((stalkColumn_ker D P i y hy (hh _ hgood.1)).trans hk),
    LinearMap.ker_eq_bot.mp ((stalkField_ker D P i y hy (hh _ hgood.1)).trans hk)⟩

end Frames

end Q478.Twelve.PolarizedDetection
