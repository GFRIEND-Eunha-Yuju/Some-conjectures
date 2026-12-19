import PolarizedDifferential

/-!
# First jets of the induced Higgs field on the commutant

In any normed realization of the commutant of a family fixing the period
germ, differentiate genuine holomorphic sections of its induced filtration.
The degree `d-1` projection is the commutator action. A single column, that
of the grading operator, recovers the original period differential.
-/
noncomputable section
open Filter Topology Set Module
open scoped TensorProduct
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Hodge.PeriodTransport
open Positive.HodgeAdapter Positive.PeriodDifferential
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
namespace Q478.Twelve.PolarizedHiggs
open CentralPolarization PolarizedDifferential

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : E → Flag M} {x : E} {H : Set (End ℂ V)}

section Central
variable (e : W ≃ₗ[ℂ] commutant H) (h : Horizontal (fun y ↦ (F y).fil) x)
  (hH : H ⊆ germFixing M (fun y ↦ (F y).fil) x)

omit [NormedSpace ℂ E] in
/-- Only preservation of the germ is needed. -/
theorem preserve (hH : H ⊆ germFixing M (fun y ↦ (F y).fil) x) :
    ∀ g ∈ H, ∀ p v, v ∈ (grading (F x)).piece p → g v ∈ (grading (F x)).piece p := by
  intro g hg
  obtain ⟨U,hu,a,rfl,ha,_,hf⟩ := hH hg
  exact preserves_grade (F x) a ha (hf x (mem_of_mem_nhds hu))

/-- Grading and filtration on the same fibre. -/
def splitAtGerm (hH : H ⊆ germFixing M (fun y ↦ (F y).fil) x) : HodgeGrading ℂ (commutant H) :=
  (grading (F x)).centralGrading (preserve hH)

omit [NormedSpace ℂ E] [FiniteDimensional ℂ W] in
theorem step_at (hH : H ⊆ germFixing M (fun y ↦ (F y).fil) x) (d : ℤ) :
    ((splitAtGerm hH).step d).comap e.toLinearMap = centralFil e (F x).fil d := by
  unfold splitAtGerm
  rw [centralGrading_step, grading_step, ← Submodule.comap_comp]
  rfl

include h hH in
theorem horizontal_at : Horizontal (fun y ↦ centralFil e (F y).fil) x := by
  obtain ⟨U,ho,hx,he⟩ := germFixing_eq M (fun y ↦ (F y).fil) x
  exact (transfer_at e (hH.trans_eq he) (ho.mem_nhds hx)
    (Eventually.of_forall fun y ↦ (F y).pos) h).1

include h hH in
/-- Every homogeneous element has a holomorphic lift in the centralizer.
No local trivialization of the graded pieces is an input. -/
theorem exists_lift {d : ℤ} (T : (grading (F x)).centralPiece H d) :
    ∃ s : E → W, IsSection (fun y ↦ centralFil e (F y).fil) x d s ∧ e (s x) = T.val := by
  have hm : e.symm T.val ∈ centralFil e (F x).fil d := by
    rw [← step_at e hH, Submodule.mem_comap, LinearEquiv.coe_coe, e.apply_symm_apply]
    exact (splitAtGerm hH).piece_le_step le_rfl T.property
  obtain ⟨s,hs,he,_⟩ := (horizontal_at e h hH).lift d _ hm
  exact ⟨s,hs,by rw [he,e.apply_symm_apply]⟩

/-- First derivative of the section, read in the next commutant grade. -/
def jet (hH : H ⊆ germFixing M (fun y ↦ (F y).fil) x) (d : ℤ) (s : E → W) :
    E →ₗ[ℂ] commutant H :=
  ((splitAtGerm hH).proj (d-1)).comp (e.toLinearMap.comp (fderiv ℂ s x).toLinearMap)

/-- The analytic derivative in every degree computes the induced Higgs arrow. -/
theorem jet_eq {d : ℤ} {T : (grading (F x)).centralPiece H d} {s : E → W}
    (hs : IsSection (fun y ↦ centralFil e (F y).fil) x d s) (he : e (s x) = T.val) (u : E) :
    jet e hH d s u = (centralArrow h hH d u T).val := by
  let B : W →L[ℂ] V →L[ℂ] V := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp ((commutant H).subtype.comp e.toLinearMap))
  have hm : ∀ᶠ y in 𝓝 x, ((B ∘ s) y).toLinearMap ∈ endStep (F y).fil d := hs.mem
  have hd : OfDegree (F x) d ((B ∘ s) x).toLinearMap := by
    change OfDegree (F x) d (e (s x)).val
    rw [he]
    exact T.property
  apply Subtype.ext
  apply (grading (F x)).ext_on_pieces
  intro p v hv
  have ha := commutator_section h ((B.analyticAt _).comp hs.hol) hm hd u (p := p) hv
  rw [fderiv_comp _ B.differentiableAt hs.hol.differentiableAt, B.fderiv] at ha
  change (F x).Q (p+d-1) ((e (fderiv ℂ s x u)).val v) =
    lowering F x u ((e (s x)).val v) - (e (s x)).val (lowering F x u v) at ha
  rw [he] at ha
  change (((grading (F x)).centralGrading (preserve hH)).proj (d-1)
    (e (fderiv ℂ s x u))).val v = _
  rw [central_proj_on_piece _ _ _ _ hv, grading_proj, ← add_sub_assoc]
  exact ha

/-- The grading operator, as a degree-zero vector of the actual commutant. -/
def degreeVector (hH : H ⊆ germFixing M (fun y ↦ (F y).fil) x) :
    (grading (F x)).centralPiece H 0 :=
  ⟨⟨_,(grading (F x)).degree_mem (preserve hH)⟩, by
    intro p v hv
    change (grading (F x)).degree v ∈ (grading (F x)).piece (p+0)
    rw [add_zero, (grading (F x)).homogeneous p _ hv]
    exact Submodule.smul_mem _ _ hv⟩

include h in
theorem degree_jet {s : E → W} (hs : IsSection (fun y ↦ centralFil e (F y).fil) x 0 s)
    (he : e (s x) = (degreeVector hH).val) (u : E) :
    (jet e hH 0 s u).val = lowering F x u := by
  rw [jet_eq e h hH (T := degreeVector hH) hs he]
  exact lowering_recover F x u

omit [NormedSpace ℂ E] in
/-- A marked polarized flag realizing the centralizer filtration as a germ. -/
theorem exists_flag : ∃ G : E → Flag (centralModel e (F x) (preserve hH)),
    (fun y ↦ (G y).fil) =ᶠ[𝓝 x] (fun y ↦ centralFil e (F y).fil) := by
  obtain ⟨U,ho,hx,he⟩ := germFixing_eq M (fun y ↦ (F y).fil) x
  obtain ⟨B,hB,hp⟩ := fixed_flags (Eventually.of_forall fun y ↦ (F y).pos)
    (ho.mem_nhds hx) (hH.trans_eq he)
  exact ⟨fun y ↦ ⟨_,central_positive e (F x) (preserve hH) (B y) (hp y)⟩,
    hB.symm.fun_comp (centralFil e)⟩

variable {G : E → Flag (centralModel e (F x) (preserve hH))}
  (hG : (fun y ↦ (G y).fil) =ᶠ[𝓝 x] (fun y ↦ centralFil e (F y).fil))

omit [NormedSpace ℂ E] in
include hG in
/-- Orthogonal Hodge summands of the induced positive flag are the actual
homogeneous endomorphisms of the given commutant. -/
theorem grade_at (d : ℤ) :
    (G x).grade d = ((grading (F x)).centralPiece H d).comap e.toLinearMap := by
  let D := PeriodHodge.pullGrading e (splitAtGerm hH)
  have hf : (G x).fil = D.step := by
    refine hG.eq_of_nhds.trans ?_
    funext i
    exact (step_at e hH i).symm.trans (CentralVariation.pull_step e _ i).symm
  change (G x).fil d ⊓ ((G x).fil (d+1)).orthogonalBilin (centralForm M e) = _
  rw [hf]
  exact (central_polarizes (F x) e (preserve hH)).grade_eq d

omit [NormedSpace ℂ E] in
include hG in
/-- The orthogonal and algebraic degree projectors agree, without requiring
a holomorphic splitting away from the centre. -/
theorem proj_at (d : ℤ) (w : W) :
    e ((G x).Q d w) = (splitAtGerm hH).proj d (e w) := by
  obtain ⟨I,f,hf,rfl⟩ := (grading (G x)).decompose w
  rw [map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hv : f i ∈ (G x).grade i := hf i hi
  have hv' : e (f i) ∈ (splitAtGerm hH).piece i := (grade_at e hH hG i).le hv
  rw [Q_on_grade _ _ hv,(splitAtGerm hH).proj_piece d i _ hv']
  split <;> simp

include hG in
/-- In an actual positive period flag the usual graph-coordinate Higgs map
is exactly the restriction of the commutator. -/
theorem theta_eq {d : ℤ} (v : (G x).grade d) (u : E) :
    e (theta G x d u v).val =
      (commutator (centralLowering h hH u).val (e v.val)) := by
  have hg := (horizontal_at e h hH).congr hG.symm
  obtain ⟨s,hs,he,_⟩ := hg.lift d v.val v.property.1
  have hs' : IsSection (fun y ↦ centralFil e (F y).fil) x d s := by
    refine ⟨hs.hol,?_⟩
    filter_upwards [hs.mem,hG] with y hy hfy
    exact hfy ▸ hy
  have hv : e v.val ∈ (grading (F x)).centralPiece H d := (grade_at e hH hG d).le v.property
  have eq : (⟨(G x).Q d (s x), (G x).Q_mem _ _⟩ : (G x).grade d) = v := by
    apply Subtype.ext
    change (G x).Q d (s x) = _
    rw [he,Q_on_grade _ _ v.property,ite_eq_left rfl]
  have et := theta_section hg hs u
  rw [eq] at et
  rw [et,proj_at e hH hG]
  exact jet_eq e h hH (T := ⟨_,hv⟩) hs' (congrArg e he) u

/-- Only the class of the initial value modulo the next filtration step
enters the derivative. In particular lifts need not be pure at the centre. -/
theorem jet_class {d : ℤ} {s : E → W}
    (hs : IsSection (fun y ↦ centralFil e (F y).fil) x d s) (u : E) :
    jet e hH d s u = commutator (centralLowering h hH u).val
      ((splitAtGerm hH).proj d (e (s x))) := by
  obtain ⟨B,hB⟩ := exists_flag e hH
  have hs' : IsSection (fun y ↦ (B y).fil) x d s := by
    refine ⟨hs.hol,?_⟩
    filter_upwards [hs.mem,hB] with y hy hfy
    exact hfy.symm ▸ hy
  have ht := theta_eq e h hH hB ⟨(B x).Q d (s x),(B x).Q_mem _ _⟩ u
  rw [theta_section ((horizontal_at e h hH).congr hB.symm) hs' u,proj_at e hH hB] at ht
  exact ht.trans (congrArg _ (proj_at e hH hB d (s x)))

include h in
/-- Recovery for any lift of the *class* of the grading operator. -/
theorem degree_class {s : E → W} (hs : IsSection (fun y ↦ centralFil e (F y).fil) x 0 s)
    (he : (splitAtGerm hH).proj 0 (e (s x)) = (degreeVector hH).val) (u : E) :
    (jet e hH 0 s u).val = lowering F x u := by
  rw [jet_class e h hH hs,he]
  exact lowering_recover F x u

include h hG in
/-- Kernel comparison for the actual degree-zero graph arrow of any such
polarized flag. It holds even on the rank-drop locus. -/
theorem theta_ker_at : LinearMap.ker (theta G x 0) = invisible (fun y ↦ (F y).fil) x := by
  rw [← lowering_ker h]
  ext u
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro hu
    let P := degreeVector hH
    have hp : e.symm P.val ∈ (G x).grade 0 := by
      rw [grade_at e hH hG, Submodule.mem_comap, LinearEquiv.coe_coe, e.apply_symm_apply]
      exact P.property
    have ht := theta_eq e h hH hG ⟨_,hp⟩ u
    rw [hu,LinearMap.zero_apply,Submodule.coe_zero,map_zero,e.apply_symm_apply] at ht
    exact (lowering_recover F x u).symm.trans (congrArg Subtype.val ht.symm)
  · intro hu
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    apply e.injective
    rw [theta_eq e h hH hG,LinearMap.zero_apply,Submodule.coe_zero,map_zero]
    apply Subtype.ext
    change (lowering F x u).comp (e v.val).val - (e v.val).val.comp (lowering F x u) = 0
    rw [hu,LinearMap.zero_comp,LinearMap.comp_zero,sub_zero]

end Central

end Q478.Twelve.PolarizedHiggs
