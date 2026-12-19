import DengGradeGram
import DengGraphGradeVector

/-! # Filtered lifts in a fixed graph chart

Only the central graded basis is fixed. Lift it by the graph of step `p`,
then append the graph basis of step `p+1`. Projection back to the centre
is block upper unitriangular in the central adapted basis. Projection to the
moving grade is used only for a pointwise comparison, not for holomorphy.
-/
noncomputable section
open Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active.Deng.GradeDet
open Higgs.Plucker HodgeAdapter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B Q : Flag M} {p : ℤ} {d : ℤ → ℕ} {l : ℕ}

/-- The graph is read on a fixed vector of the central filtration. Outside
`M.steps` the reading is locally constant, including the final zero step. -/
theorem hol_graph_fil (hb : Q ∈ B.hood) (v : B.fil p) (a : Dual ℂ V) :
    HolAt (fun R ↦ a (B.graph R p v)) Q := by
  by_cases hlo : M.lo ≤ p
  · by_cases hhi : p ≤ M.hi
    · exact hol_graphRead hb (Finset.mem_Icc.mpr ⟨hlo, hhi⟩) a v
    · have hz : (v : V) ∈ (⊥ : Submodule ℂ V) :=
        ((B.pos.anti (show M.hi + 1 ≤ p by omega)).trans_eq B.pos.bot) v.property
      have hv : (v : V) = 0 := by simpa using hz
      simp only [hv, map_zero]
      exact regAt_const
  · refine (show HolAt (fun _ : Flag M ↦ a v) Q from regAt_const).congr ?_
    filter_upwards [B.open_hood.eventually_mem hb] with R hR
    have hv : (v : V) ∈ R.fil p := R.pos.anti (show p ≤ M.lo by omega)
      (by rw [R.pos.top]; exact Submodule.mem_top)
    exact congrArg a (Flag.graph_eq hR hv).symm

/-- An ambient representative in the moving filtration, not in the moving
orthogonal complement. -/
def liftColumn (g : Basis (Fin l) ℂ (B.grade p)) (Q : Flag M) (j : Fin l) : V :=
  B.graph Q p (g j)

theorem liftColumn_mem (g : Basis (Fin l) ℂ (B.grade p)) (Q : Flag M) (j : Fin l) :
    liftColumn g Q j ∈ Q.fil p := B.graph_mem Q p _

theorem liftColumn_center (g : Basis (Fin l) ℂ (B.grade p)) (j : Fin l) :
    liftColumn g B j = (g j : V) := Flag.graph_eq B.mem_hood (g j).property.1

theorem hol_liftColumn (hb : Q ∈ B.hood) (g : Basis (Fin l) ℂ (B.grade p)) (j : Fin l)
    (a : Dual ℂ V) : HolAt (fun R ↦ a (liftColumn g R j)) Q :=
  hol_graph_fil hb (p := p) ⟨g j, (g j).property.1⟩ a

/-- Both blocks are defined independently of a choice of basis at `Q`. -/
def liftColumns (db : ∀ i, d i = stepRank B i) (g : Basis (Fin l) ℂ (B.grade p)) (Q : Flag M) :
    Fin l ⊕ Fin (d (p+1)) → Q.fil p :=
  Sum.elim (fun j ↦ ⟨liftColumn g Q j, liftColumn_mem g Q j⟩)
    (fun j ↦ upper Q p ⟨graphFrame B Q (p+1) (finCongr (db (p+1)) j), B.graph_mem Q _ _⟩)

theorem liftColumns_inl (db : ∀ i, d i = stepRank B i) (g : Basis (Fin l) ℂ (B.grade p))
    (Q : Flag M) (j : Fin l) : (liftColumns db g Q (.inl j) : V) = liftColumn g Q j := rfl

theorem liftColumns_inr (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (j : Fin (d (p+1))) :
    liftColumns db g Q (.inr j) = upper Q p (graphBasis hb (p+1) (finCongr (db (p+1))) j) :=
  Subtype.ext (graphBasis_apply hb (p+1) (finCongr (db (p+1))) j).symm

theorem hol_liftColumns (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (j : Fin l ⊕ Fin (d (p+1))) (a : Dual ℂ V) :
    HolAt (fun R ↦ a (liftColumns db g R j : V)) Q := by
  cases j with
  | inl j => exact hol_liftColumn hb g j a
  | inr j => exact hol_graph_fil hb (finBasis ℂ (B.fil (p+1)) (finCongr (db (p+1)) j)) a

/-- The inverse graph coordinates of the concatenated columns. -/
def backColumns (db : ∀ i, d i = stepRank B i) (g : Basis (Fin l) ℂ (B.grade p)) (Q : Flag M)
    (j : Fin l ⊕ Fin (d (p+1))) : B.fil p :=
  ⟨B.P p (liftColumns db g Q j), B.P_mem _ _⟩

def liftMatrix (db : ∀ i, d i = stepRank B i) (g : Basis (Fin l) ℂ (B.grade p))
    (o : OrderAt p d l) (Q : Flag M) : Matrix (Fin l ⊕ Fin (d (p+1))) (Fin l ⊕ Fin (d (p+1))) ℂ :=
  (graphBasis B.mem_hood p (o.trans (finCongr (db p)))).toMatrix (backColumns db g Q)

def liftDet (db : ∀ i, d i = stepRank B i) (g : Basis (Fin l) ℂ (B.grade p))
    (o : OrderAt p d l) (Q : Flag M) : ℂ := (liftMatrix db g o Q).det

theorem hol_liftMatrix (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (o : OrderAt p d l) (i j : Fin l ⊕ Fin (d (p+1))) :
    HolAt (fun R ↦ liftMatrix db g o R i j) Q := by
  let π := (B.P p).toLinearMap.codRestrict (B.fil p) (B.P_mem p)
  let b := graphBasis B.mem_hood p (o.trans (finCongr (db p)))
  exact hol_liftColumns hb db g j ((b.coord i).comp π)

theorem hol_liftDet (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (o : OrderAt p d l) : HolAt (liftDet db g o) Q := by
  unfold liftDet
  simp only [Matrix.det_apply']
  apply RegAt.sum
  intro σ _
  apply RegAt.mul regAt_const
  apply RegAt.prod
  exact fun i _ ↦ hol_liftMatrix hb db g o (σ i) i

/-- On the hood the fixed-coordinate formula is the actual graph change of basis. -/
theorem liftMatrix_eq (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (o : OrderAt p d l) :
    liftMatrix db g o Q =
      (graphBasis hb p (o.trans (finCongr (db p)))).toMatrix (liftColumns db g Q) := by
  ext i j
  have he : (graphEquiv B.mem_hood p).symm (backColumns db g Q j) =
      (graphEquiv hb p).symm (liftColumns db g Q j) :=
    Subtype.ext (B.P_eq (backColumns db g Q j).property)
  simp only [liftMatrix, Basis.toMatrix_apply, graphBasis, Basis.repr_reindex_apply,
    Basis.map_repr, LinearEquiv.trans_apply, he]

theorem liftDet_eq (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (o : OrderAt p d l) :
    liftDet db g o Q = (graphBasis hb p (o.trans (finCongr (db p)))).det (liftColumns db g Q) := by
  rw [liftDet, liftMatrix_eq hb, Basis.det_apply]

private theorem back_inl (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (j : Fin l) :
    backColumns db g Q (.inl j) = adapted B.mem_hood db g (.inl j) := by
  apply Subtype.ext
  change B.P p (B.graph Q p (g j)) = (splitBasis g _ (.inl j) : V)
  rw [Flag.P_graph hb, B.P_eq (g j).property.1, splitBasis_inl]

private theorem back_inr (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (j : Fin (d (p+1))) :
    (⟨B.P (p+1) (backColumns db g Q (.inr j)), B.P_mem _ _⟩ : B.fil (p+1)) =
      graphBasis B.mem_hood (p+1) (finCongr (db (p+1))) j := by
  have hp (v : V) : B.P (p+1) (B.P p v) = B.P (p+1) v := by
    apply M.ext_right
    intro w
    rw [← B.P_symm, B.h_P _ (B.pos.anti (show p ≤ p+1 by omega) (B.P_mem _ _)), B.P_symm]
  let u := finBasis ℂ (B.fil (p+1)) (finCongr (db (p+1)) j)
  apply Subtype.ext
  rw [graphBasis_apply]
  change B.P (p+1) (B.P p (B.graph Q (p+1) u)) = B.graph B (p+1) u
  rw [hp, Flag.P_graph hb, B.P_eq u.property, Flag.graph_eq B.mem_hood u.property]

/-- In the centre the first columns are unchanged and the next-step
columns can acquire only a grade component. Neither block needs positive rank. -/
theorem backColumns_matrix (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) :
    (adapted B.mem_hood db g).toMatrix (backColumns db g Q) =
      Matrix.fromBlocks 1 (Matrix.of fun i j ↦
        (adapted B.mem_hood db g).repr (backColumns db g Q (.inr j)) (.inl i)) 0 1 := by
  ext (i|i) (j|j)
  · rw [Basis.toMatrix_apply, back_inl hb, Basis.repr_self, Matrix.fromBlocks_apply₁₁]
    simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  · rfl
  · rw [Basis.toMatrix_apply, back_inl hb, Basis.repr_self, Matrix.fromBlocks_apply₂₁]
    simp
  · rw [Basis.toMatrix_apply, adapted, splitBasis_repr_inr, back_inr hb,
      Basis.repr_self, Matrix.fromBlocks_apply₂₂]
    simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]

/-- The determinant is constant, not just a unit after shrinking the hood. -/
theorem liftDet_eq_center (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (o : OrderAt p d l) :
    liftDet db g o Q = scaleAt B.mem_hood db g o := by
  unfold liftDet liftMatrix scaleAt frameFactor
  rw [← Basis.toMatrix_mul_toMatrix _ (adapted B.mem_hood db g), Matrix.det_mul,
    backColumns_matrix hb, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one,
    one_mul, mul_one, Basis.det_apply]

theorem liftDet_ne (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (o : OrderAt p d l) : liftDet db g o Q ≠ 0 :=
  (liftDet_eq_center hb db g o).trans_ne (scaleAt_ne _ _ _ _)

/-- The filtered columns themselves form a basis. Its construction does not
require the caller to specify an ordering. -/
def liftBasis (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) : Basis (Fin l ⊕ Fin (d (p+1))) ℂ (Q.fil p) := by
  let o := ordering B.mem_hood db g
  have hn := liftDet_ne hb db g o
  rw [liftDet_eq hb] at hn
  have h := (graphBasis hb p (o.trans (finCongr (db p)))).is_basis_iff_det.mpr
    (isUnit_iff_ne_zero.mpr hn)
  exact Basis.mk h.1 h.2.ge

theorem liftBasis_apply (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (j : Fin l ⊕ Fin (d (p+1))) :
    liftBasis hb db g j = liftColumns db g Q j := by
  unfold liftBasis
  exact Basis.mk_apply _ _ _

/-- On a central grade the graph representative also agrees with the common
filtered lift. No support restriction is needed, since all other grades vanish. -/
theorem liftColumn_flagLift (g : Basis (Fin l) ℂ (B.grade p)) (Q : Flag M) (j : Fin l) :
    liftColumn g Q j = flagLift B Q (g j) := by
  by_cases hp : p ∈ M.steps
  · exact (flagLift_grade B Q hp (g j).property).symm
  have hv : (g j : V) = 0 := by
    refine (B.sum_Q (g j)).symm.trans (Finset.sum_eq_zero ?_)
    intro i hi
    rw [Q_on_grade B i (g j).property, ite_eq_right (show i ≠ p from fun h ↦ hp (h ▸ hi))]
  rw [liftColumn, hv, map_zero, map_zero]

/-- The pointwise projection is a basis via the induced quotient equivalence.
This is not a holomorphic splitting of the moving Hodge filtration. -/
def liftGradeBasis (hb : Q ∈ B.hood) (g : Basis (Fin l) ℂ (B.grade p)) :
    Basis (Fin l) ℂ (Q.grade p) := g.map (gradeEquiv (flagLift_carries hb) p)

theorem liftGradeBasis_apply (hb : Q ∈ B.hood) (g : Basis (Fin l) ℂ (B.grade p)) (j : Fin l) :
    (liftGradeBasis hb g j : V) = Q.Q p (liftColumn g Q j) := by
  rw [liftGradeBasis, Basis.map_apply, gradeEquiv_apply]
  exact congrArg (fun v : V ↦ Q.Q p v) (liftColumn_flagLift g Q j).symm

/-- Representatives in the literal adjacent subquotient, before taking any
exterior or tensor powers. -/
theorem lift_quotient_basis (hb : Q ∈ B.hood) (g : Basis (Fin l) ℂ (B.grade p)) :
    ∃ a : Basis (Fin l) ℂ (Q.fil p ⧸ (upper Q p).range),
      ∀ j, a j = (upper Q p).range.mkQ ⟨liftColumn g Q j, liftColumn_mem g Q j⟩ :=
  quotient_basis (liftGradeBasis hb g) (graphBasis hb (p+1) (Equiv.refl _))
    (fun j ↦ ⟨liftColumn g Q j, liftColumn_mem g Q j⟩) (fun j ↦ (liftGradeBasis_apply hb g j).symm)

/-- In the moving adapted coordinates the opposite off-diagonal block vanishes:
the second family is already the graph basis of the next step. -/
theorem liftColumns_matrix (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (g' : Basis (Fin l) ℂ (Q.grade p)) :
    (adapted hb db g').toMatrix (liftColumns db g Q) =
      Matrix.fromBlocks (g'.toMatrix (liftGradeBasis hb g)) 0
        (Matrix.of fun i j ↦ (adapted hb db g').repr (liftColumns db g Q (.inl j)) (.inr i)) 1 := by
  have hu (j : Fin (d (p+1))) : liftColumns db g Q (.inr j) = adapted hb db g' (.inr j) := by
    rw [liftColumns_inr hb]
    exact Subtype.ext (splitBasis_inr g' _ j).symm
  ext (i|i) (j|j)
  · rw [Basis.toMatrix_apply, adapted, splitBasis_repr_inl, Matrix.fromBlocks_apply₁₁,
      Basis.toMatrix_apply]
    exact congrArg (fun v ↦ g'.repr v i) (Subtype.ext (liftGradeBasis_apply hb g j).symm)
  · rw [Basis.toMatrix_apply, hu, Basis.repr_self, Matrix.fromBlocks_apply₁₂]
    simp
  · rfl
  · rw [Basis.toMatrix_apply, hu, Basis.repr_self, Matrix.fromBlocks_apply₂₂]
    simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]

/-- Comparison with an arbitrary moving graded basis, with the phase and the
same ordering on both sides. -/
theorem liftDet_eq_scaleAt_mul (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (g' : Basis (Fin l) ℂ (Q.grade p)) (o : OrderAt p d l) :
    liftDet db g o Q = scaleAt hb db g' o * g'.det (liftGradeBasis hb g) := by
  rw [liftDet, liftMatrix_eq hb, ← Basis.toMatrix_mul_toMatrix _ (adapted hb db g'),
    Matrix.det_mul, liftColumns_matrix hb, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    mul_one, scaleAt, frameFactor, Basis.det_apply, Basis.det_apply]

theorem liftDet_eq_scaleAt (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (o : OrderAt p d l) :
    liftDet db g o Q = scaleAt hb db (liftGradeBasis hb g) o := by
  rw [liftDet_eq_scaleAt_mul hb db g (liftGradeBasis hb g), Basis.det_self, mul_one]

theorem scaleAt_liftGradeBasis (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (B.grade p)) (o : OrderAt p d l) :
    scaleAt hb db (liftGradeBasis hb g) o = scaleAt B.mem_hood db g o := by
  rw [← liftDet_eq_scaleAt hb, liftDet_eq_center hb]

variable {s : Finset ℤ} {r : s → ℕ}

def liftFrames (hb : Q ∈ B.hood) (g : Frames B r) : Frames Q r :=
  fun i ↦ liftGradeBasis hb (g i)

theorem scale_liftFrames (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Frames B r) (o : Orders d r) :
    scale hb db (liftFrames hb g) o = scale B.mem_hood db g o := by
  unfold scale
  exact Finset.prod_congr rfl fun i _ ↦
    congrArg (· ^ weight s i) (scaleAt_liftGradeBasis hb db (g i) (o i))

/-- The normalizing scalar is fixed at the centre. Only the pointwise readout
of the filtered representatives uses the moving orthogonal projection. -/
theorem corrected_eq_liftFrames (n : ℕ) (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Frames B r) (g' : Frames Q r) (o : Orders d r) :
    corrected n hb db g' o = (scale B.mem_hood db g o)⁻¹ ^ n • gradedVector n (liftFrames hb g) := by
  rw [corrected_independent n hb db g' (liftFrames hb g) o, corrected, scale_liftFrames]

open TensorBlocks GriffithsPower in
theorem corrected_eq_projected_lift (n : ℕ) (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Frames B r) (g' : Frames Q r) (o : Orders d r) :
    corrected n hb db g' o = (scale B.mem_hood db g o)⁻¹ ^ n •
      multiAlt (r := sizeAt n (weight s) r) (fun c j ↦ Q.Q c.1.val (liftColumn (g c.1) Q j)) := by
  rw [corrected_eq_liftFrames n hb db g g' o]
  simp only [gradedVector, liftFrames, liftGradeBasis_apply]

#print axioms hol_liftColumn
#print axioms hol_liftColumns
#print axioms hol_liftMatrix
#print axioms hol_liftDet
#print axioms liftDet_eq
#print axioms backColumns_matrix
#print axioms liftDet_eq_center
#print axioms liftDet_ne
#print axioms liftBasis_apply
#print axioms liftGradeBasis_apply
#print axioms lift_quotient_basis
#print axioms liftColumns_matrix
#print axioms liftDet_eq_scaleAt_mul
#print axioms liftDet_eq_scaleAt
#print axioms scaleAt_liftGradeBasis
#print axioms scale_liftFrames
#print axioms corrected_eq_liftFrames
#print axioms corrected_eq_projected_lift
end Positive.Active.Deng.GradeDet
end
