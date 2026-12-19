import HiggsPluckerFrame
import DengGradedFrame
import DengMatrixChange

/-! # One step of the determinant filtration on a marked flag

Use the order `grade p`, `fil (p+1)` on both sides.  An arbitrary change of
marking preserving the flags need not preserve the orthogonal splitting.
Its first diagonal block is the induced map on the quotient, computed with
the *target* Hodge projection.  Only the upper right block has to vanish.
-/
noncomputable section
open Module OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active.Deng.GradeDet
open Higgs.Plucker HodgeAdapter
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {M : Model V} {N : Model W} {Q : Flag M} {R : Flag N} {e : V ≃ₗ[ℂ] W} {p : ℤ}

/-- The actual orthogonal splitting, with the graded summand first. -/
def split (Q : Flag M) (p : ℤ) : (Q.grade p × Q.fil (p+1)) ≃ₗ[ℂ] Q.fil p where
  toFun x := ⟨(x.1 : V) + (x.2 : V), (Q.fil p).add_mem x.1.property.1
    (Q.pos.anti (show p ≤ p+1 by omega) x.2.property)⟩
  invFun v := (⟨Q.Q p v, Q.Q_mem p v⟩, ⟨Q.P (p+1) v, Q.P_mem (p+1) v⟩)
  left_inv x := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change Q.Q p ((x.1 : V) + (x.2 : V)) = (x.1 : V)
      rw [map_add, Q_on_grade Q p x.1.property, ite_eq_left rfl,
        (projected_zero_iff Q (Q.pos.anti (show p ≤ p+1 by omega) x.2.property)).mpr x.2.property,
        add_zero]
    · change Q.P (p+1) ((x.1 : V) + (x.2 : V)) = (x.2 : V)
      rw [map_add, P_above_grade Q x.1.property (show p < p+1 by omega), Q.P_eq x.2.property,
        zero_add]
  right_inv v := by
    apply Subtype.ext
    change Q.P p v - Q.P (p+1) v + Q.P (p+1) v = (v : V)
    rw [sub_add_cancel, Q.P_eq v.property]
  map_add' x y := Subtype.ext (add_add_add_comm (x.1 : V) (y.1 : V) (x.2 : V) (y.2 : V))
  map_smul' c x := Subtype.ext (smul_add c (x.1 : V) (x.2 : V)).symm

/-- The restriction of the ambient marking to the actual filtration step. -/
def stepEquiv (he : Carries e Q R) (p : ℤ) : Q.fil p ≃ₗ[ℂ] R.fil p :=
  e.ofSubmodules _ _ (by
    apply Submodule.ext
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, he])

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem stepEquiv_apply (he : Carries e Q R) (p : ℤ) (v : Q.fil p) :
    (stepEquiv he p v : W) = e v := rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
private theorem backwards (he : Carries e Q R) : Carries e.symm R Q := by
  intro i w
  rw [← he i, e.apply_symm_apply]

/-- Changing a representative in the source does not change its projected image.
No isometry assumption on `e` is involved. -/
theorem project_change (he : Carries e Q R) {v : V} (hv : v ∈ Q.fil p) :
    R.Q p (e (Q.Q p v)) = R.Q p (e v) := by
  rw [projected_eq_iff R ((he p _).mpr (Q.Q_mem p v).1) ((he p _).mpr hv), ← map_sub, he]
  exact (projected_eq_iff Q (Q.Q_mem p v).1 hv).mp
    ((Q_on_grade Q p (Q.Q_mem p v)).trans (ite_eq_left rfl))

/-- The quotient equivalence in the positive splitting of each flag. -/
def gradeEquiv (he : Carries e Q R) (p : ℤ) : Q.grade p ≃ₗ[ℂ] R.grade p where
  toFun v := ⟨R.Q p (e v), R.Q_mem p _⟩
  invFun w := ⟨Q.Q p (e.symm w), Q.Q_mem p _⟩
  left_inv v := by
    apply Subtype.ext
    change Q.Q p (e.symm (R.Q p (e v))) = (v : V)
    rw [project_change (backwards he) ((he p _).mpr v.property.1), e.symm_apply_apply,
      Q_on_grade Q p v.property, ite_eq_left rfl]
  right_inv w := by
    apply Subtype.ext
    change R.Q p (e (Q.Q p (e.symm w))) = (w : W)
    rw [project_change he ((backwards he p _).mpr w.property.1), e.apply_symm_apply,
      Q_on_grade R p w.property, ite_eq_left rfl]
  map_add' v w := Subtype.ext (by change R.Q p (e ((v : V) + (w : V))) = _; rw [map_add, map_add]; rfl)
  map_smul' c v := Subtype.ext (by change R.Q p (e (c • (v : V))) = _; rw [map_smul, map_smul]; rfl)

theorem gradeEquiv_apply (he : Carries e Q R) (p : ℤ) (v : Q.grade p) :
    (gradeEquiv he p v : W) = R.Q p (e v) := rfl

theorem gradeEquiv_isometry (he : Carries e Q R) (h : ∀ v w, N.h (e v) (e w) = M.h v w)
    (p : ℤ) (v : Q.grade p) : (gradeEquiv he p v : W) = e v := by
  rw [gradeEquiv_apply, he.graded_projection h, Q_on_grade Q p v.property, ite_eq_left rfl]

section Bases
variable {ι κ : Type} (g : Basis ι ℂ (Q.grade p)) (u : Basis κ ℂ (Q.fil (p+1)))
    (g' : Basis ι ℂ (R.grade p)) (u' : Basis κ ℂ (R.fil (p+1)))

/-- An adapted basis of the lower step, including empty summands. -/
def splitBasis : Basis (ι ⊕ κ) ℂ (Q.fil p) := (g.prod u).map (split Q p)

theorem splitBasis_inl (i : ι) : (splitBasis g u (.inl i) : V) = g i := by
  rw [splitBasis, Basis.map_apply]
  change ((g.prod u (.inl i)).1 : V) + ((g.prod u (.inl i)).2 : V) = _
  rw [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]

theorem splitBasis_inr (j : κ) : (splitBasis g u (.inr j) : V) = u j := by
  rw [splitBasis, Basis.map_apply]
  change ((g.prod u (.inr j)).1 : V) + ((g.prod u (.inr j)).2 : V) = _
  rw [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, Submodule.coe_zero, zero_add]

theorem splitBasis_repr_inl (v : Q.fil p) (i : ι) :
    (splitBasis g u).repr v (.inl i) = g.repr ⟨Q.Q p v, Q.Q_mem p v⟩ i := by
  rw [splitBasis, Basis.map_repr, LinearEquiv.trans_apply, Basis.prod_repr_inl]; rfl

theorem splitBasis_repr_inr (v : Q.fil p) (j : κ) :
    (splitBasis g u).repr v (.inr j) = u.repr ⟨Q.P (p+1) v, Q.P_mem (p+1) v⟩ j := by
  rw [splitBasis, Basis.map_repr, LinearEquiv.trans_apply, Basis.prod_repr_inr]; rfl

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The off-diagonal block below the diagonal is retained: in general it
records the failure of the marking to preserve the orthogonal complements. -/
theorem split_matrix (he : Carries e Q R) :
    LinearMap.toMatrix (splitBasis g u) (splitBasis g' u') (stepEquiv he p).toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix g g' (gradeEquiv he p).toLinearMap) 0
        (Matrix.of fun i j ↦ u'.repr ⟨R.P (p+1) (e (g j)), R.P_mem (p+1) _⟩ i)
        (LinearMap.toMatrix u u' (stepEquiv he (p+1)).toLinearMap) := by
  ext (i|i) (j|j)
  · rw [LinearMap.toMatrix_apply', splitBasis_repr_inl, Matrix.fromBlocks_apply₁₁,
        LinearMap.toMatrix_apply']
    apply congrArg (fun v ↦ g'.repr v i)
    apply Subtype.ext
    change R.Q p (e (splitBasis g u (.inl j))) = R.Q p (e (g j))
    rw [splitBasis_inl]
  · rw [LinearMap.toMatrix_apply', splitBasis_repr_inl, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    have hz : R.Q p (e (splitBasis g u (.inr j))) = 0 := by
      rw [splitBasis_inr]
      exact (projected_zero_iff R (R.pos.anti (show p ≤ p+1 by omega)
        ((he (p+1) _).mpr (u j).property))).mpr ((he (p+1) _).mpr (u j).property)
    exact (congrArg (fun v ↦ g'.repr v i) (Subtype.ext hz :
      (⟨R.Q p (e (splitBasis g u (.inr j))), R.Q_mem p _⟩ : R.grade p) = 0)).trans
      (by rw [map_zero, Finsupp.zero_apply])
  · rw [LinearMap.toMatrix_apply', splitBasis_repr_inr, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
    apply congrArg (fun v ↦ u'.repr v i)
    apply Subtype.ext
    change R.P (p+1) (e (splitBasis g u (.inl j))) = R.P (p+1) (e (g j))
    rw [splitBasis_inl]
  · rw [LinearMap.toMatrix_apply', splitBasis_repr_inr, Matrix.fromBlocks_apply₂₂,
        LinearMap.toMatrix_apply']
    apply congrArg (fun v ↦ u'.repr v i)
    apply Subtype.ext
    change R.P (p+1) (e (splitBasis g u (.inr j))) = e (u j)
    rw [splitBasis_inr, R.P_eq ((he (p+1) _).mpr (u j).property)]

/-- One filtration step, possibly between different marked vector spaces. -/
theorem det_step (he : Carries e Q R) :
    (LinearMap.toMatrix (splitBasis g u) (splitBasis g' u') (stepEquiv he p).toLinearMap).det =
      (LinearMap.toMatrix g g' (gradeEquiv he p).toLinearMap).det *
      (LinearMap.toMatrix u u' (stepEquiv he (p+1)).toLinearMap).det := by
  rw [split_matrix g u g' u' he, Matrix.det_fromBlocks_zero₁₂]

end Bases

/-- The basis-free automorphism version. -/
theorem det_step_self {a : V ≃ₗ[ℂ] V} (ha : Carries a Q Q) (p : ℤ) :
    LinearMap.det (stepEquiv ha p).toLinearMap = LinearMap.det (gradeEquiv ha p).toLinearMap *
      LinearMap.det (stepEquiv ha (p+1)).toLinearMap := by
  let g := finBasis ℂ (Q.grade p)
  let u := finBasis ℂ (Q.fil (p+1))
  simpa only [LinearMap.det_toMatrix] using det_step g u g u ha

/-- The map used to form the literal subquotient. -/
def upper (Q : Flag M) (p : ℤ) : Q.fil (p+1) →ₗ[ℂ] Q.fil p :=
  Submodule.inclusion (Q.pos.anti (show p ≤ p+1 by omega))

/-- The graded block also gives a basis of the module quotient in the
`GradedFrame` convention. The representatives may be arbitrary lifts. -/
theorem quotient_basis {l r : ℕ} (g : Basis (Fin l) ℂ (Q.grade p))
    (u : Basis (Fin r) ℂ (Q.fil (p+1))) (v : Fin l → Q.fil p)
    (hv : ∀ i, Q.Q p (v i) = (g i : V)) :
    ∃ a : Basis (Fin l) ℂ (Q.fil p ⧸ (upper Q p).range),
      ∀ i, a i = (upper Q p).range.mkQ (v i) := by
  let b := (splitBasis g u).reindex (Equiv.sumComm _ _)
  have hu (i : Fin r) : b (.inl i) = upper Q p (u i) := by
    unfold b
    rw [Basis.reindex_apply]
    exact Subtype.ext (splitBasis_inr g u i)
  obtain ⟨a, ha⟩ := GradedFrame.quotient_basis (upper Q p) u b hu
  refine ⟨a, fun i ↦ ?_⟩
  rw [ha, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  have hl : (b (.inr i) : V) = g i := by
    unfold b
    rw [Basis.reindex_apply]
    exact splitBasis_inl g u i
  have hm : (b (.inr i) : V) - (v i : V) ∈ Q.fil (p+1) := by
    rw [hl, ← projected_eq_iff Q (g i).property.1 (v i).property, hv,
      Q_on_grade Q p (g i).property, ite_eq_left rfl]
  exact ⟨⟨_, hm⟩, Subtype.ext rfl⟩

section Graph
variable {B : Flag M} {C : Flag N} {ι : Type}

/-- The Plücker graph basis, in a specified ordering. -/
def graphBasis (hb : Q ∈ B.hood) (p : ℤ) (f : ι ≃ Fin (stepRank B p)) :
    Basis ι ℂ (Q.fil p) :=
  ((finBasis ℂ (B.fil p)).map (graphEquiv hb p)).reindex f.symm

theorem graphBasis_apply (hb : Q ∈ B.hood) (p : ℤ) (f : ι ≃ Fin (stepRank B p)) (i : ι) :
    (graphBasis hb p f i : V) = graphFrame B Q p (f i) := by
  rw [graphBasis, Basis.reindex_apply, Basis.map_apply]; rfl

/-- In particular an ordering for a split basis exists without a rank hypothesis. -/
def graphOrder (hb : Q ∈ B.hood) (a : Basis ι ℂ (Q.fil p)) : ι ≃ Fin (stepRank B p) :=
  a.indexEquiv (graphBasis hb p (Equiv.refl _))

variable [Fintype ι] [DecidableEq ι]

/-- Same column convention as `markedChange`: rows are target coordinates. -/
theorem graph_matrix (h : SameStepRanks B C) (he : Carries e Q R)
    (hb : Q ∈ B.hood) (hc : R ∈ C.hood) (p : ℤ) (f : ι ≃ Fin (stepRank B p)) :
    LinearMap.toMatrix (graphBasis hb p f) (graphBasis hc p (f.trans (finCongr (h p))))
      (stepEquiv he p).toLinearMap = (markedChange e h Q p).submatrix f f := by
  ext i j
  rw [LinearMap.toMatrix_apply', graphBasis, graphBasis, Basis.repr_reindex_apply,
    Basis.reindex_apply, Basis.map_apply, Basis.map_repr]
  rfl

theorem graph_det (h : SameStepRanks B C) (he : Carries e Q R)
    (hb : Q ∈ B.hood) (hc : R ∈ C.hood) (p : ℤ) (f : ι ≃ Fin (stepRank B p)) :
    (LinearMap.toMatrix (graphBasis hb p f) (graphBasis hc p (f.trans (finCongr (h p))))
      (stepEquiv he p).toLinearMap).det = (markedChange e h Q p).det := by
  rw [graph_matrix h he hb hc p f, Matrix.det_submatrix_equiv_self]

/-- Coordinate determinant of an adapted basis in a graph basis. -/
def frameFactor (hb : Q ∈ B.hood) (a : Basis ι ℂ (Q.fil p)) (f : ι ≃ Fin (stepRank B p)) : ℂ :=
  (graphBasis hb p f).det a

theorem frameFactor_ne (hb : Q ∈ B.hood) (a : Basis ι ℂ (Q.fil p)) (f : ι ≃ Fin (stepRank B p)) :
    frameFactor hb a f ≠ 0 := ((graphBasis hb p f).isUnit_det a).ne_zero

/-- Compare both markings before taking the determinant. Using the same
ordering on both sides avoids an artificial permutation sign. -/
theorem det_marked_basis (h : SameStepRanks B C) (he : Carries e Q R)
    (hb : Q ∈ B.hood) (hc : R ∈ C.hood) (a : Basis ι ℂ (Q.fil p)) (a' : Basis ι ℂ (R.fil p))
    (f : ι ≃ Fin (stepRank B p)) :
    (markedChange e h Q p).det * frameFactor hb a f =
      frameFactor hc a' (f.trans (finCongr (h p))) *
        (LinearMap.toMatrix a a' (stepEquiv he p).toLinearMap).det := by
  unfold frameFactor
  rw [Basis.det_apply, Basis.det_apply, ← graph_det h he hb hc p f, ← Matrix.det_mul,
    ← Matrix.det_mul, linearMap_toMatrix_mul_basis_toMatrix, basis_toMatrix_mul_linearMap_toMatrix]

/-- One-step formula for the actual Plücker transitions. `h` can be taken to
be `he.centerRanks hb hc`, and `f` can be supplied by `graphOrder`. The two
nonzero factors are necessary because graph bases are not in general adapted. -/
theorem det_marked_step (h : SameStepRanks B C) (he : Carries e Q R)
    (hb : Q ∈ B.hood) (hc : R ∈ C.hood) (g : Basis ι ℂ (Q.grade p))
    (g' : Basis ι ℂ (R.grade p)) (f : (ι ⊕ Fin (stepRank B (p+1))) ≃ Fin (stepRank B p)) :
    (markedChange e h Q p).det *
        frameFactor hb (splitBasis g (graphBasis hb (p+1) (Equiv.refl _))) f =
      frameFactor hc (splitBasis g' (graphBasis hc (p+1) (finCongr (h (p+1)))))
        (f.trans (finCongr (h p))) *
      ((LinearMap.toMatrix g g' (gradeEquiv he p).toLinearMap).det * (markedChange e h Q (p+1)).det) := by
  rw [det_marked_basis h he hb hc _ (splitBasis g' (graphBasis hc (p+1) (finCongr (h (p+1))))) f,
    det_step]
  exact congrArg (fun z ↦ frameFactor hc (splitBasis g' (graphBasis hc (p+1) (finCongr (h (p+1)))))
    (f.trans (finCongr (h p))) * ((LinearMap.toMatrix g g' (gradeEquiv he p).toLinearMap).det * z))
    (graph_det h he hb hc (p+1) (Equiv.refl _))

end Graph

/-- Read the first block in coordinates supplied by two marked boxes. -/
theorem grade_matrix {A A' ι : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup A'] [Module ℂ A'] [Fintype ι] [DecidableEq ι]
    (he : Carries e Q R) (iso : ∀ v w, N.h (e v) (e w) = M.h v w)
    (a : A ≃ₗ[ℂ] Q.grade p) (a' : A' ≃ₗ[ℂ] R.grade p) (T : A ≃ₗ[ℂ] A')
    (hT : ∀ v, (a' (T v) : W) = e (a v)) (b : Basis ι ℂ A) (b' : Basis ι ℂ A') :
    LinearMap.toMatrix (b.map a) (b'.map a') (gradeEquiv he p).toLinearMap =
      LinearMap.toMatrix b b' T.toLinearMap := by
  ext i j
  have heq : gradeEquiv he p (a (b j)) = a' (T (b j)) :=
    Subtype.ext ((gradeEquiv_isometry he iso p _).trans (hT _).symm)
  rw [LinearMap.toMatrix_apply', Basis.map_apply, Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.coe_coe, heq, a'.symm_apply_apply, LinearMap.toMatrix_apply']
  rfl

#print axioms split_matrix
#print axioms det_step
#print axioms det_step_self
#print axioms quotient_basis
#print axioms frameFactor_ne
#print axioms det_marked_step
#print axioms grade_matrix
end Positive.Active.Deng.GradeDet

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped TensorProduct
namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {r : F.Restriction} {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} {h : PureFrameGrading.Compatible b G F.A F.q}
    {k : ℕ} {a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)}

namespace BoxMarking.QuotColumns
open Deng.GradeDet
variable {n d : ℕ} {A : Finset (Fin n)} {A' : Finset (Fin d)}
    {ρ s ρ' s' : ℝ} {φ : Cn n → P.O.ratPt} {ψ : Cn d → P.O.ratPt}
    {δ δ' : ℝ} {p : ℤ} {l j : ℕ}
    {m : r.BoxMarking h a φ A ρ s} {m' : r.BoxMarking h a ψ A' ρ' s'}
    (X : m.QuotColumns δ p l) (X' : m'.QuotColumns δ' p j)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hδ' : 0 < δ') (hδρ' : δ' ≤ ρ')
    {t : Cn n} {w : Cn d}

/-- The actual projected quotient columns form coordinates on the grade. -/
def columnEquiv (ht : t ∈ sncBox A δ) : Cn l ≃ₗ[ℂ] (m.q (logBranch A t)).grade p :=
  (LinearEquiv.ofInjective (X.readAt hδ hδρ t)
    ((X.projected hδ hδρ).read_injective (logBranch_mem ht))).trans
    (LinearEquiv.ofEq _ _ ((X.projected hδ hδρ).read_range (logBranch_mem ht)))

theorem columnEquiv_apply (ht : t ∈ sncBox A δ) (v : Cn l) :
    (X.columnEquiv hδ hδρ ht v : Cn k) = X.readAt hδ hδρ t v := rfl

/-- The same transition that transports `readAt` gives the first determinant
factor for *every* compatible pair of ordered bases. Neither the transition
nor a rank equality is an input. -/
theorem exists_det_step (ht : t ∈ sncBox A δ) (hw : w ∈ sncBox A' δ') (he : φ t = ψ w) :
    let ht₀ : t ∈ sncBox A ρ := fun i ↦ ⟨(ht i).1.trans_le hδρ, (ht i).2⟩
    let hw₀ : w ∈ sncBox A' ρ' := fun i ↦ ⟨(hw i).1.trans_le hδρ', (hw i).2⟩
    let hc := m.change_carries m' ht₀ hw₀ he
    ∃ T : Cn l ≃ₗ[ℂ] Cn j,
      (∀ v, X'.readAt hδ' hδρ' w (T v) = m.changeAt m' t w (X.readAt hδ hδρ t v)) ∧
      ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
        (c : Basis ι ℂ (Cn l)) (c' : Basis ι ℂ (Cn j))
        (u : Basis κ ℂ ((m.q (logBranch A t)).fil (p+1)))
        (u' : Basis κ ℂ ((m'.q (logBranch A' w)).fil (p+1))),
        (LinearMap.toMatrix (splitBasis (c.map (X.columnEquiv hδ hδρ ht)) u)
          (splitBasis (c'.map (X'.columnEquiv hδ' hδρ' hw)) u') (stepEquiv hc.1 p).toLinearMap).det =
          (LinearMap.toMatrix c c' T.toLinearMap).det *
          (LinearMap.toMatrix u u' (stepEquiv hc.1 (p+1)).toLinearMap).det := by
  intro ht₀ hw₀ hc
  obtain ⟨T,hT⟩ := X.exists_gradeChange X' hδ hδρ hδ' hδρ' ht hw he
  refine ⟨T, hT, ?_⟩
  intro ι κ _ _ _ _ c c' u u'
  rw [det_step, grade_matrix hc.1 hc.2 (X.columnEquiv hδ hδρ ht)
    (X'.columnEquiv hδ' hδρ' hw) T hT]

#print axioms columnEquiv_apply
#print axioms exists_det_step
end BoxMarking.QuotColumns
end SelectedFrame.Restriction
end Positive.Active
end
