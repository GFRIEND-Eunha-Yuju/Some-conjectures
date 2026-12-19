import HiggsPluckerFrame

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

namespace Higgs.Plucker
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B Q : Flag M} {m : ℕ}
variable {b : Basis (Fin m) ℂ V} {a : System.Index B m}

private theorem pivot_ne (ha : graphCoordinate b B Q a ≠ 0) (p : ↥(jumps B)) :
    minor b (graphFrame B Q p.val) (a p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mp ha p (Finset.mem_univ _)
end Higgs.Plucker

/-! ### The filtration over the actual analytic local ring

A row of germs is in a filtration step if its representatives take values in
that step on some neighbourhood. This condition does not mention a pivot or a
frame. We exhibit a split basis over `HolOs` and compute its determinant germs.
In particular a change of generators acts on all the minors by the determinant
of a single matrix, even when that matrix is singular at the centre.
-/
namespace Higgs.Plucker.PeriodData
variable {X : Type} [TopologicalSpace X] [Plots X] {x y : X} {m n : ℕ}

/-- Forgetting holomorphy preserves the ring operations. This allows determinant
calculations on representatives without ever choosing representatives that
commute strictly with the ring operations. -/
private def toScalarGerm (y : X) : HolOs y →+* (𝓝 y).Germ ℂ where
  toFun a := a.rep
  map_zero' := by
    have h := rep_holGerm (x := y) (f := fun _ ↦ (0 : ℂ)) regAt_const
    rw [holGerm_const, map_zero] at h
    exact (Germ.coe_eq.mpr h).trans Germ.coe_zero
  map_one' := by
    have h := rep_holGerm (x := y) (f := fun _ ↦ (1 : ℂ)) regAt_const
    rw [holGerm_const, map_one] at h
    exact (Germ.coe_eq.mpr h).trans Germ.coe_one
  map_add' a b := by
    have h := rep_holGerm (a.holAt_rep.add b.holAt_rep)
    rw [holGerm_add a.holAt_rep b.holAt_rep, a.holGerm_rep, b.holGerm_rep] at h
    exact (Germ.coe_eq.mpr h).trans (Germ.coe_add _ _)
  map_mul' a b := by
    have h := rep_holGerm (a.holAt_rep.mul b.holAt_rep)
    rw [holGerm_mul a.holAt_rep b.holAt_rep, a.holGerm_rep, b.holGerm_rep] at h
    exact (Germ.coe_eq.mpr h).trans (Germ.coe_mul _ _)

private theorem rep_det (A : Matrix (Fin n) (Fin n) (HolOs y)) :
    A.det.rep =ᶠ[𝓝 y] fun z ↦ (Matrix.of fun i j ↦ (A i j).rep z).det := by
  let M : Matrix (Fin n) (Fin n) (X → ℂ) := Matrix.of fun i j ↦ (A i j).rep
  have he : M.det = fun z ↦ (Matrix.of fun i j ↦ (A i j).rep z).det := by
    funext z
    exact (Pi.evalRingHom (fun _ : X ↦ ℂ) z).map_det M
  rw [← he]
  apply Germ.coe_eq.mp
  change toScalarGerm y A.det = Germ.coeRingHom (𝓝 y) M.det
  rw [RingHom.map_det,RingHom.map_det]
  rfl

private theorem rep_dot (v w : Fin n → HolOs y) :
    (∑ i, v i * w i).rep =ᶠ[𝓝 y] fun z ↦ ∑ i, (v i).rep z * (w i).rep z := by
  apply Germ.coe_eq.mp
  have he : (fun z ↦ ∑ i, (v i).rep z * (w i).rep z) = ∑ i, (v i).rep * (w i).rep := by
    ext z
    rw [Finset.sum_apply]
    rfl
  rw [he]
  change toScalarGerm y (∑ i, v i * w i) = Germ.coeRingHom (𝓝 y) (∑ i, (v i).rep * (w i).rep)
  simp only [map_sum,map_mul]
  rfl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B : Flag M} {G : Type} [Group G] [MulAction G (Flag M)]
    {period : X → Quotient (MulAction.orbitRel G (Flag M))}
    (D : PeriodData period x B) (b : Basis (Fin m) ℂ V)

/-- The stalk of the marked filtration, in fixed ambient coordinates. Its
membership condition is local, not merely a condition on the central value. -/
def stepGerms (y : X) (p : ℤ) : Submodule (HolOs y) (Fin m → HolOs y) where
  carrier := {v | ∀ᶠ z in 𝓝 y, b.equivFun.symm (fun k ↦ (v k).rep z) ∈ (D.flag z).fil p}
  zero_mem' := by
    have h : (0 : HolOs y).rep =ᶠ[𝓝 y] (0 : X → ℂ) :=
      Germ.coe_eq.mp ((map_zero (toScalarGerm y)).trans Germ.coe_zero.symm)
    filter_upwards [h] with z hz
    change b.equivFun.symm (fun _ ↦ (0 : HolOs y).rep z) ∈ _
    rw [hz]
    change b.equivFun.symm 0 ∈ _
    rw [map_zero]
    exact ((D.flag z).fil p).zero_mem
  add_mem' := by
    intro v w hv hw
    have ha : ∀ᶠ z in 𝓝 y, ∀ i, (v i + w i).rep z = (v i).rep z + (w i).rep z :=
      eventually_all.mpr fun i ↦ Germ.coe_eq.mp ((map_add (toScalarGerm y) (v i) (w i)).trans
        (Germ.coe_add _ _).symm)
    filter_upwards [hv,hw,ha] with z h₁ h₂ h
    change b.equivFun.symm (fun k ↦ (v k + w k).rep z) ∈ _
    rw [funext h,show (fun k ↦ (v k).rep z + (w k).rep z) =
      (fun k ↦ (v k).rep z) + (fun k ↦ (w k).rep z) from rfl,map_add]
    exact ((D.flag z).fil p).add_mem h₁ h₂
  smul_mem' := by
    intro a v hv
    have ha : ∀ᶠ z in 𝓝 y, ∀ i, (a * v i).rep z = a.rep z * (v i).rep z :=
      eventually_all.mpr fun i ↦ Germ.coe_eq.mp ((map_mul (toScalarGerm y) a (v i)).trans
        (Germ.coe_mul _ _).symm)
    filter_upwards [hv,ha] with z hz h
    change b.equivFun.symm (fun k ↦ (a * v k).rep z) ∈ _
    rw [funext h,show (fun k ↦ a.rep z * (v k).rep z) = a.rep z • (fun k ↦ (v k).rep z)
      from rfl,map_smul]
    exact ((D.flag z).fil p).smul_mem _ hz

/-- The filtration inclusions are inclusions of submodules of one free stalk. -/
theorem stepGerms_antitone (y : X) : Antitone (D.stepGerms b y) := by
  intro p q hpq v hv
  exact Filter.Eventually.mono hv fun z hz ↦ (D.flag z).pos.anti hpq hz

/-- The matrix of normalized rows over the holomorphic local ring. -/
def stepGermMatrix (y : X) (p : ℤ) (u : Fin (stepRank B p) → Fin m) :
    Matrix (Fin (stepRank B p)) (Fin m) (HolOs y) :=
  Matrix.of fun i k ↦ holGerm y (fun z ↦ b.coord k (stepFrame b B (D.flag z) p u i))

variable {D b} {p : ℤ} {u : Fin (stepRank B p) → Fin m}
    (hy : y ∈ D.W) (hp : p ∈ M.steps) (hu : minor b (D.frame y p) u ≠ 0)

include hy hp hu in
theorem stepGermMatrix_rep : ∀ᶠ z in 𝓝 y, ∀ i k,
    (D.stepGermMatrix b y p u i k).rep z = b.coord k (stepFrame b B (D.flag z) p u i) := by
  apply eventually_all.mpr
  intro i
  exact eventually_all.mpr fun k ↦ rep_holGerm
    ((hol_stepFrame_entry (D.hood y hy) hp hu i (b.coord k)).comp (D.hol y hy))

include hy hp hu in
theorem stepGermMatrix_pivot : (D.stepGermMatrix b y p u).submatrix id u = 1 := by
  ext i j
  have he : holGerm y (fun z ↦ b.coord (u j) (stepFrame b B (D.flag z) p u i)) =
      holGerm y (fun _ ↦ if i = j then (1 : ℂ) else 0) := by
    apply holGerm_congr
    filter_upwards [D.opened.eventually_mem hy,
      ((hol_graph_minor (D.hood y hy) hp b u).comp (D.hol y hy)).continuousAt.eventually_ne hu]
      with z hz hn
    exact (stepFrame_basis (D.hood z hz) hn).choose_spec.2 i j
  rw [Matrix.submatrix_apply,id_eq,Matrix.one_apply]
  exact he.trans (by rw [holGerm_const]; split <;> simp)

include hy hp hu in
theorem stepGermMatrix_mem (i : Fin (stepRank B p)) :
    D.stepGermMatrix b y p u i ∈ D.stepGerms b y p := by
  change ∀ᶠ z in 𝓝 y, b.equivFun.symm (fun k ↦ (D.stepGermMatrix b y p u i k).rep z) ∈ _
  filter_upwards [D.opened.eventually_mem hy, stepGermMatrix_rep hy hp hu,
    ((hol_graph_minor (D.hood y hy) hp b u).comp (D.hol y hy)).continuousAt.eventually_ne hu]
    with z hz hr hn
  obtain ⟨e,he,_⟩ := stepFrame_basis (D.hood z hz) hn
  rw [funext (hr i),← he]
  exact (show b.equivFun.symm (b.equivFun (e i : V)) ∈ (D.flag z).fil p by
    rw [LinearEquiv.symm_apply_apply]; exact (e i).property)

/-- Fixed covectors on the pivot columns are dual to the moving basis. -/
private theorem step_sum {Q : Flag M} (hq : Q ∈ B.hood)
    (hn : minor b (graphFrame B Q p) u ≠ 0) {w : V} (hw : w ∈ Q.fil p) :
    ∑ i, b.coord (u i) w • stepFrame b B Q p u i = w := by
  obtain ⟨e,he,hδ⟩ := stepFrame_basis hq hn
  let L : V →ₗ[ℂ] V := ∑ i, (b.coord (u i)).smulRight (stepFrame b B Q p u i)
  have hL : L.comp (Q.fil p).subtype = (Q.fil p).subtype := by
    apply e.ext
    intro i
    change L (e i : V) = (e i : V)
    rw [he]
    simp [L,LinearMap.sum_apply,hδ,ite_smul]
  have h := (show L w = w from LinearMap.congr_fun hL ⟨w,hw⟩)
  simpa only [L,LinearMap.sum_apply,LinearMap.smulRight_apply] using h

include hy hp hu in
/-- Reconstruction holds in the stalk, even for a row vanishing at the centre.
The coefficients are exactly its pivot entries. -/
theorem stepGermMatrix_expand {v : Fin m → HolOs y} (hv : v ∈ D.stepGerms b y p) :
    (D.stepGermMatrix b y p u).vecMulLinear (v ∘ u) = v := by
  ext k
  change (∑ i, v (u i) * D.stepGermMatrix b y p u i k) = v k
  apply HolOs.ext_rep
  refine (rep_dot (v ∘ u) (fun i ↦ D.stepGermMatrix b y p u i k)).trans ?_
  change ∀ᶠ z in 𝓝 y, b.equivFun.symm (fun l ↦ (v l).rep z) ∈ (D.flag z).fil p at hv
  filter_upwards [hv,D.opened.eventually_mem hy,stepGermMatrix_rep hy hp hu,
    ((hol_graph_minor (D.hood y hy) hp b u).comp (D.hol y hy)).continuousAt.eventually_ne hu]
    with z hz hW hr hn
  have he := congrArg (b.coord k) (step_sum (D.hood z hW) hn hz)
  simpa only [Function.comp_apply,hr,map_sum,map_smul,smul_eq_mul,Basis.coord_equivFun_symm] using he

include hy hp hu in
/-- A split free presentation, with inverse given by the pivot projection. -/
theorem exists_stepGermBasis :
    ∃ e : Basis (Fin (stepRank B p)) (HolOs y) (D.stepGerms b y p),
      (∀ i, (e i).val = D.stepGermMatrix b y p u i) ∧
      ∀ v : D.stepGerms b y p, ∀ i, e.coord i v = v.val (u i) := by
  let A := D.stepGermMatrix b y p u
  have ht (v : Fin (stepRank B p) → HolOs y) : A.vecMulLinear v ∈ D.stepGerms b y p := by
    rw [Matrix.vecMulLinear_apply,Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (stepGermMatrix_mem hy hp hu i)
  let f := A.vecMulLinear.codRestrict (D.stepGerms b y p) ht
  let r : D.stepGerms b y p → Fin (stepRank B p) → HolOs y := fun v ↦ v.val ∘ u
  have hl : Function.LeftInverse r f := by
    intro v
    change (Matrix.vecMul v (A.submatrix id u)) = v
    rw [show A.submatrix id u = 1 from stepGermMatrix_pivot hy hp hu,Matrix.vecMul_one]
  have hr : Function.RightInverse r f := fun v ↦
    Subtype.ext (stepGermMatrix_expand hy hp hu v.property)
  let l : (Fin (stepRank B p) → HolOs y) ≃ₗ[HolOs y] D.stepGerms b y p :=
    { f with invFun := r, left_inv := hl, right_inv := hr }
  let e := (Pi.basisFun (HolOs y) (Fin (stepRank B p))).map l
  refine ⟨e,?_,?_⟩
  · intro i
    rw [show e i = l (Pi.single i 1) by simp only [e, Basis.map_apply,Pi.basisFun_apply]]
    exact Matrix.single_one_vecMul i A
  · intro v i
    change ((Pi.basisFun (HolOs y) (Fin (stepRank B p))).repr (l.symm v)) i = _
    exact Pi.basisFun_repr _ _ (l.symm v) i

include hy hp hu in
/-- The determinant is computed over the ring of germs, not pointwise up to
an unknown invertible function. -/
theorem stepGermMatrix_det (j : Fin (stepRank B p) → Fin m) :
    ((D.stepGermMatrix b y p u).submatrix id j).det = holGerm y
      (fun z ↦ minor b (D.frame z p) j / minor b (D.frame z p) u) := by
  have hh (k) := (hol_graph_minor (D.hood y hy) hp b k).comp (D.hol y hy)
  apply HolOs.ext_rep
  refine (rep_det _).trans (EventuallyEq.trans ?_ (rep_holGerm ((hh j).div (hh u) hu)).symm)
  filter_upwards [stepGermMatrix_rep hy hp hu,(hh u).continuousAt.eventually_ne hu]
    with z hr hn
  simp only [Matrix.submatrix_apply,id_eq,hr,Function.comp_apply]
  exact stepFrame_eval hn j

include hy hp hu in
/-- A matrix of arbitrary section germs factors through the canonical
normalized matrix. Neither independence nor fibre generation is assumed. -/
theorem stepGermMatrix_factor (R : Matrix (Fin n) (Fin m) (HolOs y))
    (hR : ∀ i, R i ∈ D.stepGerms b y p) :
    R = R.submatrix id u * D.stepGermMatrix b y p u := by
  ext i k
  exact (congrFun (stepGermMatrix_expand hy hp hu (hR i)) k).symm

include hy hp hu in
/-- All ordered minors of the same-size matrix of sections have a common
factor, including across its rank-drop locus. -/
theorem stepGermMatrix_det_of_mem (R : Matrix (Fin (stepRank B p)) (Fin m) (HolOs y))
    (hR : ∀ i, R i ∈ D.stepGerms b y p) (j : Fin (stepRank B p) → Fin m) :
    (R.submatrix id j).det = (R.submatrix id u).det * holGerm y
      (fun z ↦ minor b (D.frame z p) j / minor b (D.frame z p) u) := by
  have he := congrArg (fun A : Matrix (Fin (stepRank B p)) (Fin m) (HolOs y) ↦ A.submatrix id j)
    (stepGermMatrix_factor hy hp hu R hR)
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id] at he
  rw [he,Matrix.det_mul,stepGermMatrix_det hy hp hu]

private theorem prod_holGerm {ι : Type} [Fintype ι] (f : ι → X → ℂ)
    (hf : ∀ i, HolAt (f i) y) :
    (∏ i, holGerm y (f i)) = holGerm y (fun z ↦ ∏ i, f i z) := by
  have inj : Function.Injective (toScalarGerm y) := fun _ _ h ↦ HolOs.ext_rep (Germ.coe_eq.mp h)
  apply inj
  rw [map_prod]
  calc
    _ = ∏ i, Germ.coeRingHom (𝓝 y) (f i) :=
      Finset.prod_congr rfl fun i _ ↦ Germ.coe_eq.mpr (rep_holGerm (hf i))
    _ = Germ.coeRingHom (𝓝 y) (∏ i, f i) := (map_prod _ _ _).symm
    _ = _ := by
      apply Germ.coe_eq.mpr
      have h : (∏ i, f i) = fun z ↦ ∏ i, f i z := by funext z; rw [Finset.prod_apply]
      rw [h]
      exact (rep_holGerm (RegAt.prod fun i _ ↦ hf i)).symm

/-- Plücker products of rows over the holomorphic local ring. -/
def germProduct (R : ∀ p : ↥(jumps B), Matrix (Fin (stepRank B p.val)) (Fin m) (HolOs y))
    (j : System.Index B m) : HolOs y := ∏ p, ((R p).submatrix id (j p)).det

variable {a : System.Index B m} (ha : D.coordinate b y a ≠ 0)

include hy ha in
/-- One scalar germ controls all jump products; this is a homogeneous equality
and remains valid if the common scalar is not a unit. -/
theorem germProduct_of_mem
    (R : ∀ p : ↥(jumps B), Matrix (Fin (stepRank B p.val)) (Fin m) (HolOs y))
    (hR : ∀ p i, R p i ∈ D.stepGerms b y p.val) (j : System.Index B m) :
    germProduct R j = germProduct R a *
      holGerm y (fun z ↦ D.coordinate b z j / D.coordinate b z a) := by
  let f (p : ↥(jumps B)) (z : X) := minor b (D.frame z p.val) (j p) / minor b (D.frame z p.val) (a p)
  have hf (p) : HolAt (f p) y := by
    have hm (k) := (hol_graph_minor (D.hood y hy) (jumpStep p).property b k).comp (D.hol y hy)
    exact (hm _).div (hm _) (pivot_ne ha p)
  have he : (fun z ↦ D.coordinate b z j / D.coordinate b z a) = fun z ↦ ∏ p, f p z := by
    funext z
    unfold coordinate graphCoordinate
    rw [← Finset.prod_div_distrib]
    rfl
  rw [he, ← prod_holGerm f hf]
  unfold germProduct
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦
    stepGermMatrix_det_of_mem hy (jumpStep p).property (pivot_ne ha p) (R p) (hR p) (j p)

include hy ha in
/-- For the canonical basis the factor is exactly one. -/
theorem germProduct_stepGermMatrix (j : System.Index B m) :
    germProduct (B := B) (fun p ↦ D.stepGermMatrix b y p.val (a p)) j =
      holGerm y (fun z ↦ D.coordinate b z j / D.coordinate b z a) := by
  let R (p : ↥(jumps B)) := D.stepGermMatrix b y p.val (a p)
  have hR (p : ↥(jumps B)) (i) : R p i ∈ D.stepGerms b y p.val :=
    stepGermMatrix_mem hy (jumpStep p).property (pivot_ne ha p) i
  have hone : germProduct (B := B) R a = 1 := by
    apply Finset.prod_eq_one
    intro p _
    change ((D.stepGermMatrix b y p.val (a p)).submatrix id (a p)).det = 1
    rw [stepGermMatrix_pivot (p := p.val) hy (jumpStep p).property (pivot_ne ha p), Matrix.det_one]
  exact (germProduct_of_mem hy ha R hR j).trans (by rw [hone,one_mul])

end Higgs.Plucker.PeriodData

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)
open Higgs.Plucker.PeriodData

/-- One neighbourhood of the selected point carries a split basis of the
actual analytic filtration at every recorded step. The jump products are
determinants in the local rings. Evaluating *these* germs gives a period test,
without a comparison of values or an algebraic line as input. -/
theorem exists_local_plucker_stalks (x : P.O.ratPt) {m : ℕ} (b : Basis (Fin m) ℂ V) :
    ∃ (B : Flag M) (D : PeriodData F.period x B) (a : StepPivots B m) (U : Set P.O.ratPt),
      let t := fun y j ↦ germProduct (B := B)
        (fun p ↦ D.stepGermMatrix b y p.val (a (jumpStep p))) j
      ChartHorizontal D.W D.flag ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ D.W ∧
      F.PeriodTest U (fun y j ↦ HolRing.value (t y j)) ∧
      ∀ y ∈ U,
        (∀ p : ↥M.steps, ∃ e : Basis (Fin (stepRank B p.val)) (HolOs y) (D.stepGerms b y p.val),
          (∀ i, (e i).val = D.stepGermMatrix b y p.val (a p) i) ∧
          ∀ v : D.stepGerms b y p.val, ∀ i, e.coord i v = v.val (a p i)) ∧
        D.coordinate b y (jumpPivots a) ≠ 0 ∧ t y (jumpPivots a) = 1 ∧
        ∀ j, t y j = holGerm y (fun z ↦ D.coordinate b z j / D.coordinate b z (jumpPivots a)) ∧
          HolAt (fun z ↦ HolRing.value (t z j)) y ∧
          HolRing.value (t y j) = D.coordinate b y j / D.coordinate b y (jumpPivots a) := by
  obtain ⟨u,rfl⟩ := F.B.onto x
  let i := F.B.obj u
  obtain ⟨D,hh,_⟩ := F.exists_horizontal_periodData_through (u := u) (F.mem i)
  obtain ⟨U,a,ho,hx,hs,ha⟩ := D.exists_step_chart b
  let A := jumpPivots a
  let t (y : P.O.ratPt) (j : System.Index (F.q i i) m) :=
    germProduct (B := F.q i i) (fun p ↦ D.stepGermMatrix b y p.val (a (jumpStep p))) j
  have hn (y) (hy : y ∈ U) : D.coordinate b y A ≠ 0 := by
    unfold coordinate graphCoordinate
    apply Finset.prod_ne_zero_iff.mpr
    exact fun p _ ↦ ha y hy (jumpStep p)
  have hg (y) (hy : y ∈ U) (j) : t y j = holGerm y (fun z ↦ D.coordinate b z j / D.coordinate b z A) :=
    germProduct_stepGermMatrix (hs hy) (hn y hy) j
  have hh' (y) (hy : y ∈ U) (j) := (D.hol_coordinate b (hs hy) j).div
    (D.hol_coordinate b (hs hy) A) (hn y hy)
  have hv (y) (hy : y ∈ U) (j) : HolRing.value (t y j) = D.coordinate b y j / D.coordinate b y A := by
    rw [hg y hy j,value_holGerm (hh' y hy j)]
  have hone (y) (hy : y ∈ U) : t y A = 1 := by
    rw [hg y hy A]
    have he : (fun z ↦ D.coordinate b z A / D.coordinate b z A) =ᶠ[𝓝 y] fun _ ↦ (1 : ℂ) :=
      (ho.eventually_mem hy).mono fun z hz ↦ div_self (hn z hz)
    rw [holGerm_congr he,holGerm_const,map_one]
  refine ⟨_,D,a,U,hh,ho,hx,hs,?_,?_⟩
  · intro Z hZ _ _ hpr
    apply Set.Subsingleton.countable
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    obtain ⟨c,_,he⟩ := hpr y hy z hz
    have hc1 := he A
    change HolRing.value (t y A) = c * HolRing.value (t z A) at hc1
    rw [hone y (hZ hy),hone z (hZ hz),map_one,map_one,mul_one] at hc1
    subst c
    apply D.period_eq_of_projectively_equal (hs (hZ hy)) (hs (hZ hz))
      (div_ne_zero (hn y (hZ hy)) (hn z (hZ hz)))
    intro j
    have hj : HolRing.value (t y j) = 1 * HolRing.value (t z j) := he j
    rw [hv y (hZ hy),hv z (hZ hz),one_mul] at hj
    rw [div_mul_eq_mul_div,eq_div_iff (hn z (hZ hz)),mul_comm (D.coordinate b y A)]
    exact (div_eq_div_iff (hn y (hZ hy)) (hn z (hZ hz))).mp hj
  · intro y hy
    refine ⟨fun p ↦ exists_stepGermBasis (hs hy) p.property (ha y hy p),hn y hy,hone y hy,
      fun j ↦ ⟨hg y hy j,?_,hv y hy j⟩⟩
    exact (hh' y hy j).congr ((ho.eventually_mem hy).mono fun z hz ↦ (hv z hz j).symm)

end SelectedFrame

namespace Higgs.Plucker
open PeriodData
set_option maxRecDepth 4096
variable {U T : SchFT ℂ} {n m : ℕ} {x : U.ratPt}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B : Flag M} {G : Type} [Group G] [MulAction G (Flag M)]
    {period : U.ratPt → Quotient (MulAction.orbitRel G (Flag M))}
    {D : PeriodData period x B} {b : Basis (Fin m) ℂ V}
    (j : U ⟶ T) (y : U.ratPt)

/-- Analytify an algebraic scalar at the marked point and pull back along the
actual map. This is a homomorphism of stalks, not evaluation in the residue field. -/
def markedScalar : T.X.Os (j.pt y).val.support →+* HolOs y :=
  (HolOs.pull j.pt (j.regAt_pt y)).toRingHom.comp
    ((T.π.anHolMap (Sp.pt (RingHom.id ℂ))).stalk (j.pt y))

theorem value_markedScalar (r : T.X.Os (j.pt y).val.support) :
    HolRing.value (markedScalar j y r) = (j.pt y).val.evalOs r :=
  ((HolOs.pull j.pt (j.regAt_pt y)).value_apply _).trans (T.π.value_anHolMap (j.pt y) r)

theorem markedScalar_reg {s : T.X.Raw} (hs : T.X.RegAt (j.pt y).val.support s) :
    markedScalar j y (s (j.pt y).val.support) = holGerm y (fun z ↦ (j.pt z).val.eval s) := by
  change HolOs.pull j.pt (j.regAt_pt y)
    ((T.π.anHolMap (Sp.pt (RingHom.id ℂ))).rawMap s (j.pt y)) = _
  rw [T.π.anHolMap_apply hs, HolOs.pull_holGerm _ _ (Scheme.Hom.regAt_eval hs)]
  rfl

namespace Block
variable (A : Block T.X n m)
    (e : Basis (Fin n) (T.X.Os (j.pt y).val.support) (A.N (j.pt y).val.support))

/-- The marked matrix comes from actual algebraic column morphisms. -/
def germRows : Matrix (Fin n) (Fin m) (HolOs y) :=
  Matrix.of fun i k ↦ markedScalar j y
    (e.repr (ModSh.lineCoeff (A.col k) (j.pt y).val.support) i)

omit [FiniteDimensional ℂ V] in
theorem germRows_value (b : Basis (Fin m) ℂ V) (i : Fin n) :
    b.equivFun.symm (fun k ↦ HolRing.value (A.germRows j y e i k)) =
      A.rows b (j.pt y).val e i := by
  simp only [rows, germRows, Matrix.of_apply, value_markedScalar]

/-- The same unit works for every ordered minor, even at a base point. -/
theorem germRows_det : ∃ d : HolOs y, IsUnit d ∧ ∀ a,
    markedScalar j y (A.detSection a (j.pt y).val.support) =
      d * ((A.germRows j y e).submatrix id a).det := by
  refine ⟨_, (A.rank.isUnit_volume_basis e).map (markedScalar j y), ?_⟩
  intro a
  rw [detSection, A.rank.volume_basis e, map_mul, Basis.det_apply, RingHom.map_det]
  rfl

end Block

/-- Over an integral target a nonzero *stalk element* of the line has dense
nonzero evaluations on the open chart. Its residue at the centre may be zero. -/
theorem dense_eval_of_stalk_ne [IsIntegral T.X] [IsOpenImmersion j.hom]
    {L : T.X.Line} {s : T.X.Raw} (hs : L.Reg s) (hn : s (j.pt y).val.support ≠ 0) :
    Dense {z : U.ratPt | (j.pt z).val.eval s ≠ 0} := by
  let t := (j.pt y).val.support
  obtain ⟨u,hu⟩ := L⁻¹.exists_frame' t
  have h := (hs t).mul hu
  rw [mul_inv_cancel] at h
  have hr : T.X.RegAt t (s * u.val) := h.scheme
  have hne : (s * u.val) t ≠ 0 :=
    mul_ne_zero hn (u.isUnit.map (Pi.evalRingHom _ t)).ne_zero
  let f := algebraMap (T.X.Os t) (FractionRing (T.X.Os t))
  let z := (T.X.ptOs t).map f
  have hz : z.support ⤳ t := by
    simpa only [Scheme.pt.support_ptOs] using (T.X.ptOs t).specializes_support_map f
  have hw : z.support ∈ T.X.unitOpen (s * u.val) := by
    have hreg := (show ∀ᶠ w in 𝓝 z.support, T.X.RegAt w (s * u.val) from
      hr.eventually.filter_mono hz).self_of_nhds
    rw [hreg.mem_unitOpen, ← z.eval_ne_zero_iff]
    unfold z
    rw [Scheme.pt.eval_map_of_reg _ _ _ (by rwa [Scheme.pt.support_ptOs]), Scheme.pt.eval_ptOs]
    exact (map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr hne
  have ho := (T.X.unitOpen (s * u.val)).isOpen
  have hd := T.π.dense_anSupport_open (Sp.pt (RingHom.id ℂ)) ho (ho.dense ⟨_,hw⟩)
  refine (hd.preimage (j.isOpenEmbedding_pt _).isOpenMap).mono ?_
  intro w hw'
  have hunit : IsUnit ((s * u.val) (j.pt w).val.support) :=
    (Scheme.mem_unitOpen.mp hw').self_of_nhds
  change IsUnit (s (j.pt w).val.support * u.val (j.pt w).val.support) at hunit
  exact ((j.pt w).val.eval_ne_zero_iff _).mpr (isUnit_of_mul_isUnit_left hunit)

namespace System
variable (A : System T.X B m)

/-- At the chosen point it is enough to test membership of rows, in one
algebraic stalk basis per jump, in the actual moving filtration. -/
def GermIncidence (D : PeriodData period x B) (b : Basis (Fin m) ℂ V) : Prop :=
  ∀ p, ∃ e : Basis (Fin (stepRank B p.val)) (T.X.Os (j.pt y).val.support)
      ((A.block p).N (j.pt y).val.support),
    ∀ i, (A.block p).germRows j y e i ∈ D.stepGerms b y p.val

/-- The condition is intrinsic: checking one basis is equivalent to checking
all algebraic linear readouts of the columns. -/
theorem germIncidence_iff (D : PeriodData period x B) (b : Basis (Fin m) ℂ V) :
    A.GermIncidence j y D b ↔
      ∀ p, ∀ ℓ : ((A.block p).N (j.pt y).val.support) →ₗ[T.X.Os (j.pt y).val.support]
          T.X.Os (j.pt y).val.support,
        (fun k ↦ markedScalar j y (ℓ (ModSh.lineCoeff ((A.block p).col k)
          (j.pt y).val.support))) ∈ D.stepGerms b y p.val := by
  constructor
  · intro h p ℓ
    obtain ⟨e,he⟩ := h p
    let W := D.stepGerms b y p.val
    have hm : ∑ i, markedScalar j y (ℓ (e i)) • (A.block p).germRows j y e i ∈ W :=
      W.sum_mem fun i _ ↦ W.smul_mem _ (he i)
    convert hm using 1
    funext k
    let v := ModSh.lineCoeff ((A.block p).col k) (j.pt y).val.support
    have hl := congrArg ℓ (e.sum_repr v)
    rw [map_sum] at hl
    rw [Finset.sum_apply]
    change markedScalar j y (ℓ v) = ∑ i, markedScalar j y (ℓ (e i)) *
      markedScalar j y (e.repr v i)
    rw [← hl, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, map_mul, mul_comm]
  · intro h p
    obtain ⟨e⟩ := (A.block p).rank.exists_os_basis (j.pt y).val.support
    exact ⟨e, fun i ↦ h p (e.coord i)⟩

variable {j y A}

/-- The identity is in the local ring and does not divide by an algebraic
minor. It continues to hold when all the residues are zero. -/
theorem GermIncidence.sectionAt (h : A.GermIncidence j y D b) (hy : y ∈ D.W)
    {a : Index B m} (ha : D.coordinate b y a ≠ 0) (k : Index B m) :
    markedScalar j y (A.sectionAt k (j.pt y).val.support) =
      markedScalar j y (A.sectionAt a (j.pt y).val.support) *
        holGerm y (fun z ↦ D.coordinate b z k / D.coordinate b z a) := by
  choose e he using h
  let R := fun p ↦ (A.block p).germRows j y (e p)
  choose d _ hd using fun p ↦ (A.block p).germRows_det j y (e p)
  have hf (l : Index B m) : markedScalar j y (A.sectionAt l (j.pt y).val.support) =
      (∏ p, d p) * germProduct (B := B) R l := by
    rw [System.sectionAt, Finset.prod_apply, map_prod, germProduct, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ hd p (l p)
  rw [hf k, hf a, germProduct_of_mem hy ha R he k, mul_assoc]

/-- One comparison of stalks gives a common neighbourhood of equality of all
actual evaluations. Scalar evaluations of a line need not be holomorphic, so
we trivialize the line before taking germs and cancel the same unit afterwards. -/
theorem GermIncidence.eventually_eval (h : A.GermIncidence j y D b) (hy : y ∈ D.W)
    {a : Index B m} (ha : D.coordinate b y a ≠ 0) :
    ∀ᶠ z in 𝓝 y, ∀ k, (j.pt z).val.eval (A.sectionAt k) =
      (j.pt z).val.eval (A.sectionAt a) * (D.coordinate b z k / D.coordinate b z a) := by
  obtain ⟨u,hu⟩ := A.line⁻¹.exists_frame' (j.pt y).val.support
  let s (k) := A.sectionAt k * u.val
  have hr (k) : T.X.RegAt (j.pt y).val.support (s k) := by
    have h' := (A.reg k _).mul hu
    rw [mul_inv_cancel] at h'
    exact h'.scheme
  have hh (k) : HolAt (fun z ↦ (j.pt z).val.eval (s k)) y :=
    (Scheme.Hom.regAt_eval (hr k)).comp (j.regAt_pt y)
  apply eventually_all.mpr
  intro k
  have hd := (D.hol_coordinate b hy k).div (D.hol_coordinate b hy a) ha
  have he : holGerm y (fun z ↦ (j.pt z).val.eval (s k)) = holGerm y
      (fun z ↦ (j.pt z).val.eval (s a) * (D.coordinate b z k / D.coordinate b z a)) := by
    rw [holGerm_mul (hh a) hd, ← markedScalar_reg j y (hr k), ← markedScalar_reg j y (hr a)]
    simp only [s, Pi.mul_apply, map_mul, h.sectionAt hy ha k]
    rw [mul_right_comm]
  filter_upwards [(holGerm_eq_iff (hh k) ((hh a).mul hd)).mp he] with z hz
  simp only [s, map_mul] at hz
  exact mul_right_cancel₀ (u.isUnit.map (j.pt z).val.eval).ne_zero
    (hz.trans (mul_right_comm _ _ _))

/-- From a single incidence of germs and a single nonzero algebraic stalk
minor product to simultaneous dense generation and the flag kernel tests.
Neither pointwise generation at the centre nor a dense test set is required. -/
theorem GermIncidence.dense_ker [IsIntegral T.X] [IsOpenImmersion j.hom]
    (h : A.GermIncidence j y D b) (hy : y ∈ D.W)
    (hn : ∃ k, A.sectionAt k (j.pt y).val.support ≠ 0) :
    ∀ᶠ z in 𝓝 y, ∃ᶠ w in 𝓝 z, ∀ p,
      ((A.block p).specialize b (j.pt w).val).ker ≤ ((D.flag w).fil p.val).dualAnnihilator := by
  obtain ⟨a,ha⟩ := D.exists_ne b hy
  obtain ⟨k,hk⟩ := hn
  have hd := dense_eval_of_stalk_ne j y (A.reg k) hk
  have hf := h.eventually_eval hy ha
  have hg := (D.hol_coordinate b hy a).continuousAt.eventually_ne ha
  filter_upwards [hf.eventually_nhds, hg.eventually_nhds,
    (D.opened.eventually_mem hy).eventually_nhds]
    with z hz hz' hz''
  refine ((mem_closure_iff_frequently.mp (hd z)).and_eventually (hz.and (hz'.and hz''))).mono ?_
  rintro w ⟨hw,he,ha',hw'⟩
  change (j.pt w).val.eval (A.sectionAt k) ≠ 0 at hw
  rw [he k] at hw
  apply (A.eval_graph_iff_ker_le b (j.pt w).val (D.hood w hw')).mp
  refine ⟨_, div_ne_zero (mul_ne_zero_iff.mp hw).1 ha', fun l ↦ ?_⟩
  change _ = _ * D.coordinate b w l
  rw [he l, div_mul_eq_mul_div, mul_div_assoc]

end System
end Higgs.Plucker

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)
open Higgs.Plucker.PeriodData

/-- First choose the lift, actual stalk bases and unit pivot without any
algebraic system. For *every* later system with incident rows at this single
stalk, the evaluations on a common open neighbourhood are the pivot scalar
multiplied by the values of the normalized analytic determinants. -/
theorem exists_local_plucker_comparison (x : P.O.ratPt) {m : ℕ} (b : Basis (Fin m) ℂ V) :
    ∃ (B : Flag M) (D : PeriodData F.period x B) (a : StepPivots B m) (U : Set P.O.ratPt),
      let t := fun y k ↦ germProduct (B := B)
        (fun p ↦ D.stepGermMatrix b y p.val (a (jumpStep p))) k
      ChartHorizontal D.W D.flag ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ D.W ∧
      F.PeriodTest U (fun y k ↦ HolRing.value (t y k)) ∧
      (∀ y ∈ U, t y (jumpPivots a) = 1) ∧
      ∀ (T : SchFT ℂ) (j : P.O ⟶ T) (A : System T.X B m), A.GermIncidence j x D b →
        ∃ W : Set P.O.ratPt, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
          F.PeriodTest W (fun y k ↦ (j.pt y).val.eval (A.sectionAt k)) ∧
          ∀ y ∈ W, ∀ k, (j.pt y).val.eval (A.sectionAt k) =
            (j.pt y).val.eval (A.sectionAt (jumpPivots a)) * HolRing.value (t y k) := by
  obtain ⟨B,D,a,U,hh,ho,hx,hs,ht,hf⟩ := F.exists_local_plucker_stalks x b
  let t (y : P.O.ratPt) (k : System.Index B m) := germProduct (B := B)
    (fun p ↦ D.stepGermMatrix b y p.val (a (jumpStep p))) k
  refine ⟨B,D,a,U,hh,ho,hx,hs,ht,fun y hy ↦ (hf y hy).2.2.1,?_⟩
  intro T j A h
  have he := h.eventually_eval D.mem (hf x hx).2.1
  obtain ⟨W,hW,hopen,hw⟩ := mem_nhds_iff.mp ((ho.eventually_mem hx).and he)
  let s (y : P.O.ratPt) := (j.pt y).val.eval (A.sectionAt (jumpPivots a))
  have ev (y) (hy : y ∈ W) (k) : (j.pt y).val.eval (A.sectionAt k) =
      s y * HolRing.value (t y k) :=
    ((hW hy).2 k).trans (congrArg (s y * ·) ((hf y (hW hy).1).2.2.2 k).2.2.symm)
  refine ⟨W,hopen,hw,fun _ hy ↦ (hW hy).1,?_,ev⟩
  intro C hC hc hn hp
  have hne (y) (hy : y ∈ C) : s y ≠ 0 := by
    obtain ⟨k,hk⟩ := hn y hy
    change (j.pt y).val.eval (A.sectionAt k) ≠ 0 at hk
    rw [ev y (hC hy) k] at hk
    exact (mul_ne_zero_iff.mp hk).1
  refine ht C (fun _ hy ↦ (hW (hC hy)).1) hc (fun y hy ↦ ⟨jumpPivots a, ?_⟩) ?_
  · change HolRing.value (t y (jumpPivots a)) ≠ 0
    have hone : t y (jumpPivots a) = 1 := (hf y (hW (hC hy)).1).2.2.1
    rw [hone, map_one]
    exact one_ne_zero
  · intro y hy z hz
    obtain ⟨c,hc',he'⟩ := hp y hy z hz
    refine ⟨c * s z / s y, div_ne_zero (mul_ne_zero hc' (hne z hz)) (hne y hy), fun k ↦ ?_⟩
    have hk : (j.pt y).val.eval (A.sectionAt k) = c * (j.pt z).val.eval (A.sectionAt k) := he' k
    rw [ev y (hC hy) k, ev z (hC hz) k, ← mul_assoc] at hk
    change HolRing.value (t y k) = c * s z / s y * HolRing.value (t z k)
    rw [div_mul_eq_mul_div, eq_div_iff (hne y hy), mul_comm _ (s y)]
    exact hk

end SelectedFrame

namespace Higgs.Plucker
open PeriodData
set_option maxRecDepth 4096
variable {U T : SchFT ℂ} {n m : ℕ} {x : U.ratPt}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B : Flag M} {G : Type} [Group G] [MulAction G (Flag M)]
    {period : U.ratPt → Quotient (MulAction.orbitRel G (Flag M))}
    {D : PeriodData period x B} {b : Basis (Fin m) ℂ V}
    (j : U ⟶ T) (y : U.ratPt)

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 480000

/-- Pull the algebraic structure sheaf first to analytic points and then along
this particular marking. Its stalk homomorphism is exactly `markedScalar`. -/
abbrev markedMap (j : U ⟶ T) :=
  (HolSheaf.map ⟨j.pt, j.continuous_pt _⟩ (fun z ↦ j.regAt_pt z)).comp
    (T.π.anHolMap (Sp.pt (RingHom.id ℂ)))

theorem markedMap_stalk : (markedMap j).stalk y = markedScalar j y := rfl

namespace Block
variable (A : Block T.X n m)

/-- The target of the columns on the analytic chart, with the same local
trivialization of the source line as in `detSection`. -/
abbrev markedStalk := ((markedMap j).pullMod A.N) y

instance markedStalkModule : Module (HolOs y) (A.markedStalk j y) :=
  inferInstanceAs (Module ((HolSheaf U.ratPt) y) (((markedMap j).pullMod A.N) y))

def markedColumn (k : Fin m) : A.markedStalk j y :=
  (markedMap j).unitMod A.N y (ModSh.lineCoeff (A.col k) (j.pt y).val.support)

variable (e : Basis (Fin n) (T.X.Os (j.pt y).val.support) (A.N (j.pt y).val.support))

def markedBasis : Basis (Fin n) (HolOs y) (A.markedStalk j y) :=
  ((markedMap j).isBC_unitMod A.N y).basis e

theorem markedBasis_coord (i : Fin n) (k : Fin m) :
    (A.markedBasis j y e).coord i (A.markedColumn j y k) = A.germRows j y e i k := by
  let c := ModSh.lineCoeff (A.col k) (j.pt y).val.support
  let f := (markedMap j).unitMod A.N y
  have he : f c = ∑ l, markedScalar j y (e.repr c l) • A.markedBasis j y e l := by
    conv_lhs => rw [← e.sum_repr c, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smulₛₗ, markedBasis, IsBC.basis_apply]; rfl
  change (A.markedBasis j y e).coord i (f c) = markedScalar j y (e.repr c i)
  rw [he, map_sum]
  simp only [map_smul, Basis.coord_apply, Basis.repr_self_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Block

section Readouts
variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    {W : Submodule R (Fin m → R)} {d : ℕ}

/-- The dual generators are the restrictions of ambient coordinates, not
coordinates chosen separately on the varying subspaces. -/
def restrictedProbe (W : Submodule R (Fin m → R)) (k : Fin m) : Dual R W :=
  (LinearMap.proj k).comp W.subtype

private theorem probe_rows_iff (c : Basis (Fin n) R N) (g : Fin m → N)
    (e : Basis (Fin d) R W) {u : Fin d → Fin m}
    (he : ∀ i, e.dualBasis i = restrictedProbe W (u i)) :
    (∀ i, (fun k ↦ c.coord i (g k)) ∈ W) ↔
      ∃! L : Dual R W →ₗ[R] N, ∀ k, L (restrictedProbe W k) = g k := by
  constructor
  · intro hr
    let r (i) : W := ⟨_,hr i⟩
    let f : Dual R W →ₗ[R] (Fin n → R) := LinearMap.pi fun i ↦ Dual.eval R W (r i)
    let L := c.equivFun.symm.toLinearMap.comp f
    have hL (k) : L (restrictedProbe W k) = g k := by
      apply c.equivFun.injective
      change c.equivFun (c.equivFun.symm (f _)) = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    refine ⟨L, hL, fun L' hL' ↦ e.dualBasis.ext fun i ↦ ?_⟩
    rw [he, hL', hL]
  · rintro ⟨L,hL,_⟩ i
    let := Module.Free.of_basis e
    let := Module.Finite.of_basis e
    obtain ⟨r,hr⟩ := (Module.evalEquiv R W).surjective ((c.coord i).comp L)
    suffices (fun k ↦ c.coord i (g k)) = r.val from this.symm ▸ r.property
    funext k
    rw [← hL]
    exact (congrArg (fun l : Dual R (Dual R W) ↦ l (restrictedProbe W k)) hr).symm

end Readouts

private theorem probe_det_iff {X Y : Type} {R : Type} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (d : Basis (Fin n) R X) (c : Basis (Fin n) R Y) (L : X →ₗ[R] Y)
    (R₀ : Matrix (Fin n) (Fin n) R)
    (h : ∀ i k, c.coord i (L (d k)) = R₀ i k) :
    Function.Injective L ↔ IsRegular R₀.det := by
  rw [isRegular_iff_mem_nonZeroDivisors, ← Matrix.nonsingular_iff_det_mem_nonZeroDivisors,
    ← Matrix.linearIndependent_col_iff]
  have he : R₀.col = c.equivFun.toLinearMap ∘ (L ∘ d) := by
    funext k i
    exact (h i k).symm
  rw [he]
  constructor
  · intro hi
    exact (d.linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hi)).map'
      c.equivFun.toLinearMap (LinearMap.ker_eq_bot.mpr c.equivFun.injective)
  intro hli v w hL
  have h' := LinearIndependent.of_comp c.equivFun.toLinearMap hli
  apply d.repr.injective
  apply h'
  change Finsupp.linearCombination R (L ∘ d) (d.repr v) =
    Finsupp.linearCombination R (L ∘ d) (d.repr w)
  rw [← L.map_finsupp_linearCombination, ← L.map_finsupp_linearCombination,
    d.linearCombination_repr, d.linearCombination_repr, hL]

namespace PeriodData
variable {y} {p : ℤ} {u : Fin (stepRank B p) → Fin m}

/-- The pivot readouts form a basis of the dual of the *actual* analytic
filtration stalk. In particular all ambient coordinate restrictions generate. -/
theorem exists_probeBasis (hy : y ∈ D.W) (hp : p ∈ M.steps) (hu : minor b (D.frame y p) u ≠ 0) :
    ∃ e : Basis (Fin (stepRank B p)) (HolOs y) (D.stepGerms b y p),
      ∀ i, e.dualBasis i = restrictedProbe (D.stepGerms b y p) (u i) := by
  obtain ⟨e,_,he⟩ := exists_stepGermBasis hy hp hu
  refine ⟨e, fun i ↦ ?_⟩
  apply LinearMap.ext
  intro v
  rw [Basis.dualBasis_apply]
  exact he v i

end PeriodData

namespace Block
variable {j y} {p : ℤ} {u : Fin (stepRank B p) → Fin m}
    (A : Block T.X n m)

/-- An intrinsic, unique factorization of the marked columns through the dual
of the moving filtration. This also works for a rank-deficient family. -/
theorem rows_iff_unique_comparison (hy : y ∈ D.W) (hp : p ∈ M.steps)
    (hu : minor b (D.frame y p) u ≠ 0)
    (e : Basis (Fin n) (T.X.Os (j.pt y).val.support) (A.N (j.pt y).val.support)) :
    (∀ i, A.germRows j y e i ∈ D.stepGerms b y p) ↔
      ∃! L : Dual (HolOs y) (D.stepGerms b y p) →ₗ[HolOs y] A.markedStalk j y,
        ∀ k, L (restrictedProbe (D.stepGerms b y p) k) = A.markedColumn j y k := by
  obtain ⟨d,hd⟩ := exists_probeBasis hy hp hu
  rw [← probe_rows_iff (A.markedBasis j y e) (A.markedColumn j y) d hd]
  simp only [markedBasis_coord]

/-- McCoy's determinant criterion on the analytic stalk. Even on a singular
chart it is regularity, not invertibility or a nonzero residue, that corresponds
to injectivity of the comparison. -/
theorem comparison_injective_iff (A : Block T.X (stepRank B p) m)
    (hy : y ∈ D.W) (hp : p ∈ M.steps) (hu : minor b (D.frame y p) u ≠ 0)
    {L : Dual (HolOs y) (D.stepGerms b y p) →ₗ[HolOs y] A.markedStalk j y}
    (hL : ∀ k, L (restrictedProbe (D.stepGerms b y p) k) = A.markedColumn j y k) :
    Function.Injective L ↔ IsRegular (markedScalar j y (A.detSection u (j.pt y).val.support)) := by
  obtain ⟨d,hd⟩ := exists_probeBasis hy hp hu
  obtain ⟨e⟩ := A.rank.exists_os_basis (j.pt y).val.support
  obtain ⟨q,hq,hdet⟩ := A.germRows_det j y e
  rw [hdet, probe_det_iff d.dualBasis (A.markedBasis j y e) L
    ((A.germRows j y e).submatrix id u) (fun i k ↦ by
      rw [hd, hL, markedBasis_coord]; rfl)]
  exact ⟨hq.isRegular.mul, IsRegular.of_mul_right⟩

end Block

/-- The marked germ of a nonzero algebraic stalk section is a non-zero-divisor
on an open chart of an integral variety. No irreducibility of the analytic
germ is used: density works simultaneously on all analytic branches. -/
theorem markedScalar_regular_iff [IsIntegral T.X] [IsOpenImmersion j.hom]
    {L : T.X.Line} {s : T.X.Raw} (hs : L.Reg s) :
    IsRegular (markedScalar j y (s (j.pt y).val.support)) ↔ s (j.pt y).val.support ≠ 0 := by
  constructor
  · intro h hn
    exact h.ne_zero (by rw [hn, map_zero])
  intro hn
  obtain ⟨u,hu⟩ := L⁻¹.exists_frame' (j.pt y).val.support
  have h := (hs _).mul hu
  rw [mul_inv_cancel] at h
  have hr : T.X.RegAt (j.pt y).val.support (s * u.val) := h.scheme
  let f := fun z : U.ratPt ↦ (j.pt z).val.eval (s * u.val)
  have hf : HolAt f y := (Scheme.Hom.regAt_eval hr).comp (j.regAt_pt y)
  have hd := dense_eval_of_stalk_ne j y hs hn
  suffices hreg : IsRegular (holGerm y f) by
    rw [show holGerm y f = _ from (markedScalar_reg j y hr).symm, Pi.mul_apply, map_mul] at hreg
    exact hreg.of_mul_left
  rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
  intro v hv
  have hz : holGerm y (fun _ ↦ (0 : ℂ)) = 0 := by rw [holGerm_const, map_zero]
  have he : ∀ᶠ z in 𝓝 y, v.rep z * f z = 0 := by
    apply (holGerm_eq_iff (v.holAt_rep.mul hf) regAt_const).mp
    rw [holGerm_mul v.holAt_rep hf, v.holGerm_rep, hv, hz]
  rw [← v.holGerm_rep, ← hz]
  apply (holGerm_eq_iff v.holAt_rep regAt_const).mpr
  filter_upwards [v.holAt_rep.eventually, he.eventually_nhds] with z hz' hzero
  refine tendsto_nhds_unique_of_frequently_eq hz'.continuousAt.tendsto tendsto_const_nhds ?_
  refine ((mem_closure_iff_frequently.mp (hd z)).and_eventually hzero).mono ?_
  rintro w ⟨hw,hw'⟩
  have hwf : f w ≠ 0 := by
    unfold f
    rw [map_mul]
    exact mul_ne_zero hw (u.isUnit.map (j.pt w).val.eval).ne_zero
  exact (mul_eq_zero.mp hw').resolve_right hwf

namespace System
variable (A : System T.X B m)

/-- A comparison of the actual marked sheaf stalks, before taking any minors
or passing to residue fields. The source is generated by ambient covectors. -/
def DualComparison (D : PeriodData period x B) (b : Basis (Fin m) ℂ V) : Prop :=
  ∀ p, ∃ L : Dual (HolOs y) (D.stepGerms b y p.val) →ₗ[HolOs y] (A.block p).markedStalk j y,
    Function.Injective L ∧ ∀ k, L (restrictedProbe (D.stepGerms b y p.val) k) =
      (A.block p).markedColumn j y k

variable {j y A}

/-- Any one pivot of the analytic flag then gives a regular determinant
product of the marked algebraic system. No smoothness is required here. -/
theorem DualComparison.regular (h : A.DualComparison j y D b) (hy : y ∈ D.W)
    {a : Index B m} (ha : D.coordinate b y a ≠ 0) :
    IsRegular (markedScalar j y (A.sectionAt a (j.pt y).val.support)) := by
  rw [sectionAt, Finset.prod_apply, map_prod, isRegular_iff_mem_nonZeroDivisors]
  refine (nonZeroDivisors (HolOs y)).prod_mem fun p _ ↦ ?_
  obtain ⟨L,hi,hL⟩ := h p
  have hu : minor b (D.frame y p.val) (a p) ≠ 0 :=
    pivot_ne ha p
  exact isRegular_iff_mem_nonZeroDivisors.mp
    (((A.block p).comparison_injective_iff hy (jumpStep p).property hu hL).mp hi)

theorem DualComparison.incidence (h : A.DualComparison j y D b) (hy : y ∈ D.W) :
    A.GermIncidence j y D b := by
  obtain ⟨a,ha⟩ := D.exists_ne b hy
  intro p
  obtain ⟨L,_,hL⟩ := h p
  obtain ⟨e⟩ := (A.block p).rank.exists_os_basis (j.pt y).val.support
  have hu : minor b (D.frame y p.val) (a p) ≠ 0 :=
    pivot_ne ha p
  refine ⟨e, ((A.block p).rows_iff_unique_comparison hy (jumpStep p).property hu e).mpr ?_⟩
  obtain ⟨d,hd⟩ := exists_probeBasis hy (jumpStep p).property hu
  refine ⟨L,hL,fun L' hL' ↦ d.dualBasis.ext fun i ↦ ?_⟩
  rw [hd,hL']
  exact (hL _).symm

/-- This direction does not even need the algebraic target to be integral. -/
theorem DualComparison.stalk_ne (h : A.DualComparison j y D b) (hy : y ∈ D.W)
    {a : Index B m} (ha : D.coordinate b y a ≠ 0) :
    A.sectionAt a (j.pt y).val.support ≠ 0 := by
  intro he
  exact (h.regular hy ha).ne_zero (by rw [he, map_zero])

/-- On an open chart of an integral target, the converse constructs all the
injective comparison maps from incidence and one nonzero stalk product. -/
theorem dualComparison_iff [IsIntegral T.X] [IsOpenImmersion j.hom] (hy : y ∈ D.W) :
    A.DualComparison j y D b ↔
      A.GermIncidence j y D b ∧ ∃ k, A.sectionAt k (j.pt y).val.support ≠ 0 := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := D.exists_ne b hy
    exact ⟨h.incidence hy, a, h.stalk_ne hy ha⟩
  rintro ⟨h,k,hk⟩ p
  obtain ⟨a,ha⟩ := D.exists_ne b hy
  have hr := (markedScalar_regular_iff j y (A.reg k)).mpr hk
  rw [h.sectionAt hy ha k] at hr
  have hp := hr.of_mul_left
  rw [sectionAt, Finset.prod_apply, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p)] at hp
  obtain ⟨e,he⟩ := h p
  have hu : minor b (D.frame y p.val) (a p) ≠ 0 :=
    pivot_ne ha p
  obtain ⟨L,hL,_⟩ := ((A.block p).rows_iff_unique_comparison hy (jumpStep p).property hu e).mp he
  exact ⟨L, ((A.block p).comparison_injective_iff hy (jumpStep p).property hu hL).mpr
    hp.of_mul_left, hL⟩

end System

/-! A one-sided relation test on a single stalk. -/
section ProbeRelations
variable {R X Y Z : Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

/-- Although the marked columns need not generate at the closed point, a
one-sided inclusion of relations suffices. The split probe map and the equal
ranks make the restriction of the column map to the splitting injective. Its
adjugate then clears a regular (not necessarily invertible) determinant. -/
private theorem factor_of_probe_relations (d : Basis (Fin n) R X) (c : Basis (Fin n) R Y)
    (C : Z →ₗ[R] X) (K : Z →ₗ[R] Y) (s : X →ₗ[R] Z) (hs : ∀ x, C (s x) = x)
    (h : LinearMap.ker K ≤ LinearMap.ker C) :
    Function.Injective (K.comp s) ∧ K = (K.comp s).comp C := by
  have hc {v w : Z} (hv : K v = K w) : C v = C w := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr (by rw [map_sub, hv, sub_self])))
  let L := K.comp s
  have hi : Function.Injective L := fun v w hv ↦ (hs v).symm.trans ((hc hv).trans (hs w))
  let P := LinearMap.toMatrix d c L
  have hr : IsRegular P.det := (probe_det_iff d c L P (fun i k ↦ by
    rw [Basis.coord_apply, show P i k = _ from LinearMap.toMatrix_apply d c L i k])).mp hi
  let J := Matrix.toLin c d P.adjugate
  have hj : L.comp J = P.det • LinearMap.id := by
    have eq := Matrix.toLin_mul c d c P P.adjugate
    rw [Matrix.mul_adjugate, map_smul, Matrix.toLin_one] at eq
    rw [show Matrix.toLin d c P = L from Matrix.toLin_toMatrix d c L] at eq
    exact eq.symm
  refine ⟨hi, LinearMap.ext fun v ↦ ?_⟩
  let w := J (K v)
  have hw : K (s w) = P.det • K v := DFunLike.congr_fun hj (K v)
  have hw' : w = P.det • C v := by
    have hh := hc (show K (s w) = K (P.det • v) by rw [map_smul, hw])
    rwa [hs, map_smul] at hh
  change K v = L (C v)
  have hcancel : P.det • K v = P.det • L (C v) := by
    rw [← hw, ← map_smul, ← hw']
    rfl
  apply c.equivFun.injective
  funext i
  apply hr.left
  have he := congrArg (c.coord i) hcancel
  rw [map_smul, map_smul] at he
  exact he

end ProbeRelations

/-- Linear combinations of restrictions of the fixed ambient coordinates. -/
def probeMap {R : Type} [CommRing R] (W : Submodule R (Fin m → R)) :
    (Fin m → R) →ₗ[R] Dual R W :=
  (Pi.basisFun R (Fin m)).constr R (restrictedProbe W)

/-- The projection onto the analytic dual has a right inverse supported on
one set of pivot indices. It is computed before the algebraic system is given. -/
theorem PeriodData.probeMap_split {p : ℤ} {y : U.ratPt} {u : Fin (stepRank B p) → Fin m}
    (hy : y ∈ D.W) (hp : p ∈ M.steps) (hu : minor b (D.frame y p) u ≠ 0) :
    ∃ s : Dual (HolOs y) (D.stepGerms b y p) →ₗ[HolOs y] (Fin m → HolOs y),
      (∀ v, probeMap (D.stepGerms b y p) (s v) = v) ∧
      ∀ i, s (restrictedProbe (D.stepGerms b y p) (u i)) = Pi.basisFun (HolOs y) (Fin m) (u i) := by
  obtain ⟨d,hd⟩ := exists_probeBasis hy hp hu
  let r := Pi.basisFun (HolOs y) (Fin m)
  let s := d.dualBasis.constr (HolOs y) (fun i ↦ r (u i))
  have hs (i) : s (d.dualBasis i) = r (u i) := Basis.constr_basis _ _ _ _
  have he : (probeMap (D.stepGerms b y p)).comp s = LinearMap.id := by
    apply d.dualBasis.ext
    intro i
    rw [LinearMap.comp_apply,hs, LinearMap.id_apply, hd]
    exact Basis.constr_basis _ _ _ _
  exact ⟨s,fun v ↦ DFunLike.congr_fun he v, fun i ↦ by rw [← hd,hs]⟩

/-- Linear combinations of the actual columns in the pulled-back sheaf. -/
def Block.markedMapColumns (A : Block T.X n m) :
    (Fin m → HolOs y) →ₗ[HolOs y] A.markedStalk j y :=
  (Pi.basisFun (HolOs y) (Fin m)).constr (HolOs y) (A.markedColumn j y)

namespace System
variable {j y} {A : System T.X B m}

/-- Test only that analytic relations on the marked algebraic columns vanish
on the varying flag. No rank test, chosen marked comparison, nonzero minor,
or incidence hypothesis in the reverse direction is needed. -/
theorem dualComparison_iff_ker_le (hy : y ∈ D.W) :
    A.DualComparison j y D b ↔ ∀ p,
      LinearMap.ker ((A.block p).markedMapColumns j y) ≤
        LinearMap.ker (probeMap (D.stepGerms b y p.val)) := by
  let r := Pi.basisFun (HolOs y) (Fin m)
  constructor
  · intro h p v hv
    obtain ⟨L,hi,hL⟩ := h p
    have he : L.comp (probeMap (D.stepGerms b y p.val)) = (A.block p).markedMapColumns j y := by
      apply r.ext
      intro k
      simp only [r, LinearMap.comp_apply, probeMap, Block.markedMapColumns, Basis.constr_basis, hL]
    apply LinearMap.mem_ker.mpr
    apply hi
    rw [map_zero, ← LinearMap.comp_apply, he]
    exact hv
  intro h p
  obtain ⟨a,ha⟩ := D.exists_ne b hy
  have hu : minor b (D.frame y p.val) (a p) ≠ 0 := pivot_ne ha p
  obtain ⟨d,_⟩ := exists_probeBasis (p := p.val) hy (jumpStep p).property hu
  obtain ⟨s,hs,_⟩ := probeMap_split (p := p.val) hy (jumpStep p).property hu
  obtain ⟨e⟩ := (A.block p).rank.exists_os_basis (j.pt y).val.support
  obtain ⟨hi,he⟩ := factor_of_probe_relations d.dualBasis ((A.block p).markedBasis j y e)
    _ _ s hs (h p)
  refine ⟨_,hi,fun k ↦ ?_⟩
  have he' := DFunLike.congr_fun he (r k)
  simp only [r, LinearMap.comp_apply, probeMap, Block.markedMapColumns, Basis.constr_basis] at he'
  exact he'.symm

end System

/-- Nonvanishing of a pulled-back scalar as a germ, not as a residue, is the
precise condition for finding a nonzero value in every neighbourhood. The
map need not be open and the target need not be integral. -/
theorem markedScalar_ne_iff_frequently {L : T.X.Line} {s : T.X.Raw} (hs : L.Reg s) :
    markedScalar j y (s (j.pt y).val.support) ≠ 0 ↔ ∃ᶠ z in 𝓝 y, (j.pt z).val.eval s ≠ 0 := by
  obtain ⟨u,hu⟩ := L⁻¹.exists_frame' (j.pt y).val.support
  have h := (hs _).mul hu
  rw [mul_inv_cancel] at h
  have hr : T.X.RegAt (j.pt y).val.support (s * u.val) := h.scheme
  let f := fun z : U.ratPt ↦ (j.pt z).val.eval (s * u.val)
  have hf : HolAt f y := (Scheme.Hom.regAt_eval hr).comp (j.regAt_pt y)
  have hz : holGerm y (fun _ ↦ (0 : ℂ)) = 0 := by rw [holGerm_const, map_zero]
  have he : markedScalar j y (s (j.pt y).val.support) = 0 ↔ holGerm y f = 0 := by
    rw [show holGerm y f = _ from (markedScalar_reg j y hr).symm, Pi.mul_apply, map_mul]
    exact ⟨fun h' ↦ by rw [h',zero_mul], fun h' ↦
      (u.isUnit.map ((markedScalar j y).comp (Pi.evalRingHom _ (j.pt y).val.support))).isRegular.right
        (h'.trans (zero_mul _).symm)⟩
  rw [Ne, he, ← hz, holGerm_eq_iff hf regAt_const, Filter.Frequently]
  apply not_congr
  refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
  simp only [f, map_mul, not_not]
  exact ⟨fun h' ↦ (mul_eq_zero.mp h').resolve_right (u.isUnit.map (j.pt z).val.eval).ne_zero,
    fun h' ↦ by rw [h',zero_mul]⟩

end Higgs.Plucker

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)
open Higgs.Plucker.PeriodData

/-- The choice of lift, neighbourhood, pivot and normalized analytic minors
precedes the choice of algebraic data. For any later system it suffices to
check a single direction of relations at the centre. This yields the actual
common scalar formula and nonvanishing arbitrarily near the centre, even
when *all* the algebraic minors vanish at the centre itself. -/
theorem exists_local_plucker_relations (x : P.O.ratPt) {m : ℕ} (b : Basis (Fin m) ℂ V) :
    ∃ (B : Flag M) (D : PeriodData F.period x B) (a : StepPivots B m) (U : Set P.O.ratPt),
      let t := fun y k ↦ germProduct (B := B)
        (fun p ↦ D.stepGermMatrix b y p.val (a (jumpStep p))) k
      ChartHorizontal D.W D.flag ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ D.W ∧
      F.PeriodTest U (fun y k ↦ HolRing.value (t y k)) ∧
      (∀ y ∈ U, t y (jumpPivots a) = 1) ∧
      ∀ (T : SchFT ℂ) (j : P.O ⟶ T) (A : System T.X B m),
        (∀ p, LinearMap.ker ((A.block p).markedMapColumns j x) ≤
          LinearMap.ker (probeMap (D.stepGerms b x p.val))) →
        ∃ W : Set P.O.ratPt, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
          F.PeriodTest W (fun y k ↦ (j.pt y).val.eval (A.sectionAt k)) ∧
          (∃ᶠ y in 𝓝 x, y ∈ W ∧ (j.pt y).val.eval (A.sectionAt (jumpPivots a)) ≠ 0) ∧
          ∀ y ∈ W, ∀ k, (j.pt y).val.eval (A.sectionAt k) =
            (j.pt y).val.eval (A.sectionAt (jumpPivots a)) * HolRing.value (t y k) := by
  obtain ⟨B,D,a,U,hh,ho,hx,hs,ht,h₁,he⟩ := F.exists_local_plucker_comparison x b
  refine ⟨B,D,a,U,hh,ho,hx,hs,ht,h₁,?_⟩
  intro T j A h
  have hc := (System.dualComparison_iff_ker_le (A := A) (b := b) (j := j) D.mem).mpr h
  obtain ⟨W,hW,hw,hw',hp,hf⟩ := he T j A (hc.incidence D.mem)
  refine ⟨W,hW,hw,hw',hp,?_,hf⟩
  obtain ⟨k,hk⟩ := D.exists_ne b D.mem
  have hn := (markedScalar_ne_iff_frequently j x (A.reg k)).mp (hc.regular D.mem hk).ne_zero
  refine (hn.and_eventually (hW.eventually_mem hw)).mono ?_
  rintro y ⟨hy,hy'⟩
  rw [hf y hy' k] at hy
  exact ⟨hy',(mul_ne_zero_iff.mp hy).1⟩

end SelectedFrame

/-! ### Descent of a normalized flag on the actual algebraic local ring

A fixed ambient marking need not be algebraic.  We isolate its obstruction
one exchange coordinate at a time.  A denominator is allowed to vanish at
the centre; we never divide by its residue.  The resulting algebraic rows
are local on the model, not sections on its compactification. -/

namespace Higgs.Plucker
set_option maxRecDepth 4096
variable {U T : SchFT ℂ} {n m : ℕ} {x : U.ratPt}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B : Flag M} {G : Type} [Group G] [MulAction G (Flag M)]
    {period : U.ratPt → Quotient (MulAction.orbitRel G (Flag M))}
    {D : PeriodData period x B} {b : Basis (Fin m) ℂ V}
    (j : U ⟶ T) (y : U.ratPt)

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 480000

/-- Faithful flatness at the specified point, with the last map induced by
this open immersion (rather than a freely chosen analytic coordinate). -/
theorem markedScalar_faithfullyFlat [Smooth T.π] [IsOpenImmersion j.hom] :
    (markedScalar j y).FaithfullyFlat := by
  have hf : ((T.π.anHolMap (Sp.pt (RingHom.id ℂ))).stalk (j.pt y)).FaithfullyFlat :=
    RingHom.FaithfullyFlat.stableUnderComposition _ _ (T.π.faithfullyFlat_anOs (j.pt y))
      (RingHom.FaithfullyFlat.of_bijective (T.π.bijective_anHol (j.pt y)))
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _ hf
    (RingHom.FaithfullyFlat.of_bijective (j.holIsoAt_pt y).bijective_pull)

section LocalDescent
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

/-- A quotient specified without a meromorphic fraction field for the target. -/
def HasLocalQuotient (s : S) : Prop :=
  ∃ d r : R, IsRegular (f d) ∧ f r = f d * s

/-- A holomorphic quotient of algebraic germs descends even at a common zero.
This uses contraction of the principal ideal, not division by a unit. -/
theorem hasLocalQuotient_iff (hf : f.FaithfullyFlat) (s : S) :
    HasLocalQuotient f s ↔ ∃! r, f r = s := by
  constructor
  · rintro ⟨d,r,hd,hr⟩
    let : Algebra R S := f.toAlgebra
    let : Module.FaithfullyFlat R S := RingHom.faithfullyFlat_algebraMap_iff.mp hf
    have h : d ∣ r := by
      rw [← Ideal.mem_span_singleton, ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S)
        (Ideal.span {d}), Ideal.mem_comap, Ideal.map_span, Set.image_singleton,
        Ideal.mem_span_singleton]
      exact ⟨s,hr⟩
    obtain ⟨a,ha⟩ := h
    have he : f a = s := hd.left (by change f d * f a = f d * s; rw [← map_mul, ← ha, hr])
    exact ⟨a,he,fun z hz ↦ hf.injective (hz.trans he.symm)⟩
  · rintro ⟨a,ha,_⟩
    exact ⟨1,a,by rw [map_one]; exact isRegular_one, by rw [map_one,one_mul,ha]⟩

/-- If an algebraic row matrix factors through a normalized analytic one,
Cramer's rule supplies the denominators. No inverse minor is used. -/
private theorem quotient_of_rows (P : Matrix (Fin n) (Fin n) R)
    (K : Matrix (Fin n) (Fin m) R) (H : Matrix (Fin n) (Fin m) S)
    (hd : IsRegular (P.map f).det) (he : K.map f = P.map f * H) (i : Fin n) (k : Fin m) :
    HasLocalQuotient f (H i k) := by
  refine ⟨P.det,(P.adjugate * K) i k, by rwa [RingHom.map_det],?_⟩
  have ht : (P.adjugate * K).map f = f P.det • H := by
    rw [Matrix.map_mul, he, ← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.adjugate_mul,
      RingHom.map_det, RingHom.mapMatrix_apply]
    have h : (P.det • (1 : Matrix (Fin n) (Fin n) R)).map f =
        (P.map f).det • (1 : Matrix (Fin n) (Fin n) S) := by
      rw [← RingHom.mapMatrix_apply f P, ← RingHom.map_det]
      ext l j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
        Matrix.one_apply, apply_ite f, map_one, map_zero]
    rw [h, Matrix.smul_mul, Matrix.one_mul]
  exact congrArg (fun A ↦ A i k) ht

end LocalDescent

open PeriodData

/-- Only exchange entries are tested. Each denominator can be different,
and may vanish at the point of the chart. -/
def ExchangeQuotients (D : PeriodData period x B) (b : Basis (Fin m) ℂ V)
    (a : System.Index B m) : Prop :=
  ∀ (p : ↥(jumps B)) i k,
    HasLocalQuotient (markedScalar j y) (D.stepGermMatrix b y p.val (a p) i k)

variable {j y} {a : System.Index B m}

/-- Necessity for the actual algebraic column morphisms: in a stalk basis,
Cramer's rule uses the pivot minor as denominator. This implication needs
neither smoothness nor an open immersion, and allows a base point. -/
theorem System.DualComparison.quotients {A : System T.X B m}
    (h : A.DualComparison j y D b) (hy : y ∈ D.W)
    (ha : ∀ p : ↥(jumps B), minor b (D.frame y p.val) (a p) ≠ 0) :
    ExchangeQuotients j y D b a := by
  intro p
  obtain ⟨e,hrows⟩ := h.incidence hy p
  let K : Matrix (Fin (stepRank B p.val)) (Fin m) (T.X.Os (j.pt y).val.support) :=
    Matrix.of fun i k ↦ e.repr (ModSh.lineCoeff ((A.block p).col k) (j.pt y).val.support) i
  obtain ⟨L,hi,hL⟩ := h p
  have hr := ((A.block p).comparison_injective_iff hy (jumpStep p).property (ha p) hL).mp hi
  obtain ⟨d,_,he⟩ := (A.block p).germRows_det j y e
  rw [he] at hr
  exact quotient_of_rows (markedScalar j y) (K.submatrix id (a p)) K _ hr.of_mul_right
    (stepGermMatrix_factor hy (jumpStep p).property (ha p) _ hrows)

/-- Pivot and incidence equations over an arbitrary commutative ring.
Rows at the larger index are combinations of the earlier rows, with
coefficients read off on the earlier pivots. -/
def IsSplitFlag {R : Type} [CommRing R] (a : System.Index B m)
    (N : ∀ p : ↥(jumps B), Matrix (Fin (stepRank B p.val)) (Fin m) R) : Prop :=
  (∀ p, (N p).submatrix id (a p) = 1) ∧
    ∀ p q, p.val ≤ q.val → N q = (N q).submatrix id (a p) * N p

/-- Descent gives a *unique* algebraic normalized flag, including all
incidence equations, not independent matrices of unrelated ranks. -/
theorem ExchangeQuotients.unique_flag [Smooth T.π] [IsOpenImmersion j.hom]
    (h : ExchangeQuotients j y D b a) (hy : y ∈ D.W)
    (ha : ∀ p : ↥(jumps B), minor b (D.frame y p.val) (a p) ≠ 0) :
    ∃! N : ∀ p : ↥(jumps B), Matrix (Fin (stepRank B p.val)) (Fin m)
        (T.X.Os (j.pt y).val.support),
      IsSplitFlag a N ∧ ∀ p, (N p).map (markedScalar j y) = D.stepGermMatrix b y p.val (a p) := by
  let f := markedScalar j y
  have hf := markedScalar_faithfullyFlat j y
  choose v hv using fun p i k ↦ ((hasLocalQuotient_iff f hf _).mp (h p i k)).exists
  let N := fun p ↦ Matrix.of (v p)
  have he (p) : (N p).map f = D.stepGermMatrix b y p.val (a p) := Matrix.ext (hv p)
  refine ⟨N,⟨⟨?_,?_⟩,he⟩,?_⟩
  · intro p
    apply Matrix.map_injective (show Function.Injective f from hf.injective)
    change ((N p).submatrix id (a p)).map f = (1 : Matrix _ _ _).map f
    rw [← Matrix.submatrix_map,he,Matrix.map_one _ (map_zero f) (map_one f)]
    exact stepGermMatrix_pivot hy (jumpStep p).property (ha p)
  · intro p q hpq
    apply Matrix.map_injective (show Function.Injective f from hf.injective)
    change (N q).map f = ((N q).submatrix id (a p) * N p).map f
    rw [Matrix.map_mul, ← Matrix.submatrix_map, he, he]
    exact stepGermMatrix_factor hy (jumpStep p).property (ha p) _ fun i ↦
      D.stepGerms_antitone b y hpq (stepGermMatrix_mem hy (jumpStep q).property (ha q) i)
  · intro N' hN'
    exact funext fun p ↦ Matrix.map_injective hf.injective ((hN'.2 p).trans (he p).symm)

section SplitRows

omit [FiniteDimensional ℂ V]

namespace IsSplitFlag
variable {R : Type} [CommRing R]
    {N : ∀ p : ↥(jumps B), Matrix (Fin (stepRank B p.val)) (Fin m) R}

/-- The equations define a filtration of submodules in a single ambient module. -/
theorem antitone (h : IsSplitFlag a N) :
    Antitone (fun p ↦ LinearMap.range (N p).vecMulLinear) := by
  intro p q hpq v hv
  obtain ⟨w,rfl⟩ := hv
  refine ⟨Matrix.vecMul w ((N q).submatrix id (a p)),?_⟩
  rw [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, ← h.2 p q hpq, Matrix.vecMulLinear_apply]

/-- At every point the rows are a basis and pivot restriction is the inverse.
This works over a ring and not just over the field of fractions. -/
theorem exists_basis (h : IsSplitFlag a N) (p : ↥(jumps B)) :
    ∃ e : Basis (Fin (stepRank B p.val)) R (LinearMap.range (N p).vecMulLinear),
      (∀ i, (e i).val = N p i) ∧ ∀ v i, e.coord i v = v.val (a p i) := by
  let f := (N p).vecMulLinear.rangeRestrict
  let r : LinearMap.range (N p).vecMulLinear → Fin (stepRank B p.val) → R :=
    fun v ↦ v.val ∘ a p
  have hl : Function.LeftInverse r f := by
    intro v
    change Matrix.vecMul v ((N p).submatrix id (a p)) = v
    rw [h.1 p,Matrix.vecMul_one]
  have hr : Function.RightInverse r f := by
    rintro ⟨_,w,rfl⟩
    exact congrArg f (hl w)
  let l : (Fin (stepRank B p.val) → R) ≃ₗ[R] LinearMap.range (N p).vecMulLinear :=
    { f with invFun := r, left_inv := hl, right_inv := hr }
  let e := (Pi.basisFun R (Fin (stepRank B p.val))).map l
  refine ⟨e,?_,?_⟩
  · intro i
    rw [show e i = l (Pi.single i 1) by simp only [e, Basis.map_apply, Pi.basisFun_apply]]
    exact Matrix.single_one_vecMul i (N p)
  · intro v i
    exact Pi.basisFun_repr _ _ (l.symm v) i

end IsSplitFlag

section Spread
variable {X : Scheme.{0}} {t : X}

private theorem raw_ext {A C : ∀ z : X, Matrix (Fin n) (Fin m) (X.Os z)}
    (h : ∀ i k, ∀ᶠ z in 𝓝 t, A z i k = C z i k) : ∀ᶠ z in 𝓝 t, A z = C z := by
  have hh : ∀ᶠ z in 𝓝 t, ∀ i k, A z i k = C z i k :=
    eventually_all.mpr fun i ↦ eventually_all.mpr (h i)
  exact hh.mono fun _ hz ↦ Matrix.ext hz

private theorem raw_sum_reg {ι : Type} (s : Finset ι) (v : ι → X.Raw)
    (h : ∀ i, X.RegAt t (v i)) : X.RegAt t (∑ i ∈ s, v i) := by
  exact (X.regAtSubring t).sum_mem fun i _ ↦ h i

/-- Evaluate the raw entries in the local ring, before taking any residue. -/
def rawRowsAt (v : ∀ p : ↥(jumps B), Fin (stepRank B p.val) → Fin m → X.Raw) (z : X)
    (p : ↥(jumps B)) : Matrix (Fin (stepRank B p.val)) (Fin m) (X.Os z) :=
  Matrix.of fun i k ↦ v p i k z

/-- A finite collection of stalk equations extends on one Zariski neighbourhood.
There is no regularity assertion about the representatives outside it. -/
theorem IsSplitFlag.spread {v : ∀ p : ↥(jumps B), Fin (stepRank B p.val) → Fin m → X.Raw}
    (h : IsSplitFlag a (rawRowsAt (B := B) v t)) (hv : ∀ p i k, X.RegAt t (v p i k)) :
    ∃ W : Set X, IsOpen W ∧ t ∈ W ∧ ∀ z ∈ W,
      (∀ p i k, X.RegAt z (v p i k)) ∧ IsSplitFlag a (rawRowsAt (B := B) v z) := by
  have hr : ∀ᶠ z in 𝓝 t, ∀ p i k, X.RegAt z (v p i k) :=
    eventually_all.mpr fun p ↦ eventually_all.mpr fun i ↦
      eventually_all.mpr fun k ↦ (hv p i k).eventually
  have hpiv : ∀ᶠ z in 𝓝 t, ∀ p, (rawRowsAt (B := B) v z p).submatrix id (a p) = 1 := by
    refine eventually_all.mpr fun p ↦ ?_
    apply raw_ext
    intro i k
    simp only [Matrix.submatrix_apply, id_eq, rawRowsAt, Matrix.of_apply, Matrix.one_apply]
    have he := congrArg (fun L ↦ L i k) (h.1 p)
    simp only [Matrix.submatrix_apply,id_eq,rawRowsAt,Matrix.of_apply,Matrix.one_apply] at he
    by_cases hik : i = k
    · simp only [ite_eq_left hik] at he ⊢
      exact (hv _ _ _).eventuallyEq (X.regAt_one t) he
    · simp only [ite_eq_right hik] at he ⊢
      exact (hv _ _ _).eventuallyEq (X.regAt_zero t) he
  have hinc : ∀ᶠ z in 𝓝 t, ∀ p q, p.val ≤ q.val → rawRowsAt (B := B) v z q =
      (rawRowsAt (B := B) v z q).submatrix id (a p) * rawRowsAt (B := B) v z p := by
    refine eventually_all.mpr fun p ↦ eventually_all.mpr fun q ↦ ?_
    by_cases hpq : p.val ≤ q.val
    · simp only [hpq, true_implies]
      apply raw_ext
      intro i k
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, rawRowsAt, Matrix.of_apply, id_eq]
      have he := congrArg (fun L ↦ L i k) (h.2 p q hpq)
      simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq,rawRowsAt,Matrix.of_apply] at he
      have hs := raw_sum_reg Finset.univ (fun l ↦ v q i (a p l) * v p l k)
        (fun l ↦ (hv q i _).mul (hv p l k))
      have hu := (hv q i k).eventuallyEq hs (by rw [Finset.sum_apply]; exact he)
      simpa only [Finset.sum_apply,Pi.mul_apply] using hu
    · exact Eventually.of_forall fun _ he ↦ (hpq he).elim
  obtain ⟨W,hw,ho,ht⟩ := mem_nhds_iff.mp (hr.and (hpiv.and hinc))
  exact ⟨W,ho,ht,fun _ hz ↦ hw hz⟩

end Spread

end SplitRows

section LocalMinors
variable {X : Scheme.{0}} {t : X}
    (v : ∀ p : ↥(jumps B), Fin (stepRank B p.val) → Fin m → X.Raw)

/-- Product of genuine determinants in the raw ring. Its domain of regularity
will be the common open set, not all of the scheme. -/
def rawPlucker (k : System.Index B m) : X.Raw :=
  ∏ p, (Matrix.of fun i l ↦ v p i (k p l)).det

omit [FiniteDimensional ℂ V] in
/-- Evaluate determinants over the given ring, e.g. in a local ring or a residue field. -/
theorem map_rawPlucker {R : Type} [CommRing R] (g : X.Raw →+* R) (k : System.Index B m) :
    g (rawPlucker v k) = ∏ p, (Matrix.of fun i l ↦ g (v p i (k p l))).det := by
  rw [rawPlucker,map_prod]
  exact Finset.prod_congr rfl fun p _ ↦ g.map_det _

omit [FiniteDimensional ℂ V] in
theorem rawPlucker_reg (hv : ∀ p i k, X.RegAt t (v p i k)) (k : System.Index B m) :
    X.RegAt t (rawPlucker v k) := by
  let S := X.regAtSubring t
  apply S.prod_mem
  intro p _
  let K : Matrix (Fin (stepRank B p.val)) (Fin (stepRank B p.val)) S :=
    Matrix.of fun i l ↦ ⟨v p i (k p l), hv p i _⟩
  rw [show (Matrix.of fun i l ↦ v p i (k p l)).det = S.subtype K.det from
    (S.subtype.map_det K).symm]
  exact K.det.property

omit [FiniteDimensional ℂ V] in
theorem rawPlucker_pivot (h : IsSplitFlag a (rawRowsAt (B := B) v t)) :
    rawPlucker v a t = 1 := by
  change (Pi.evalRingHom X.Os t) (rawPlucker v a) = 1
  rw [map_rawPlucker]
  apply Finset.prod_eq_one
  intro p _
  change ((rawRowsAt (B := B) v t p).submatrix id (a p)).det = 1
  rw [h.1, Matrix.det_one]

omit [FiniteDimensional ℂ V] in
theorem eval_rawPlucker (z : X.pt ℂ) (b : Basis (Fin m) ℂ V) (k : System.Index B m) :
    z.eval (rawPlucker v k) = frameProduct b
      (fun p i ↦ b.equivFun.symm (fun l ↦ z.eval (v p i l))) k := by
  rw [map_rawPlucker]
  simp only [frameProduct, minor, Basis.coord_equivFun_symm]

end LocalMinors

/-- Testing the proper exchange ratios, rather than all ordered Plücker
coordinates or even all matrix entries, is enough. -/
theorem exchangeQuotients_iff (hy : y ∈ D.W) (ha : D.coordinate b y a ≠ 0) :
    ExchangeQuotients j y D b a ↔ ∀ s : Exchange a, HasLocalQuotient (markedScalar j y)
      (holGerm y (fun z ↦ D.coordinate b z s.index / D.coordinate b z a)) := by
  have he (s : Exchange a) : holGerm y (fun z ↦ D.coordinate b z s.index / D.coordinate b z a) =
      D.stepGermMatrix b y s.1.val (a s.1) s.2.1 s.2.2.val := by
    apply holGerm_congr
    filter_upwards [(D.hol_coordinate b hy a).continuousAt.eventually_ne ha] with z hz
    simp only [stepFrame, Basis.coord_equivFun_symm]
    exact exchange_ratio (fun p ↦ minor b (D.frame z p.val)) hz s
  constructor
  · intro h s
    rw [he]
    exact h _ _ _
  · intro h p i k
    by_cases hk : k ∈ Set.range (a p)
    · obtain ⟨l,rfl⟩ := hk
      unfold coordinate graphCoordinate at ha
      have hn : minor b (D.frame y p.val) (a p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp ha p (Finset.mem_univ _)
      have ht := congrArg (fun L ↦ L i l)
        (stepGermMatrix_pivot (p := p.val) hy (jumpStep p).property hn)
      simp only [Matrix.submatrix_apply,id_eq,Matrix.one_apply] at ht
      exact ⟨1,if i = l then 1 else 0,by rw [map_one]; exact isRegular_one, by
        rw [map_one,one_mul,apply_ite (markedScalar j y),map_zero,map_one]
        exact ht.symm⟩
    · let s : Exchange a := ⟨p,i,k,hk⟩
      have H := h s
      rw [he] at H
      exact H

/-- A single Zariski neighbourhood with a split algebraic flag and exact
analytic identification, as vector-valued functions on a neighbourhood
of the chosen point. In particular the interpolation is not just at one fibre. -/
def RegularFlagChart (j : U ⟶ T) (y : U.ratPt) (D : PeriodData period x B)
    (b : Basis (Fin m) ℂ V) (a : System.Index B m)
    (v : ∀ p : ↥(jumps B), Fin (stepRank B p.val) → Fin m → T.X.Raw) : Prop :=
  ∃ W : Set T.X, IsOpen W ∧ (j.pt y).val.support ∈ W ∧
    (∀ t ∈ W, (∀ p i k, T.X.RegAt t (v p i k)) ∧
      IsSplitFlag a (rawRowsAt (B := B) v t)) ∧
    ∀ᶠ z in 𝓝 y, (j.pt z).val.support ∈ W ∧
      ∀ p i, b.equivFun.symm (fun k ↦ (j.pt z).val.eval (v p i k)) =
        pivotFrame b a (D.flag z) p i

private theorem single_pivot_ne (ha : D.coordinate b y a ≠ 0) (p : ↥(jumps B)) :
    minor b (D.frame y p.val) (a p) ≠ 0 := by
  unfold coordinate graphCoordinate at ha
  exact Finset.prod_ne_zero_iff.mp ha p (Finset.mem_univ _)

/-- From entries in the local ring to *actual* regular rows, using only
finitely many representatives. No choice of an ambient bundle or system. -/
theorem ExchangeQuotients.exists_chart [Smooth T.π] [IsOpenImmersion j.hom]
    (h : ExchangeQuotients j y D b a) (hy : y ∈ D.W) (ha : D.coordinate b y a ≠ 0) :
    ∃ v, RegularFlagChart j y D b a v := by
  obtain ⟨N,⟨hs,he⟩,_⟩ := h.unique_flag hy (single_pivot_ne ha)
  choose v hv hN using fun p i k ↦ T.X.exists_regAt (N p i k)
  have hr : rawRowsAt (B := B) v (j.pt y).val.support = N := by
    funext p
    exact Matrix.ext (hN p)
  rw [← hr] at hs
  obtain ⟨W,ho,ht,hw⟩ := hs.spread hv
  refine ⟨v,W,ho,ht,hw,?_⟩
  have hc : Continuous (fun z : U.ratPt ↦ (j.pt z).val.support) :=
    Scheme.pt.continuous_support.comp (continuous_subtype_val.comp (j.continuous_pt _))
  refine (hc.continuousAt.eventually (ho.eventually_mem ht)).and ?_
  have hh : ∀ᶠ z in 𝓝 y, ∀ p i k, (j.pt z).val.eval (v p i k) =
      b.coord k (pivotFrame b a (D.flag z) p i) := by
    refine eventually_all.mpr fun p ↦ eventually_all.mpr fun i ↦ eventually_all.mpr fun k ↦ ?_
    apply (holGerm_eq_iff ((Scheme.Hom.regAt_eval (hv p i k)).comp (j.regAt_pt y))
      ((hol_stepFrame_entry (D.hood y hy) (jumpStep p).property (single_pivot_ne ha p) i
        (b.coord k)).comp (D.hol y hy))).mp
    have hk := markedScalar_reg j y (hv p i k)
    rw [hN] at hk
    exact hk.symm.trans (congrArg (fun L ↦ L i k) (he p))
  filter_upwards [hh] with z hz p i
  rw [funext (hz p i)]
  exact b.equivFun.symm_apply_apply _

/-- Conversely, the actual local evaluations recover the analytic germs.
No flatness hypothesis is needed in this direction. -/
theorem RegularFlagChart.quotients
    {v : ∀ p : ↥(jumps B), Fin (stepRank B p.val) → Fin m → T.X.Raw}
    (h : RegularFlagChart j y D b a v) : ExchangeQuotients j y D b a := by
  obtain ⟨W,_,ht,hw,he⟩ := h
  intro p i k
  refine ⟨1,v p i k (j.pt y).val.support,by rw [map_one]; exact isRegular_one,?_⟩
  rw [map_one,one_mul,markedScalar_reg j y ((hw _ ht).1 p i k)]
  apply holGerm_congr
  filter_upwards [he] with z hz
  have hk := congrArg (b.coord k) (hz.2 p i)
  rw [Basis.coord_equivFun_symm] at hk
  exact hk

/-- Exact local criterion in terms of the proper single exchanges. -/
theorem exists_regularFlagChart_iff [Smooth T.π] [IsOpenImmersion j.hom]
    (hy : y ∈ D.W) (ha : D.coordinate b y a ≠ 0) :
    (∃ v, RegularFlagChart j y D b a v) ↔ ∀ s : Exchange a, HasLocalQuotient (markedScalar j y)
      (holGerm y (fun z ↦ D.coordinate b z s.index / D.coordinate b z a)) := by
  rw [← exchangeQuotients_iff hy ha]
  exact ⟨fun ⟨_,h⟩ ↦ h.quotients, fun h ↦ h.exists_chart hy ha⟩

end Higgs.Plucker

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 480000

/-- The lift and the pivot are constructed *before* the model is specified.
Only the proper single exchanges need be quotients of algebraic germs. This
produces actual regular rows over one Zariski open and a period test for their
determinants on an analytic neighbourhood, not sections on the whole model. -/
theorem exists_local_regular_plucker (x : P.O.ratPt) {m : ℕ} (b : Basis (Fin m) ℂ V) :
    ∃ (B : Flag M) (D : PeriodData F.period x B) (a : System.Index B m),
      ChartHorizontal D.W D.flag ∧ D.coordinate b x a ≠ 0 ∧
      ∀ (T : SchFT ℂ) [Smooth T.π] (j : P.O ⟶ T) [IsOpenImmersion j.hom],
        (∀ s : Exchange a, HasLocalQuotient (markedScalar j x)
          (holGerm x (fun z ↦ D.coordinate b z s.index / D.coordinate b z a))) →
        ∃ (v : ∀ p : ↥(jumps B), Fin (stepRank B p.val) → Fin m → T.X.Raw)
          (W : Set T.X) (U : Set P.O.ratPt),
          IsOpen W ∧ (j.pt x).val.support ∈ W ∧
          (∀ t ∈ W, (∀ p i k, T.X.RegAt t (v p i k)) ∧
            IsSplitFlag a (rawRowsAt (B := B) v t) ∧
            (∀ k, T.X.RegAt t (rawPlucker v k)) ∧ rawPlucker v a t = 1) ∧
          IsOpen U ∧ x ∈ U ∧ U ⊆ D.W ∧
          F.PeriodTest U (fun y k ↦ (j.pt y).val.eval (rawPlucker (B := B) v k)) ∧
          ∀ y ∈ U, (j.pt y).val.support ∈ W ∧ D.coordinate b y a ≠ 0 ∧
            (∀ p : ↥(jumps B), ∃ e : Basis (Fin (stepRank B p.val)) ℂ ((D.flag y).fil p.val),
              ∀ i k, (j.pt y).val.eval (v p i k) = b.coord k (e i : V)) ∧
            ∀ k, (j.pt y).val.eval (rawPlucker v k) = D.coordinate b y k / D.coordinate b y a := by
  obtain ⟨B,D,a,O,hh,ho,hx,hs,hf⟩ := F.exists_local_pivotFrame x b
  refine ⟨B,D,a,hh,(hf x hx).1,?_⟩
  intro T _ j _ h
  obtain ⟨v,W,hw,ht,hr,he⟩ := (exists_regularFlagChart_iff D.mem (hf x hx).1).mpr h
  obtain ⟨U,hu,hop,hm⟩ := mem_nhds_iff.mp ((ho.eventually_mem hx).and he)
  have hsub : U ⊆ D.W := fun _ hy ↦ hs (hu hy).1
  have hn (y) (hy : y ∈ U) := (hf y (hu hy).1).1
  have ev (y) (hy : y ∈ U) (k) : (j.pt y).val.eval (rawPlucker v k) =
      D.coordinate b y k / D.coordinate b y a := by
    rw [eval_rawPlucker v _ b, funext (fun p ↦ funext ((hu hy).2.2 p))]
    exact ((hf y (hu hy).1).2.2 k).1
  refine ⟨v,W,U,hw,ht,?_,hop,hm,hsub,?_,?_⟩
  · intro t htw
    obtain ⟨hv,hflag⟩ := hr t htw
    exact ⟨hv,hflag,rawPlucker_reg v hv,rawPlucker_pivot v hflag⟩
  · intro C hc _ _ hp
    apply Set.Subsingleton.countable
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    obtain ⟨c,_,heq⟩ := hp y hy z hz
    have he' (k) : D.coordinate b y k / D.coordinate b y a =
        c * (D.coordinate b z k / D.coordinate b z a) :=
      (ev y (hc hy) k).symm.trans ((heq k).trans (congrArg (c * ·) (ev z (hc hz) k)))
    have hc' := he' a
    rw [div_self (hn y (hc hy)),div_self (hn z (hc hz)),mul_one] at hc'
    subst c
    apply D.period_eq_of_projectively_equal (hsub (hc hy)) (hsub (hc hz))
      (div_ne_zero (hn y (hc hy)) (hn z (hc hz)))
    intro k
    have hk := he' k
    rw [one_mul] at hk
    rw [div_mul_eq_mul_div,eq_div_iff (hn z (hc hz)),mul_comm (D.coordinate b y a)]
    exact (div_eq_div_iff (hn y (hc hy)) (hn z (hc hz))).mp hk
  · intro y hy
    refine ⟨(hu hy).2.1,hn y hy,?_,ev y hy⟩
    intro p
    obtain ⟨e,hb⟩ := (hf y (hu hy).1).2.1 p
    refine ⟨e,fun i k ↦ ?_⟩
    rw [hb,← (hu hy).2.2 p i,Basis.coord_equivFun_symm]

end SelectedFrame

end Positive.Active
end

#print axioms Positive.Active.Higgs.Plucker.markedScalar_faithfullyFlat
#print axioms Positive.Active.Higgs.Plucker.HasLocalQuotient
#print axioms Positive.Active.Higgs.Plucker.hasLocalQuotient_iff
#print axioms Positive.Active.Higgs.Plucker.ExchangeQuotients
#print axioms Positive.Active.Higgs.Plucker.System.DualComparison.quotients
#print axioms Positive.Active.Higgs.Plucker.IsSplitFlag
#print axioms Positive.Active.Higgs.Plucker.ExchangeQuotients.unique_flag
#print axioms Positive.Active.Higgs.Plucker.IsSplitFlag.antitone
#print axioms Positive.Active.Higgs.Plucker.IsSplitFlag.exists_basis
#print axioms Positive.Active.Higgs.Plucker.rawRowsAt
#print axioms Positive.Active.Higgs.Plucker.IsSplitFlag.spread
#print axioms Positive.Active.Higgs.Plucker.rawPlucker
#print axioms Positive.Active.Higgs.Plucker.map_rawPlucker
#print axioms Positive.Active.Higgs.Plucker.rawPlucker_reg
#print axioms Positive.Active.Higgs.Plucker.rawPlucker_pivot
#print axioms Positive.Active.Higgs.Plucker.eval_rawPlucker
#print axioms Positive.Active.Higgs.Plucker.exchangeQuotients_iff
#print axioms Positive.Active.Higgs.Plucker.RegularFlagChart
#print axioms Positive.Active.Higgs.Plucker.ExchangeQuotients.exists_chart
#print axioms Positive.Active.Higgs.Plucker.RegularFlagChart.quotients
#print axioms Positive.Active.Higgs.Plucker.exists_regularFlagChart_iff
#print axioms Positive.Active.SelectedFrame.exists_local_regular_plucker
#print axioms Positive.Active.Higgs.Plucker.markedMap
#print axioms Positive.Active.Higgs.Plucker.markedMap_stalk
#print axioms Positive.Active.Higgs.Plucker.Block.markedStalk
#print axioms Positive.Active.Higgs.Plucker.Block.markedStalkModule
#print axioms Positive.Active.Higgs.Plucker.Block.markedColumn
#print axioms Positive.Active.Higgs.Plucker.Block.markedBasis
#print axioms Positive.Active.Higgs.Plucker.Block.markedBasis_coord
#print axioms Positive.Active.Higgs.Plucker.restrictedProbe
#print axioms Positive.Active.Higgs.Plucker.PeriodData.exists_probeBasis
#print axioms Positive.Active.Higgs.Plucker.Block.rows_iff_unique_comparison
#print axioms Positive.Active.Higgs.Plucker.Block.comparison_injective_iff
#print axioms Positive.Active.Higgs.Plucker.markedScalar_regular_iff
#print axioms Positive.Active.Higgs.Plucker.System.DualComparison
#print axioms Positive.Active.Higgs.Plucker.System.DualComparison.regular
#print axioms Positive.Active.Higgs.Plucker.System.DualComparison.incidence
#print axioms Positive.Active.Higgs.Plucker.System.DualComparison.stalk_ne
#print axioms Positive.Active.Higgs.Plucker.System.dualComparison_iff
#print axioms Positive.Active.Higgs.Plucker.probeMap
#print axioms Positive.Active.Higgs.Plucker.PeriodData.probeMap_split
#print axioms Positive.Active.Higgs.Plucker.Block.markedMapColumns
#print axioms Positive.Active.Higgs.Plucker.System.dualComparison_iff_ker_le
#print axioms Positive.Active.Higgs.Plucker.markedScalar_ne_iff_frequently
#print axioms Positive.Active.SelectedFrame.exists_local_plucker_relations
#print axioms Positive.Active.Higgs.Plucker.markedScalar
#print axioms Positive.Active.Higgs.Plucker.value_markedScalar
#print axioms Positive.Active.Higgs.Plucker.markedScalar_reg
#print axioms Positive.Active.Higgs.Plucker.Block.germRows
#print axioms Positive.Active.Higgs.Plucker.Block.germRows_value
#print axioms Positive.Active.Higgs.Plucker.Block.germRows_det
#print axioms Positive.Active.Higgs.Plucker.dense_eval_of_stalk_ne
#print axioms Positive.Active.Higgs.Plucker.System.GermIncidence
#print axioms Positive.Active.Higgs.Plucker.System.germIncidence_iff
#print axioms Positive.Active.Higgs.Plucker.System.GermIncidence.sectionAt
#print axioms Positive.Active.Higgs.Plucker.System.GermIncidence.eventually_eval
#print axioms Positive.Active.Higgs.Plucker.System.GermIncidence.dense_ker
#print axioms Positive.Active.SelectedFrame.exists_local_plucker_comparison
#print axioms Positive.Active.Higgs.Plucker.PeriodData.stepGerms
#print axioms Positive.Active.Higgs.Plucker.PeriodData.stepGerms_antitone
#print axioms Positive.Active.Higgs.Plucker.PeriodData.stepGermMatrix
#print axioms Positive.Active.Higgs.Plucker.PeriodData.stepGermMatrix_rep
#print axioms Positive.Active.Higgs.Plucker.PeriodData.stepGermMatrix_pivot
#print axioms Positive.Active.Higgs.Plucker.PeriodData.stepGermMatrix_mem
#print axioms Positive.Active.Higgs.Plucker.PeriodData.stepGermMatrix_expand
#print axioms Positive.Active.Higgs.Plucker.PeriodData.exists_stepGermBasis
#print axioms Positive.Active.Higgs.Plucker.PeriodData.stepGermMatrix_det
#print axioms Positive.Active.Higgs.Plucker.PeriodData.stepGermMatrix_factor
#print axioms Positive.Active.Higgs.Plucker.PeriodData.stepGermMatrix_det_of_mem
#print axioms Positive.Active.Higgs.Plucker.PeriodData.germProduct
#print axioms Positive.Active.Higgs.Plucker.PeriodData.germProduct_of_mem
#print axioms Positive.Active.Higgs.Plucker.PeriodData.germProduct_stepGermMatrix
#print axioms Positive.Active.SelectedFrame.exists_local_plucker_stalks
