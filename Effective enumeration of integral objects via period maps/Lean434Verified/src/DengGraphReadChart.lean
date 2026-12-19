import DengGraphReadScalar
import DengFilteredCompare

/-! # Fixed coordinates on the graded readings of a sheet model

Lift central grades by graphs of filtration steps, and use `tensorBack` for
coordinates in the other direction. Only filtered representatives and fixed
linear probes are required to be holomorphic. Flat changes of marking carry
one local lift to every other chart through the point.
-/
noncomputable section
open Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active.Deng.GraphReadChart
open Higgs.Plucker HodgeAdapter TensorGrading PiTensorProduct GraphReadScalar

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M N : Model V} {B Q : Flag M} {R : Flag N} {k : ℤ}

/-- Graph representative of the sum of the central graded components. -/
def forward (B Q : Flag M) : Module.End ℂ V :=
  ∑ i ∈ M.steps, (B.graph Q i).toLinearMap.comp (B.Q i).toLinearMap

theorem forward_apply (B Q : Flag M) (v : V) :
    forward B Q v = ∑ i ∈ M.steps, B.graph Q i (B.Q i v) := by
  rw [forward, LinearMap.sum_apply]; rfl

private theorem back_graph (hb : Q ∈ B.hood) {v : V} (hv : v ∈ B.grade k) :
    back B Q (B.graph Q k v) = v := by
  have hp (i : ℤ) (hi : k ≤ i) : B.P i (B.graph Q k v) = B.P i v := by
    apply B.eq_of_h (B.P_mem ..) (B.P_mem ..)
    intro w hw
    rw [B.h_P _ hw, B.h_P _ hw, ← B.h_P _ (B.pos.anti hi hw), Flag.P_graph hb,
      B.h_P _ (B.pos.anti hi hw)]
  rw [back_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (B.sum_Q v)
  rcases lt_or_ge i k with hi | hi
  · have ht : B.graph Q k v ∈ Q.fil (i+1) := Q.pos.anti (by omega) (B.graph_mem Q k v)
    have he : B.graph Q (i+1) (B.P (i+1) (B.graph Q k v)) = B.graph Q k v :=
      congrArg (fun w : Q.fil (i+1) ↦ (w : V))
        ((graphEquiv hb (i+1)).apply_symm_apply ⟨_, ht⟩)
    rw [he, sub_self, map_zero, Q_on_grade B i hv, ite_eq_right hi.ne]
  · rw [hp (i+1) (by omega), P_above_grade B hv (by omega), map_zero, sub_zero]
    change B.P i _ - B.P (i+1) _ = B.P i v - B.P (i+1) v
    rw [hp i hi, hp (i+1) (by omega)]

theorem back_forward (hb : Q ∈ B.hood) : Function.LeftInverse (back B Q) (forward B Q) := by
  intro v
  rw [forward_apply, map_sum]
  exact (Finset.sum_congr rfl fun i _ ↦ back_graph hb (B.Q_mem i v)).trans (B.sum_Q v)

theorem forward_back (hb : Q ∈ B.hood) : Function.LeftInverse (forward B Q) (back B Q) :=
  (back_forward hb).rightInverse_of_surjective
    (LinearMap.injective_iff_surjective.mp (back_forward hb).injective)

private theorem forward_mem (B Q : Flag M) {v : V} (hv : v ∈ B.fil k) :
    forward B Q v ∈ Q.fil k := by
  rw [forward_apply]
  apply Submodule.sum_mem
  intro i _
  rcases le_or_gt k i with hi | hi
  · exact Q.pos.anti hi (B.graph_mem Q i _)
  · rw [Flag.Q, sub_apply, B.P_eq (B.pos.anti hi.le hv),
      B.P_eq (B.pos.anti (show i+1 ≤ k by omega) hv), sub_self, map_zero]
    exact zero_mem _

private theorem hol_forward (hb : Q ∈ B.hood) (v : V) (l : Dual ℂ V) :
    HolAt (fun R ↦ l (forward B R v)) Q := by
  simp only [forward_apply, map_sum]
  exact RegAt.sum fun i _ ↦ GradeDet.hol_graph_fil hb ⟨_, (B.Q_mem i v).1⟩ l

variable {ι : Type} [Fintype ι]
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)

abbrev total (ι : Type) [Fintype ι] (B : Flag M) := tensorHodgeGrading ι (grading B)

/-- A finite basis with no extra tensor finiteness assumption. -/
def centralBasis (ι : Type) [Fintype ι] (B : Flag M) (k : ℤ) :
    Basis (Fin (finrank ℂ ((total ι B).piece k))) ℂ ((total ι B).piece k) := by
  classical
  letI : Module.Finite ℂ (PiTensorProduct ℂ (fun _ : ι ↦ V)) :=
    Module.Finite.of_basis (Basis.piTensorProduct (fun _ : ι ↦ finBasis ℂ V))
  exact finBasis ℂ _

def tensorForward (ι : Type) (B Q : Flag M) :
    Module.End ℂ (PiTensorProduct ℂ (fun _ : ι ↦ V)) :=
  PiTensorProduct.map (fun _ : ι ↦ forward B Q)

omit [Fintype ι] in
theorem tensorBack_forward (hb : Q ∈ B.hood) (v : 𝕋) :
    tensorBack ι B Q (tensorForward ι B Q v) = v := by
  have he : (back B Q).comp (forward B Q) = LinearMap.id := LinearMap.ext (back_forward hb)
  rw [tensorBack, tensorForward, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, he,
    PiTensorProduct.map_id, LinearMap.id_apply]

omit [Fintype ι] in
theorem tensorForward_back (hb : Q ∈ B.hood) (v : 𝕋) :
    tensorForward ι B Q (tensorBack ι B Q v) = v := by
  have he : (forward B Q).comp (back B Q) = LinearMap.id := LinearMap.ext (forward_back hb)
  rw [tensorForward, tensorBack, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, he,
    PiTensorProduct.map_id, LinearMap.id_apply]

private theorem map_step {f : V →ₗ[ℂ] V}
    (hf : ∀ i : ℤ, ∀ v ∈ B.fil i, f v ∈ R.fil i) {v : 𝕋}
    (hv : v ∈ (total ι B).step k) :
    PiTensorProduct.map (fun _ : ι ↦ f) v ∈ (total ι R).step k := by
  suffices h : (total ι B).step k ≤ ((total ι R).step k).comap
      (PiTensorProduct.map (fun _ : ι ↦ f)) from h hv
  simp only [total, tensorHodgeGrading_step, grading_step]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, x, hw, hx, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, PiTensorProduct.map_tprod]
  exact Submodule.subset_span ⟨w, fun i ↦ f (x i), hw, fun i ↦ hf _ _ (hx i), rfl⟩

theorem tensorForward_mem (B Q : Flag M) {v : 𝕋} (hv : v ∈ (total ι B).step k) :
    tensorForward ι B Q v ∈ (total ι Q).step k :=
  map_step (f := forward B Q) (fun _ _ h ↦ forward_mem B Q h) hv

variable {X : Type} [TopologicalSpace X] [Plots X] {x : X} {F : X → Flag M}
theorem hol_tensorForward (hF : HolAt F x) (hb : F x ∈ B.hood) {u : X → 𝕋}
    (hu : ∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (u y)) x) (l : Dual ℂ 𝕋) :
    HolAt (fun y ↦ l (tensorForward ι B (F y) (u y))) x := by
  classical
  let b := finBasis ℂ V
  let c := Basis.piTensorProduct (fun _ : ι ↦ b)
  have entry (j : ι → Fin (finrank ℂ V)) (y : X) :
      l (tensorForward ι B (F y) (c j)) =
        ∑ d : ι → Fin (finrank ℂ V),
          (∏ i, b.repr (forward B (F y) (b (j i))) (d i)) * l (c d) := by
    rw [tensorForward, show c j = tprod ℂ (fun i ↦ b (j i)) from
      Basis.piTensorProduct_apply (fun _ : ι ↦ b) j, PiTensorProduct.map_tprod]
    conv_lhs => rw [← c.sum_repr (tprod ℂ (fun i ↦ forward B (F y) (b (j i))))]
    simp only [map_sum, map_smul, smul_eq_mul, c, Basis.piTensorProduct_repr_tprod_apply]
  have expand (y : X) : l (tensorForward ι B (F y) (u y)) =
      ∑ j : ι → Fin (finrank ℂ V), c.repr (u y) j * l (tensorForward ι B (F y) (c j)) := by
    conv_lhs => rw [← c.sum_repr (u y)]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp only [expand, entry]
  apply RegAt.sum
  intro j _
  refine RegAt.mul (hu (c.coord j)) ?_
  apply RegAt.sum
  intro d _
  apply RegAt.mul _ regAt_const
  apply RegAt.prod
  exact fun i _ ↦ (hol_forward hb (b (j i)) (b.coord (d i))).comp hF

section Project
variable {E : Type} [AddCommGroup E] [Module ℂ E] (D H : HodgeGrading ℂ E)

private theorem proj_eq {z : E} (hz : z ∈ D.piece k) : D.proj k z = z :=
  (D.proj_piece k k z hz).trans (ite_eq_left rfl)

/-- Dropping the next filtration step before applying a filtered map does
not change the output class. This does not require a graded map. -/
theorem proj_map_proj (f : Module.End ℂ E)
    (hf : ∀ v ∈ D.step (k+1), f v ∈ H.step (k+1)) {z : E} (hz : z ∈ D.step k) :
    H.proj k (f (D.proj k z)) = H.proj k (f z) := by
  have hm := (D.step k).sub_mem (D.piece_le_step le_rfl (D.proj_mem k z)) hz
  have hx : D.proj k z - z ∈ D.step (k+1) := by
    apply (proj_zero_iff D hm).mp
    rw [map_sub, proj_eq D (D.proj_mem k z), sub_self]
  have ht := H.proj_below (show k < k+1 by omega) (hf _ hx)
  rwa [map_sub, map_sub, sub_eq_zero] at ht

end Project

/-- The transition between two flat markings preserves both the filtration
and the orthogonal projection. Here the polarization is essential. -/
theorem transport {e : V ≃ₗ[ℂ] V} (he : Carries e B R)
    (hi : ∀ u v, N.h (e u) (e v) = M.h u v) {v : 𝕋} (hv : v ∈ (total ι B).step k) :
    let L := PiTensorProduct.map (fun _ : ι ↦ e.toLinearMap)
    L v ∈ (total ι R).step k ∧ (total ι R).proj k (L v) = L ((total ι B).proj k v) := by
  let L := PiTensorProduct.map (fun _ : ι ↦ e.toLinearMap)
  have step (i : ℤ) (z : 𝕋) (hz : z ∈ (total ι B).step i) : L z ∈ (total ι R).step i :=
    map_step (f := e.toLinearMap) (fun j a ↦ (he j a).mpr) hz
  have piece : (total ι B).piece k ≤ ((total ι R).piece k).comap L := by
    rw [total, total, tensorHodgeGrading_piece, tensorHodgeGrading_piece]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, x, hw, hx, rfl⟩
    unfold L
    rw [SetLike.mem_coe, Submodule.mem_comap, PiTensorProduct.map_tprod]
    refine tprod_mem_tensorWeightSpace hw fun i ↦ ?_
    have mem := R.Q_mem (w i) (e (x i))
    rw [he.graded_projection hi, Q_on_grade B _ (show x i ∈ B.grade (w i) from hx i),
      ite_eq_left rfl] at mem
    exact mem
  exact ⟨step k v hv, (proj_map_proj _ _ L (step _) hv).symm.trans
    (proj_eq (total ι R) (piece ((total ι B).proj_mem k v)))⟩

variable {κ : Type} [Fintype κ]
    (b : Basis κ ℂ ((total ι B).piece k))

/-- A fixed-coordinate test: a *central* projection after the moving graph test. -/
def encode (Q : Flag M) : 𝕋 →ₗ[ℂ] (κ → ℂ) :=
  b.equivFun.toLinearMap.comp (((total ι B).proj k).codRestrict _
    ((total ι B).proj_mem k) |>.comp (tensorBack ι B Q))

/-- The actual representative in the moving filtration step. -/
def representative (Q : Flag M) : (κ → ℂ) →ₗ[ℂ] 𝕋 :=
  (tensorForward ι B Q).comp (((total ι B).piece k).subtype.comp b.equivFun.symm.toLinearMap)

/-- Project only for reading out the section, not when testing holomorphy. -/
def decode (Q : Flag M) : (κ → ℂ) →ₗ[ℂ] 𝕋 :=
  ((total ι Q).proj k).comp (representative b Q)

theorem representative_mem (Q : Flag M) (t : κ → ℂ) :
    representative b Q t ∈ (total ι Q).step k :=
  tensorForward_mem B Q ((total ι B).piece_le_step le_rfl (b.equivFun.symm t).property)

theorem encode_proj (hb : Q ∈ B.hood) {v : 𝕋} (hv : v ∈ (total ι Q).step k) :
    encode b Q ((total ι Q).proj k v) = encode b Q v := by
  apply congrArg b.equivFun
  apply Subtype.ext
  exact proj_map_proj (total ι Q) (total ι B) (tensorBack ι B Q)
    (fun _ h ↦ tensorBack_mem hb h) hv

theorem encode_decode (hb : Q ∈ B.hood) (t : κ → ℂ) :
    encode b Q (decode b Q t) = t := by
  rw [decode, LinearMap.comp_apply, encode_proj b hb (representative_mem b Q t)]
  refine Eq.trans (congrArg b.equivFun (Subtype.ext ?_)) (b.equivFun.apply_symm_apply t)
  change (total ι B).proj k (tensorBack ι B Q (tensorForward ι B Q (b.equivFun.symm t))) = _
  rw [tensorBack_forward hb, proj_eq _ (b.equivFun.symm t).property]

theorem decode_encode (hb : Q ∈ B.hood) {v : 𝕋} (hv : v ∈ (total ι Q).piece k) :
    decode b Q (encode b Q v) = v := by
  have hm := tensorBack_mem hb ((total ι Q).piece_le_step le_rfl hv)
  change (total ι Q).proj k (tensorForward ι B Q (b.equivFun.symm (b.equivFun
    ⟨(total ι B).proj k (tensorBack ι B Q v), (total ι B).proj_mem k _⟩))) = v
  rw [LinearEquiv.symm_apply_apply]
  exact (proj_map_proj (total ι B) (total ι Q) (tensorForward ι B Q)
    (fun _ h ↦ tensorForward_mem B Q h) hm).trans (by rw [tensorForward_back hb, proj_eq _ hv])

theorem hol_encode (hF : HolAt F x) (hb : F x ∈ B.hood) {u : X → 𝕋}
    (hu : ∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (u y)) x)
    (hm : ∀ᶠ y in 𝓝 x, u y ∈ (total ι (F y)).step k) (i : κ) :
    HolAt (fun y ↦ encode b (F y) ((total ι (F y)).proj k (u y)) i) x := by
  let l := (b.coord i).comp (((total ι B).proj k).codRestrict _ ((total ι B).proj_mem k))
  refine (hol_tensorBack hF hb hu l).congr ?_
  filter_upwards [hm, hF.continuousAt.eventually (B.open_hood.eventually_mem hb)] with y hy hby
  rw [encode_proj b hby hy]
  rfl

theorem hol_representative (hF : HolAt F x) (hb : F x ∈ B.hood) {t : X → κ → ℂ}
    (ht : ∀ i, HolAt (fun y ↦ t y i) x) (l : Dual ℂ 𝕋) :
    HolAt (fun y ↦ l (representative b (F y) (t y))) x := by
  apply hol_tensorForward hF hb _ l
  intro a
  let d := a.comp ((total ι B).piece k).subtype
  have he (y : X) : d (b.equivFun.symm (t y)) = ∑ i, t y i * d (b i) := by
    conv_lhs => rw [← b.sum_repr (b.equivFun.symm (t y))]
    simp only [map_sum, map_smul, smul_eq_mul, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  change HolAt (fun y ↦ d (b.equivFun.symm (t y))) x
  simp only [he]
  exact RegAt.sum fun i _ ↦ (ht i).mul regAt_const

end Positive.Active.Deng.GraphReadChart

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)

open PolyDisc
open Metric LocalFrames
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
open Deng OAI.NumberTheory.Transcendence.PeriodRelations.Picard
local notation "𝓘" => r.ResolvedPluckerChart h D
open Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "E₀" => chartSpace G b F.A F.q F.i₀
variable (n : ℕ)
local notation "u₊" => r.graphGradeRanks h
local notation "w₊" => weight (S₊)
local notation "σ₊" => sizeAt n (w₊) (u₊)
local notation "p₊" => index n (w₊) (u₊)
local notation "T₊" => Factors n (w₊) (u₊)
local notation "Δ" => D.boundary.divisor
local notation "C₊" => r.positiveCocycle h D
local notation "E₊" => Flat (σ₊) E₀

variable {U : Set D.Z.ratPt}
local notation "Cᵤ" => r.gradeReadings h D n U

namespace ResolvedPluckerChart
open Deng.GraphReadChart
variable {r h D} (I K : r.ResolvedPluckerChart h D) {p : OffOn D.boundary.divisor U}

/-- A total equivalence with storage coordinates. Its value off the domain
is irrelevant and there is no regularity assertion about the anchor. -/
def readingEquiv (p : OffOn Δ U) : E₊ ≃ₗ[ℂ] E₊ := by
  classical
  exact if hp : p.val.val ∈ I.domain then PiTensorProduct.congr (fun _ : T₊ ↦
    ((C₊).anchor p.val).change I (show p.val.val ∈ ((C₊).anchor p.val).domain from
      (C₊).mem_anchor p.val).1 hp.1) else LinearEquiv.refl ℂ _

theorem readingEquiv_eq (hi : p.val.val ∈ I.domain) :
    (I.readingEquiv n p).toLinearMap = (Cᵤ).read I p hi := by
  unfold readingEquiv
  rw [dite_eq_left hi]
  rfl

private theorem tensorChange_read (hi : p.val.val ∈ I.domain) (hk : p.val.val ∈ K.domain)
    (z : E₊) :
    PiTensorProduct.map (fun _ : T₊ ↦ (I.change K hi.1 hk.1).toLinearMap)
      ((Cᵤ).read I p hi z) = (Cᵤ).read K p hk z := by
  let A : 𝓘 := (C₊).anchor p.val
  have ha : p.val.val ∈ A.domain := (C₊).mem_anchor p.val
  have he : (I.change K hi.1 hk.1).toLinearMap.comp (A.change I ha.1 hi.1).toLinearMap =
      (A.change K ha.1 hk.1).toLinearMap :=
    congrArg LinearEquiv.toLinearMap (A.change_comp I K ha.1 hi.1 hk.1)
  change PiTensorProduct.map (fun _ : T₊ ↦ (I.change K hi.1 hk.1).toLinearMap) (PiTensorProduct.map (fun _ : T₊ ↦
    (A.change I ha.1 hi.1).toLinearMap) z) = _
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, he]
  rfl

private theorem transport_read (hi : p.val.val ∈ I.domain) (hk : p.val.val ∈ K.domain)
    {v z : E₊} (hv : v ∈ (Cᵤ).step I p) (hz : (Cᵤ).proj I p v = (Cᵤ).read I p hi z) :
    let w := PiTensorProduct.map (fun _ : T₊ ↦ (I.change K hi.1 hk.1).toLinearMap) v
    w ∈ (Cᵤ).step K p ∧ (Cᵤ).proj K p w = (Cᵤ).read K p hk z := by
  obtain ⟨he, hi'⟩ := I.preserves K hi.1 hk.1
  have ht := GraphReadChart.transport (ι := T₊) (k := p₊) he hi' (v := v) hv
  exact ⟨ht.1, ht.2.trans ((congrArg (PiTensorProduct.map (fun _ : T₊ ↦
    (I.change K hi.1 hk.1).toLinearMap)) hz).trans (I.tensorChange_read n K hi hk z))⟩

/-- One marking suffices even for the pointwise constraints from all charts. -/
theorem mem_valueSpace_iff (hi : p.val.val ∈ I.domain) (z : E₊) :
    z ∈ (Cᵤ).valueSpace p ↔ I.readingEquiv n p z ∈
      (total (T₊) (I.patch.flag p.val.val)).piece (p₊) := by
  simp only [FilteredReadings.valueSpace, Submodule.mem_iInf]
  have he : I.readingEquiv n p z = (Cᵤ).read I p hi z :=
    LinearMap.congr_fun (I.readingEquiv_eq n hi) z
  constructor
  · intro hz
    obtain ⟨v, _, hv⟩ := hz I hi
    rw [he, ← hv]
    exact (total (T₊) (I.patch.flag p.val.val)).proj_mem _ _
  · intro hz J hj
    let T := total (T₊) (I.patch.flag p.val.val)
    have hm : I.readingEquiv n p z ∈ (Cᵤ).step I p := T.piece_le_step le_rfl hz
    have hp : (Cᵤ).proj I p (I.readingEquiv n p z) = (Cᵤ).read I p hi z :=
      (T.proj_piece _ _ _ hz).trans ((ite_eq_left rfl).trans he)
    exact ⟨_, I.transport_read n J hi hj hm hp⟩

/-- A filtered lift in a single chart gives the genuine all-chart `LiftAt`.
The change used for the holomorphic germ is frozen at the evaluation point. -/
theorem liftAt_iff_one (hi : p.val.val ∈ I.domain) (s : OffOn Δ U → E₊) :
    (Cᵤ).LiftAt s p ↔ ∃ v : OffOn Δ U → E₊,
      (∀ l : Dual ℂ (E₊), HolAt (fun q ↦ l (v q)) p) ∧
      ∀ᶠ q in 𝓝 p, v q ∈ (Cᵤ).step I q ∧ (Cᵤ).proj I q (v q) = I.readingEquiv n q (s q) := by
  have hn := (hol_val_val p).continuousAt.eventually (I.open_domain.eventually_mem hi)
  constructor
  · intro hs
    obtain ⟨v, hv, ht⟩ := hs I hi
    refine ⟨v, hv, ?_⟩
    filter_upwards [hn, ht] with q hq h
    exact ⟨(h hq).1, (h hq).2.trans (LinearMap.congr_fun (I.readingEquiv_eq n hq) (s q)).symm⟩
  · rintro ⟨v, hv, ht⟩ J hj
    change p.val.val ∈ J.domain at hj
    let L := PiTensorProduct.map (fun _ : T₊ ↦ (I.change J hi.1 hj.1).toLinearMap)
    refine ⟨fun q ↦ L (v q), fun l ↦ hv (l.comp L), ?_⟩
    filter_upwards [hn, ht, (hol_val_val p).continuousAt.eventually
      (I.change_germ J hi.1 hj.1)] with q hq hqv hc hqj
    change q.val.val ∈ J.domain at hqj
    have he := hqv.2.trans (LinearMap.congr_fun (I.readingEquiv_eq n hq) (s q))
    have h := I.transport_read n J hq hqj hqv.1 he
    rw [hc hq.1 hqj.1] at h
    exact h

/-- The fixed graded fibre for a graph chart with centre `B`. -/
abbrev readingPiece (B : Flag I.model) : Submodule ℂ (E₊) :=
  (total (T₊) B).piece (p₊)

variable {B : Flag I.model} {κ : Type} [Fintype κ] (g : Basis κ ℂ (I.readingPiece n B))

/-- Read a stored section in fixed central coordinates. -/
def encodeChart (p : OffOn Δ U) : (E₊) →ₗ[ℂ] (κ → ℂ) :=
  (GraphReadChart.encode g (I.patch.flag p.val.val)).comp (I.readingEquiv n p).toLinearMap

/-- Return central coefficients to storage, after projection in the chosen marking. -/
def decodeChart (p : OffOn Δ U) : (κ → ℂ) →ₗ[ℂ] (E₊) :=
  (I.readingEquiv n p).symm.toLinearMap.comp (GraphReadChart.decode g (I.patch.flag p.val.val))

theorem read_decodeChart (p : OffOn Δ U) (t : κ → ℂ) :
    I.readingEquiv n p (I.decodeChart n g p t) =
      GraphReadChart.decode g (I.patch.flag p.val.val) t :=
  (I.readingEquiv n p).apply_symm_apply _

theorem decodeChart_mem (hi : p.val.val ∈ I.domain) (t : κ → ℂ) :
    I.decodeChart n g p t ∈ (Cᵤ).valueSpace p := by
  rw [I.mem_valueSpace_iff n hi, I.read_decodeChart]
  exact (total (T₊) (I.patch.flag p.val.val)).proj_mem _ _

theorem encodeChart_decodeChart (hb : I.patch.flag p.val.val ∈ B.hood) (t : κ → ℂ) :
    I.encodeChart n g p (I.decodeChart n g p t) = t := by
  change GraphReadChart.encode g _ (I.readingEquiv n p (I.decodeChart n g p t)) = t
  rw [I.read_decodeChart, GraphReadChart.encode_decode g hb]

theorem decodeChart_encodeChart (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    {z : E₊} (hz : z ∈ (Cᵤ).valueSpace p) : I.decodeChart n g p (I.encodeChart n g p z) = z := by
  apply (I.readingEquiv n p).injective
  rw [I.read_decodeChart]
  exact GraphReadChart.decode_encode g hb ((I.mem_valueSpace_iff n hi z).mp hz)

/-- The decoder is an isomorphism onto exactly the admissible values, not the
entire storage space. -/
def chartEquiv (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood) :
    (κ → ℂ) ≃ₗ[ℂ] (Cᵤ).valueSpace p where
  toFun t := ⟨I.decodeChart n g p t, I.decodeChart_mem n g hi t⟩
  invFun z := I.encodeChart n g p z
  left_inv := I.encodeChart_decodeChart n g hb
  right_inv z := Subtype.ext (I.decodeChart_encodeChart n g hi hb z.property)
  map_add' v w := Subtype.ext (map_add (I.decodeChart n g p) v w)
  map_smul' a v := Subtype.ext (map_smul (I.decodeChart n g p) a v)

omit [IsOpenImmersion j.hom] in
private theorem hol_chartFlag (hi : p.val.val ∈ I.domain) :
    HolAt (fun q : OffOn Δ U ↦ I.patch.flag q.val.val) p :=
  (I.patch.hol hi.1).comp (f := fun q : OffOn Δ U ↦ q.val.val) (x := p) (hol_val_val p)

/-- Every coordinate of an actual lift is holomorphic in the fixed frame. -/
theorem hol_encodeChart (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    {s : OffOn Δ U → E₊} (hs : (Cᵤ).LiftAt s p) (i : κ) :
    HolAt (fun q ↦ I.encodeChart n g q (s q) i) p := by
  obtain ⟨v, hv, he⟩ := (I.liftAt_iff_one n hi s).mp hs
  refine (GraphReadChart.hol_encode g (I.hol_chartFlag hi) hb hv
    (he.mono fun _ h ↦ h.1) i).congr ?_
  filter_upwards [he] with q hq
  exact congrArg (fun z ↦ GraphReadChart.encode g (I.patch.flag q.val.val) z i) hq.2

/-- For coordinate-valued sections there is no further condition. In the
reverse direction a genuine filtered representative is produced. -/
theorem liftAt_decodeChart_iff (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    (t : OffOn Δ U → κ → ℂ) :
    (Cᵤ).LiftAt (fun q ↦ I.decodeChart n g q (t q)) p ↔ ∀ i, HolAt (fun q ↦ t q i) p := by
  constructor
  · intro hs i
    refine (I.hol_encodeChart n g hi hb hs i).congr ?_
    filter_upwards [(I.hol_chartFlag hi).continuousAt.eventually
      (B.open_hood.eventually_mem hb)] with q hq
    exact congrFun (I.encodeChart_decodeChart n g hq (t q)) i
  · intro ht
    apply (I.liftAt_iff_one n hi _).mpr
    refine ⟨fun q ↦ GraphReadChart.representative g (I.patch.flag q.val.val) (t q),
      hol_representative g (I.hol_chartFlag hi) hb ht, ?_⟩
    exact Eventually.of_forall fun q ↦ ⟨GraphReadChart.representative_mem g (I.patch.flag q.val.val) (t q), (I.read_decodeChart n g q (t q)).symm⟩

/-- For arbitrary storage functions the pointwise graded constraint must
hold on a germ: the central projection discards the remaining components. -/
theorem liftAt_iff_coordinates (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    (s : OffOn Δ U → E₊) :
    (Cᵤ).LiftAt s p ↔ (∀ᶠ q in 𝓝 p, s q ∈ (Cᵤ).valueSpace q) ∧
      ∀ i, HolAt (fun q ↦ I.encodeChart n g q (s q) i) p := by
  have hn := (hol_val_val p).continuousAt.eventually (I.open_domain.eventually_mem hi)
  constructor
  · intro hs
    refine ⟨?_, I.hol_encodeChart n g hi hb hs⟩
    obtain ⟨v, _, he⟩ := (I.liftAt_iff_one n hi s).mp hs
    filter_upwards [hn, he] with q hq hqv
    rw [I.mem_valueSpace_iff n hq, ← hqv.2]
    exact (total (T₊) (I.patch.flag q.val.val)).proj_mem _ _
  · rintro ⟨hm, ht⟩
    have hs := (I.liftAt_decodeChart_iff n g hi hb (fun q ↦ I.encodeChart n g q (s q))).mpr ht
    apply hs.congr
    filter_upwards [hn, hm, (I.hol_chartFlag hi).continuousAt.eventually
      (B.open_hood.eventually_mem hb)] with q hq hqm hqb
    exact I.decodeChart_encodeChart n g hq hqb hqm

section Overlap
variable {B' : Flag K.model} {κ' : Type} [Fintype κ'] (g' : Basis κ' ℂ (K.readingPiece n B'))

/-- Change from the `I` coordinates to the `K` coordinates through the
actual common fibre. Swapping the charts gives the inverse. -/
def chartTransition (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    (hk : p.val.val ∈ K.domain) (hb' : K.patch.flag p.val.val ∈ B'.hood) :
    (κ → ℂ) ≃ₗ[ℂ] (κ' → ℂ) :=
  (I.chartEquiv n g hi hb).trans (K.chartEquiv n g' hk hb').symm

theorem chartTransition_apply (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    (hk : p.val.val ∈ K.domain) (hb' : K.patch.flag p.val.val ∈ B'.hood) (t : κ → ℂ) :
    I.chartTransition n K g g' hi hb hk hb' t =
      K.encodeChart n g' p (I.decodeChart n g p t) := rfl

/-- Coordinate changes carry arbitrary holomorphic coefficient germs to
holomorphic coefficient germs. No regularity of a moving splitting is used. -/
theorem hol_chartTransition (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    (hk : p.val.val ∈ K.domain) (hb' : K.patch.flag p.val.val ∈ B'.hood)
    {t : OffOn Δ U → κ → ℂ} (ht : ∀ i, HolAt (fun q ↦ t q i) p) (j' : κ') :
    HolAt (fun q ↦ K.encodeChart n g' q (I.decodeChart n g q (t q)) j') p :=
  K.hol_encodeChart n g' hk hb' ((I.liftAt_decodeChart_iff n g hi hb t).mpr ht) j'

/-- Every entry of the transition matrix is holomorphic on the overlap. -/
theorem hol_chartTransition_entry [DecidableEq κ]
    (hi : p.val.val ∈ I.domain) (hb : I.patch.flag p.val.val ∈ B.hood)
    (hk : p.val.val ∈ K.domain) (hb' : K.patch.flag p.val.val ∈ B'.hood) (i : κ) (j' : κ') :
    HolAt (fun q ↦ K.encodeChart n g' q (I.decodeChart n g q (Pi.single i 1)) j') p :=
  I.hol_chartTransition n K g g' hi hb hk hb' (t := fun _ ↦ Pi.single i 1)
    (fun _ ↦ regAt_const) j'

end Overlap

end ResolvedPluckerChart

/-- At every off-boundary point one fixed finite set of coordinates works
throughout a neighbourhood, for all sections and all choices of `U`. -/
theorem gradeReadings_chart (p : OffOn Δ U) :
    ∃ (d : ℕ) (A : OffOn Δ U → (E₊) →ₗ[ℂ] (Fin d → ℂ))
      (L : OffOn Δ U → (Fin d → ℂ) →ₗ[ℂ] (E₊)),
      ∀ᶠ q in 𝓝 p,
        (∀ v, A q (L q v) = v) ∧
        (∀ z ∈ (Cᵤ).valueSpace q, L q (A q z) = z) ∧
        LinearMap.range (L q) = (Cᵤ).valueSpace q ∧
        (∀ s : OffOn Δ U → E₊, (Cᵤ).LiftAt s q ↔
          (∀ᶠ u in 𝓝 q, s u ∈ (Cᵤ).valueSpace u) ∧ ∀ i, HolAt (fun u ↦ A u (s u) i) q) ∧
        (∀ t : OffOn Δ U → Fin d → ℂ,
          (Cᵤ).LiftAt (fun u ↦ L u (t u)) q ↔ ∀ i, HolAt (fun u ↦ t u i) q) := by
  let I : 𝓘 := (C₊).anchor p.val
  have hi : p.val.val ∈ I.domain := (C₊).mem_anchor p.val
  let B : Flag I.model := I.patch.flag p.val.val
  let g := GraphReadChart.centralBasis (T₊) B (p₊)
  refine ⟨finrank ℂ (I.readingPiece n B), I.encodeChart n (B := B) g, I.decodeChart n (B := B) g, ?_⟩
  filter_upwards [(hol_val_val p).continuousAt.eventually (I.open_domain.eventually_mem hi),
    (I.hol_chartFlag hi).continuousAt.eventually (B.open_hood.eventually_mem B.mem_hood)]
    with q hq hb
  refine ⟨I.encodeChart_decodeChart n g hb, fun z hz ↦ I.decodeChart_encodeChart n g hq hb hz,
    ?_, I.liftAt_iff_coordinates n g hq hb, I.liftAt_decodeChart_iff n g hq hb⟩
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact I.decodeChart_mem n g hq v
  · exact fun z hz ↦ ⟨_, I.decodeChart_encodeChart n g hq hb hz⟩

end SelectedFrame.Restriction
end Positive.Active
end
open Positive.Active.SelectedFrame.Restriction
open Positive.Active.SelectedFrame.Restriction.ResolvedPluckerChart
#print axioms liftAt_iff_one
#print axioms mem_valueSpace_iff
#print axioms hol_encodeChart
#print axioms chartEquiv
#print axioms liftAt_decodeChart_iff
#print axioms liftAt_iff_coordinates
#print axioms chartTransition_apply
#print axioms hol_chartTransition_entry
#print axioms gradeReadings_chart
