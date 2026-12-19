import DengWeightColumns

/-! # A logarithmic arrow determined by the differential off the boundary

Contractions of the extended tensor are computed from the original matrices,
even in a different coordinate system on an overlap. The period comparison
below only concerns the *punctured* coefficients. There is no overlap equation
on extended sections or stalks in the input to `arrow`. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 480000
namespace Positive.Active.Deng.BlockRead.WeightChart
open AlgebraicBlocks HodgeAdapter Higgs.Plucker
open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
variable {Y : SchFT ℂ} {D : Set Y.X} {P B : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    {V W H : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (hD : SNC Y.π D) (C : WeightChart D P B V W) {x : Y.ratPt}
local notation "𝓐" => HolSheaf Y.ratPt
local notation "Ω" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π D)

/-- Raw contraction, expressed in the coordinates of the given open. -/
def test (p : OffOn D C.U) (b : B p.val.val →ₛₗ[fibreEval p.val.val] H)
    (d : Ω p.val.val →ₛₗ[fibreEval p.val.val] ℂ) (j : Fin C.r) : H :=
  ∑ ik : Fin C.t × Fin C.n, C.A ik.2 p (Pi.single j 1) ik.1 •
    d (logCoframeRaw hD C.w ik.2 p.val.val) • b (C.v ik.1 p.val.val)

theorem pair_column (p : OffOn D C.U) (b : B p.val.val →ₛₗ[fibreEval p.val.val] H)
    (d : Ω p.val.val →ₛₗ[fibreEval p.val.val] ℂ) (j : Fin C.r) :
    fibrePair b d ((C.matrix hD).col j p.val.val) = C.test hD p b d j := by
  change fibrePair b d (logColumn hD C.w C.v (C.coeff hD j) p.val.val) = _
  simp only [logColumn,Finset.sum_apply,Pi.smul_apply',map_sum,map_smulₛₗ,test]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,k⟩ -
  have he : fibreEval p.val.val (HolSheaf.germ (C.coeff hD j i k) p.val.val) =
      C.A k p (Pi.single j 1) i := (value_holGerm (C.hol hD j i k _ p.property)).trans
        (C.coeff_apply hD p j i k)
  rw [he, logTensorRaw, fibrePair_tmul]

variable {ι : Type} (T : ι → WeightChart D P B V W)
    [FiniteDimensional ℂ H] {M : Model H}

/-- Each chart can have a different local frame, a different rank and a
separate set of lifts. The functional `d` automatically converts its coframe
into the chosen ordinary coordinate direction at the point. -/
def Tests (M : Model H) (x : Y.ratPt) (hx : x.val.support ∉ D) : Prop :=
  ∃ (n t : ℕ) (z : Fin n → Y.X.Os x.val.support) (c : IsLogChart Y.π D x.val.support z)
    (F : Cn n → Flag M) (q : Cn n) (p : ℤ) (a : P x →ₛₗ[fibreEval x] H)
    (e : Basis (Fin t) (𝓐 x) (B x)) (f : Fin t → H),
    Horizontal (fun y => (F y).fil) q ∧ LinearIndependent ℂ f ∧
    ∀ i, ∀ hi : x ∈ (T i).U, ∃ s : Fin (T i).r → Cn n → H,
      (∀ j, IsSection (fun y => (F y).fil) q p (s j)) ∧
      (∀ j, a ((T i).u j x) = (F q).Q p (s j q)) ∧
      (∀ j k, (T i).test hD ⟨⟨x,hx⟩,hi⟩ (basisEval (fibreEval x) e f)
        (directional hD c (Pi.single k 1)) j = (F q).Q (p-1) (fderiv ℂ (s j) q (Pi.single k 1)))

theorem reads (hx : x.val.support ∉ D) (ht : Tests hD T M x hx) :
    ReadsPartials hD (fun i => (T i).matrix hD) M x := by
  obtain ⟨n,t,z,c,F,q,p,a,e,f,hh,hf,ht⟩ := ht
  refine ⟨n,t,z,c,F,q,p,a,e,f,hh,hf,fun i hi => ?_⟩
  obtain ⟨s,hs,ha,he⟩ := ht i hi
  refine ⟨s,hs,ha,fun j k => ?_⟩
  have eq := ((T i).pair_column hD ⟨⟨x,hx⟩,hi⟩ (basisEval (fibreEval x) e f)
    (directional hD c (Pi.single k 1)) j).trans (he j k)
  rw [eval_log_tensor] at eq
  simp only [Pi.single_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true] at eq
  rw [← eq,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul,mul_div_cancel₀ _ (interior_ne hD c hx k)]

variable (cover : ∀ y, ∃ i, y ∈ (T i).U) (h : ∀ y, ∀ hy : y.val.support ∉ D, Tests hD T M y hy)

theorem target_vb (cover : ∀ y, ∃ i, y ∈ (T i).U) : B.VB := by
  intro y
  obtain ⟨i,hi⟩ := cover y
  exact ModSh.FreeAt.vbAt (ι := Fin (T i).t) ⟨_,(T i).op.mem_nhds hi,
    ModSh.freeOn_iff_basis.mpr ⟨(T i).v,(T i).rv,(T i).bv⟩⟩

def arrow : LocalArrow P (B.tensor Ω) := differentialArrow hD (fun i => (T i).matrix hD)
  (target_vb T cover) cover (fun y hy => reads hD T hy (h y hy))

theorem arrow_entry (i : ι) (u : OffOn D (T i).U)
    (b : Basis (Fin (T i).t) (𝓐 u.val.val) (B u.val.val)) (he : ∀ k, b k = (T i).v k u.val.val)
    (j : Fin (T i).r) (k l) :
    logEntry hD ((T i).locus u.property).2 b ((arrow hD T cover h).glue u.val.val
        ((T i).u j u.val.val)) k l = (T i).A l u (Pi.single j 1) k := by
  rw [(arrow hD T cover h).glue_eq i _ u.property]
  exact (T i).entry hD u b he j k l

#print axioms pair_column
#print axioms reads
#print axioms target_vb
#print axioms arrow
#print axioms arrow_entry
end Positive.Active.Deng.BlockRead.WeightChart
end
