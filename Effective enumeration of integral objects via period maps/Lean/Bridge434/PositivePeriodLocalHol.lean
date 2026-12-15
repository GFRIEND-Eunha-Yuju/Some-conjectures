import PositivePeriodGerm
import PositiveRETContinuation
open AlgebraicGeometry CategoryTheory Q478.Hodge Filter Topology
open OAI.NumberTheory.Transcendence.Analytic
namespace Positive
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem period_local_hol {G D E M I : Type} [Group G] [Countable G] [MulAction G D]
    [TopologicalSpace D] [Plots D] [T2Space D] (hz : LocallyHolSeparated D)
    [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    [AddCommGroup M] [Module ℝ M]
    {X R : SchFT ℂ} [IsQuasiProjective R.π] [IrreducibleSpace R.X]
    (hn : ∀ x : R.X, IsDomain (R.X.Os x) ∧ IsIntegrallyClosed (R.X.Os x))
    {U : I → Set X.ratPt} {f : I → X.ratPt → D} (B : PeriodCoord G E M U f)
    (s t : R.ratPt → X.ratPt) {i j : I} {W : Set R.ratPt}
    (ho : IsOpen W) (hc : IsConnected W) [BaireSpace W]
    (p : W → U i) (q : W → U j) (hp : IsOpenMap p) (hq : IsOpenMap q)
    (ep : ∀ y, (p y).val = s y.val) (eq : ∀ y, (q y).val = t y.val)
    (hs : ∀ (g : G) (z : D), HolAt (fun d : D => g • d) z)
    (hf : ∀ k, chartContinuation G ((U k).restrict (f k)))
    (hh : ∀ k, ∀ y, HolAt ((U k).restrict (f k)) y)
    (hp' : ∀ y, HolAt p y) (hq' : ∀ y, HolAt q y)
    (orbit : ∀ y : W, ∃ g : G, g • f i (s y.val) = f j (t y.val)) :
    ∀ r ∈ W, ∃ A, periodGerm B i j s t r A := by
  have : Nonempty W := hc.nonempty.to_subtype
  obtain ⟨g,A,ha,hb⟩ := period_change_exists B (hf i) (hf j) hp hq
    (fun g => continuous_iff_continuousAt.mpr fun y =>
      ((hs g _).comp ((hh i _).comp (hp' y))).continuousAt)
    (continuous_iff_continuousAt.mpr fun y => ((hh j _).comp (hq' y)).continuousAt)
    (fun y => by rw [ep,eq]; exact orbit y)
    (ret_period_extend (f := (U i).domRestrict (f i)) (t := (U j).domRestrict (f j)) (p := p) (q := q) R hn hz ho hc hs (hh i) (hh j) hp' hq')
  intro r hr
  refine ⟨A,g,?_,hb⟩
  filter_upwards [ho.mem_nhds hr] with y hy
  simpa only [ep,eq] using ha ⟨y,hy⟩

#print axioms period_local_hol
end Positive
