import PositiveRETLocalCompact
import PositiveRETNormalGeneral
import PositivePeriodConnected
import PositiveRETGoodCover
open AlgebraicGeometry CategoryTheory Q478.Hodge Filter Topology
open OAI.NumberTheory.Transcendence.Analytic
namespace Positive
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem period_raw_orbit {G D I : Type} [Group G] [Countable G] [MulAction G D]
    [TopologicalSpace D] [Plots D] [T2Space D] (hz : LocallyHolSeparated D)
    {X R : SchFT ℂ} [IsQuasiProjective R.π]
    (hn : ∀ x : R.X, IsDomain (R.X.Os x) ∧ IsIntegrallyClosed (R.X.Os x))
    {U : I → Set X.ratPt} {f : I → X.ratPt → D}
    (s t : R ⟶ X)
    (ho : ∀ i, IsOpen (U i))
    (hs : ∀ (g : G) (z : D), HolAt (fun d : D => g • d) z)
    (hh : ∀ k, ∀ y, HolAt ((U k).domRestrict (f k)) y)
    (orbit : ∀ i j (y : R.ratPt), s.pt y ∈ U i → t.pt y ∈ U j →
      ∃ g : G, g • f i (s.pt y) = f j (t.pt y)) :
    ∀ i j (r : R.ratPt), s.pt r ∈ U i → t.pt r ∈ U j →
      ∃ g : G, ∀ᶠ y in 𝓝 r, g • f i (s.pt y) = f j (t.pt y) := by
  have := ret_ratPt_locallyPathConnected R
  intro i j r hi hj
  have hv : s.pt ⁻¹' U i ∩ t.pt ⁻¹' U j ∈ 𝓝 r :=
    (((ho i).preimage (s.hom.continuous_an s.over)).inter
      ((ho j).preimage (t.hom.continuous_an t.over))).mem_nhds ⟨hi,hj⟩
  obtain ⟨W,⟨hw,hr,hc⟩,hsub⟩ := (LocallyConnectedSpace.open_connected_basis r).mem_iff.mp hv
  let p : W → U i := fun y => ⟨s.pt y.val,(hsub y.property).1⟩
  let q : W → U j := fun y => ⟨t.pt y.val,(hsub y.property).2⟩
  have := ret_ratPt_compact_local R
  have : BaireSpace W := hw.baireSpace
  have : Nonempty W := ⟨⟨r,hr⟩⟩
  have hp : ∀ y, HolAt p y := fun y => regAt_subtype.mpr ((s.regAt_pt y.val).comp regAt_subtype_val)
  have hq : ∀ y, HolAt q y := fun y => regAt_subtype.mpr ((t.regAt_pt y.val).comp regAt_subtype_val)
  obtain ⟨g,hg⟩ := exists_global_change
    (source := fun g : G => fun y => g • f i (p y).val)
    (target := fun y => f j (q y).val)
    (fun g => continuous_iff_continuousAt.mpr fun y =>
      ((hs g _).comp ((hh i _).comp (hp y))).continuousAt)
    (continuous_iff_continuousAt.mpr fun y => ((hh j _).comp (hq y)).continuousAt)
    (fun y => orbit i j y.val (hsub y.property).1 (hsub y.property).2)
    (ret_period_extend_general (f := (U i).domRestrict (f i)) (t := (U j).domRestrict (f j))
      (p := p) (q := q) R hn hz hw hc hs (hh i) (hh j) hp hq)
  refine ⟨g,?_⟩
  filter_upwards [hw.mem_nhds hr] with y hy
  exact congrFun hg ⟨y,hy⟩

#print axioms period_raw_orbit
end Positive

