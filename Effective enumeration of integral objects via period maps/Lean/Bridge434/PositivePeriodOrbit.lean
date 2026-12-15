import PositiveRETLocalCompact
import PositivePeriodLocalHol
import PositiveRETGoodCover
open AlgebraicGeometry CategoryTheory Q478.Hodge Filter Topology
open OAI.NumberTheory.Transcendence.Analytic
namespace Positive
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem period_orbit {G D E M I : Type} [Group G] [Countable G] [MulAction G D]
    [TopologicalSpace D] [Plots D] [T2Space D] (hz : LocallyHolSeparated D)
    [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    [AddCommGroup M] [Module ℝ M]
    {X R : SchFT ℂ} [IsQuasiProjective R.π] [IrreducibleSpace R.X]
    (hn : ∀ x : R.X, IsDomain (R.X.Os x) ∧ IsIntegrallyClosed (R.X.Os x))
    {U : I → Set X.ratPt} {f : I → X.ratPt → D} (B : PeriodCoord G E M U f)
    (s t : R ⟶ X) (hos : IsOpenMap (s.pt : R.ratPt → X.ratPt))
    (hot : IsOpenMap (t.pt : R.ratPt → X.ratPt))
    (ho : ∀ i, IsOpen (U i))
    (hs : ∀ (g : G) (z : D), HolAt (fun d : D => g • d) z)
    (hf : ∀ k, chartContinuation G ((U k).domRestrict (f k)))
    (hh : ∀ k, ∀ y, HolAt ((U k).domRestrict (f k)) y)
    (orbit : ∀ i j (y : R.ratPt), s.pt y ∈ U i → t.pt y ∈ U j →
      ∃ g : G, g • f i (s.pt y) = f j (t.pt y)) :
    ∀ i j (r : R.ratPt), s.pt r ∈ U i → t.pt r ∈ U j →
      ∃ A, periodGerm B i j s.pt t.pt r A := by
  have := ret_ratPt_locallyPathConnected R
  intro i j r hi hj
  have hv : s.pt ⁻¹' U i ∩ t.pt ⁻¹' U j ∈ 𝓝 r :=
    (((ho i).preimage (s.hom.continuous_an s.over)).inter
      ((ho j).preimage (t.hom.continuous_an t.over))).mem_nhds ⟨hi,hj⟩
  obtain ⟨W,⟨hw,hr,hc⟩,hsub⟩ := (LocallyConnectedSpace.open_connected_basis r).mem_iff.mp hv
  let p : W → U i := fun y => ⟨s.pt y.val,(hsub y.property).1⟩
  let q : W → U j := fun y => ⟨t.pt y.val,(hsub y.property).2⟩
  have op {k : I} (l : W → U k) (m : R.ratPt → X.ratPt) (hm : IsOpenMap m)
      (he : ∀ y, (l y).val = m y.val) : IsOpenMap l := by
    intro V hV
    have eq : l '' V = Subtype.val ⁻¹' (m '' (Subtype.val '' V)) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨_,⟨y,hy,rfl⟩,(he y).symm⟩
      · rintro ⟨_,⟨y,hy,rfl⟩,hx⟩
        exact ⟨y,hy,Subtype.ext ((he y).trans hx)⟩
    rw [eq]
    exact (hm _ (hw.isOpenMap_subtype_val _ hV)).preimage continuous_subtype_val
  have := ret_ratPt_compact_local R
  have : BaireSpace W := hw.baireSpace
  exact period_local_hol hz hn B s.pt t.pt hw hc p q
    (op p s.pt hos fun _ => rfl) (op q t.pt hot fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hs hf hh
    (fun y => regAt_subtype.mpr ((s.regAt_pt y.val).comp regAt_subtype_val))
    (fun y => regAt_subtype.mpr ((t.regAt_pt y.val).comp regAt_subtype_val))
    (fun y => orbit i j y.val (hsub y.property).1 (hsub y.property).2) r hr

#print axioms period_orbit
end Positive


