import DengBoxTransport

/-! # The quotient basis and the metric splitting

The Hodge projection identifies the quotient basis of two consecutive
filtration spaces with a basis in the orthogonal splitting. This is a
pointwise linear statement, not a claim of holomorphic orthogonal projection.
-/
noncomputable section
open Filter Topology Metric Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng
open PathGeneration HodgeAdapter PolyDisc Higgs.Plucker
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {d : ℕ} {M : Model V} {p : ℤ}

/-- Kernel computation on the lower step, not on the ambient vector space. -/
theorem projected_zero_iff (B : Flag M) {v : V} (hv : v ∈ B.fil p) :
    B.Q p v = 0 ↔ v ∈ B.fil (p+1) := by
  rw [Flag.Q,sub_apply,B.P_eq hv,sub_eq_zero]
  exact ⟨fun h => h.symm ▸ B.P_mem (p+1) v,fun h => (B.P_eq h).symm⟩

/-- The lower-step section has a well-defined projection modulo the upper step. -/
theorem projected_eq_iff (B : Flag M) {v w : V} (hv : v ∈ B.fil p) (hw : w ∈ B.fil p) :
    B.Q p v = B.Q p w ↔ v - w ∈ B.fil (p+1) := by
  rw [← sub_eq_zero,← map_sub,projected_zero_iff B (Submodule.sub_mem _ hv hw)]

/-- Realize a quotient basis after an arbitrary change of ambient coordinates.
Both ranks may be zero; there is no implicit choice of complement at a boundary. -/
theorem projected_basis (B : Flag M) (g : W ≃ₗ[ℂ] V) {U L : Submodule ℂ W} {v : Fin d → W}
    (hl : ∀ u, u ∈ L ↔ g u ∈ B.fil p) (hu : ∀ u, u ∈ U ↔ g u ∈ B.fil (p+1))
    (hm : ∀ i, v i ∈ L) (hi : LinearIndependent ℂ (fun i => U.mkQ (v i)))
    (hs : Submodule.span ℂ (Set.range (fun i => U.mkQ (v i))) = L.map U.mkQ) :
    LinearIndependent ℂ (fun i => B.Q p (g (v i))) ∧
      Submodule.span ℂ (Set.range (fun i => B.Q p (g (v i)))) = B.grade p := by
  have hsum (c : Cn d) : (∑ i, c i • v i) ∈ L :=
    L.sum_mem fun i _ => L.smul_mem _ (hm i)
  constructor
  · refine Fintype.linearIndependent_iff.mpr fun c hc i => Fintype.linearIndependent_iff.mp hi c ?_ i
    have he : B.Q p (g (∑ i, c i • v i)) = 0 := by simpa only [map_sum,map_smul] using hc
    have hq : U.mkQ (∑ i, c i • v i) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr
      ((hu _).mpr ((projected_zero_iff B ((hl _).mp (hsum c))).mp he))
    simpa only [map_sum,map_smul] using hq
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩; exact B.Q_mem _ _
    · intro w hw
      obtain ⟨u,rfl⟩ := g.surjective w
      have hq : U.mkQ u ∈ Submodule.span ℂ (Set.range (fun i => U.mkQ (v i))) := by
        rw [hs]; exact ⟨u,(hl _).mpr hw.1,rfl⟩
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hq
      have he : U.mkQ (∑ i, c i • v i) = U.mkQ u := by simpa only [map_sum,map_smul] using hc
      have hu' := (hu _).mp ((Submodule.Quotient.eq U).mp he)
      rw [map_sub] at hu'
      have hproj := (projected_eq_iff B ((hl _).mp (hsum c)) hw.1).mpr hu'
      rw [Q_on_grade _ _ hw,ite_eq_left rfl] at hproj
      exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c,by simpa only [map_sum,map_smul] using hproj⟩

/-- Every smaller punctured polydisc pulls back to a smaller log box. -/
theorem smaller_logBox {n : ℕ} {A : Finset (Fin n)} {δ ρ : ℝ} (hδ : 0 < δ) (h : δ ≤ ρ) :
    logBox A δ ⊆ logBox A ρ := by
  intro z hz
  rw [← preimage_sncBox (hδ.trans_le h),Set.mem_preimage]
  have ht := logProjection_mem hδ hz
  exact fun i => ⟨(ht i).1.trans_le h,(ht i).2⟩

#print axioms projected_zero_iff
#print axioms projected_basis
#print axioms smaller_logBox
end Positive.Active.Deng
end
