import DengSmoothMetric
import OAI.NumberTheory.Transcendence.Geo.An.Chow
import OAI.NumberTheory.Transcendence.Geo.An.ParamSmooth
import OAI.NumberTheory.Transcendence.Geo.An.CutOut
import OAI.NumberTheory.Transcendence.Geo.An.Algebraize

/-! # Algebraizing holomorphic lines and detecting positivity without choosing a gauge

On a smooth projective complex model it suffices to construct the holomorphic
line, rather than an algebraic line together with a *specified* identification.
Only high twists, Chow and coherent GAGA are used. Neither an integral
cohomology comparison nor a prescribed-curvature theorem is assumed. The
uniform generation estimate is transported across arbitrary holomorphic
isomorphisms. No assertion about extension across an SNC divisor is implicit.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng.AnalyticLine
open Higgs SmoothMetric
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] IsProjective.isProper CManifold.metrizableSpace_of_lindelof

/-- All the inputs to Chow for maps, including those for embeddings. -/
theorem chowMap : AlgebraizeMap :=
  @AlgebraizeMap.assemblyStep
    (@AlgebraizeEmbedding.assemblyStep SmoothChow.assemblyStep ParamSmooth.assemblyStep)

/-- Analytic generation is independent of a discontinuous trivialization. -/
theorem generated_iso {Y : Type} [TopologicalSpace Y] [Plots Y] {L M : HolLine Y}
    (e : L.Isomorphic M) (h : Generated L) : Generated M := by
  obtain ⟨u,rfl⟩ := e
  intro x
  obtain ⟨s,hs,hx⟩ := h x
  exact ⟨u.val * s, LineBundle.reg_principal_mul.mpr hs, (LineBundle.isUnit_apply u x).mul hx⟩

variable (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π]

/-- Algebraize by one sufficiently large hyperplane twist; no hypothesis on
any cohomology class or metric of the given analytic line. -/
theorem algebraize (L : HolLine (X.pt cxPt)) : ∃ M, (X.holLine cxPt M).Isomorphic L := by
  let : AlgebraizeMap := chowMap
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := X.π)
  obtain ⟨ω,hω⟩ := FS.reference (ι := ι)
  obtain ⟨hi,hm⟩ := FS_properties X cxPt i hω
  obtain ⟨n,hn⟩ := (high (kform X cxPt i ω) (frames L) _ hi hm).exists
  obtain ⟨M,hM⟩ := algebraize_generated X _ (generated_twist hn)
  refine ⟨M * ((i.lineMap (PSpace.O1 _)) ^ (n : ℤ))⁻¹, ?_⟩
  rw [map_mul, map_inv, map_zpow]
  exact (mul_inv_cancel_right L _) ▸ hM.mul (.refl _)

theorem algebraization : Algebraization where
  exists_line Y _ _ := algebraize Y
  reflects Y _ _ {L M} := by
    let : QC.GAGA := @QC.GAGA.assemblyStep RungeVanishing.assemblyStep
    exact iso_descent Y cxPt (by
      rw [cxPt, Sp.toRingHom_pt]
      exact fun x => ⟨x,rfl⟩) L M

/-- In particular two algebraic realizations of given analytic transition
functions are isomorphic already in the algebraic category. -/
theorem unique {L : HolLine (X.pt cxPt)} {A B : X.X.Line}
    (ha : (X.holLine cxPt A).Isomorphic L) (hb : (X.holLine cxPt B).Isomorphic L) :
    A.Isomorphic B := algebraization.reflects X (ha.trans hb.symm)

variable {L : HolLine (X.pt cxPt)} {A : X.X.Line} {ω : KForm (X.pt cxPt)}

/-- Different gauges for the analytic metric and the algebraic line are allowed. -/
theorem generated_of_iso_weak (e : (X.holLine cxPt A).Isomorphic L) (h : Weak L ω) :
    ∃ B : X.X.Line, ∀ n : ℕ, (B * A ^ n).GloballyGenerated := by
  let : QC.GAGA := @QC.GAGA.assemblyStep RungeVanishing.assemblyStep
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := X.π)
  obtain ⟨τ,hτ⟩ := FS.reference (ι := ι)
  obtain ⟨hi,hm⟩ := FS_properties X cxPt i hτ
  obtain ⟨m,hgen⟩ := uniform_generation (τ := kform X cxPt i τ) h hi hm
  refine ⟨(i.lineMap (PSpace.O1 _)) ^ m, fun n => gen_descent X cxPt ?_⟩
  rw [map_mul, map_pow, map_pow]
  exact generated_iso ((LineBundle.Isomorphic.refl _).mul (e.symm.pow n)) (hgen n)

variable [IsIntegral X.X]

theorem approximable_of_iso_weak (e : (X.holLine cxPt A).Isomorphic L) (h : Weak L ω) :
    Approximable A := by
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  have := quasiSeparatedSpace_of_quasiSeparated X.π
  obtain ⟨B,hB⟩ := generated_of_iso_weak X e h
  intro D hD s
  obtain ⟨k,hk,he⟩ := hD.exists_eff_div B
  refine ⟨2,by decide,k,hk,?_⟩
  have g := he.mul (hB (s * 2 * k)).eff
  rw [← mul_assoc, div_mul_cancel] at g
  rwa [mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]

theorem algebraize_weak (h : Weak L ω) :
    ∃ A, (X.holLine cxPt A).Isomorphic L ∧ Approximable A := by
  obtain ⟨A,e⟩ := algebraize X L
  exact ⟨A,e,approximable_of_iso_weak X e h⟩

#print axioms chowMap
#print axioms generated_iso
#print axioms algebraize
#print axioms algebraization
#print axioms unique
#print axioms generated_of_iso_weak
#print axioms approximable_of_iso_weak
#print axioms algebraize_weak
end Positive.Active.Deng.AnalyticLine
end
