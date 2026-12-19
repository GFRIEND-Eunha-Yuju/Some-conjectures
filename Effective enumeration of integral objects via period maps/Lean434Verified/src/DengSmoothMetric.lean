import DengImageDet
import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Canonical
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Sections
import OAI.NumberTheory.Transcendence.Geo.Analytic.RungeVanishing
import OAI.NumberTheory.Transcendence.Geo.QC.GAGAProof

/-! # From smooth curvature bounds to a bound on the contraction image

The metric belongs to an actual analytified algebraic **line**. The line
receiving the exterior map is `L`, so the semipositive direction is `L⁻¹`.
One fixed hyperplane twist suffices for all powers, even if the metrics vary
with the error. Kodaira generation is analytic; coherent GAGA and removal of
the fixed twist give the algebraic approximation used by `KernelBound`.
No smooth extension of a metric from the open locus is asserted here.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng
open Higgs
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace SmoothMetric
section Analytic
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
  {η : Form Y} {L H : HolLine Y}

/-- The weak inequality on tangent vectors, with the same `v, J v` sign
as OAI's strictly positive forms. Reality and type follow from the metric. -/
def Semipositive (η : Form Y) : Prop :=
  ∀ ⦃n : ℕ⦄ (e : Chart Y (Cn n)) (z : Cn n), z ∈ e.target →
    ∀ v, v ≠ 0 → 0 ≤ (flat (η.eval e.symm z) v v).re

/-- Metrics on the same line, not just unrelated closed forms. The fixed
background Kähler form need not come from a projective embedding. -/
def Weak (L : HolLine Y) (ω : KForm Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η, (frames L).HasMetric η ∧ Above η ω (-ε)

theorem weak_of_semipositive (h : (frames L).HasMetric η) (hp : Semipositive η)
    (ω : KForm Y) : Weak L ω := by
  intro ε hε
  refine ⟨η, h, ?_⟩
  change Strict (η - (↑(-ε) : ℂ) • ω.form)
  rw [Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
  apply strict_of_cover (h.choose_spec.curvature.add ((curvature_kform ω).smul ε))
  intro x
  obtain ⟨n,e,hx⟩ := CManifold.exists_dim x
  refine ⟨n,e,hx,?_⟩
  intro v hv
  have h₁ := hp e (e x) (e.map_source hx) v hv
  have h₂ := posCone_of (((strict_kform ω).smul hε) e (e x) (e.map_source hx)) v hv
  rw [Form.eval_add, flat_apply, map_add, Complex.add_re, ← flat_apply, ← flat_apply]
  exact add_pos_of_nonneg_of_pos h₁ h₂

/-- Inverting the analytic line reverses the curvature. Every frame of the
inverse comes from an inverse frame, not just a chosen trivializing cover. -/
theorem inverse (h : (frames L).HasMetric η) : (frames L⁻¹).HasMetric (-η) := by
  have g := h.zpow (-1)
  rw [Int.cast_neg, Int.cast_one, neg_one_smul] at g
  obtain ⟨φ,hφ⟩ := g
  refine ⟨φ, ?_⟩
  rintro x _ ⟨u,hu,rfl⟩
  refine hφ x _ ⟨_, ⟨u⁻¹, by simpa only [inv_inv] using hu.inv, rfl⟩, ?_⟩
  rw [vals_inv]
  funext y
  simp

private theorem scaled {ω : KForm Y} (h : Weak L ω) (n : ℕ) :
    ∃ η, (frames L).HasMetric η ∧ Strict ((n : ℂ) • η + ω.form) := by
  by_cases hn : n = 0
  · obtain ⟨η,hm,_⟩ := h 1 one_pos
    exact ⟨η,hm,by simpa only [hn,Nat.cast_zero,zero_smul,zero_add] using strict_kform ω⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨η,hm,hp⟩ := h (n : ℝ)⁻¹ (inv_pos.mpr hn')
  have p : Strict (η - (↑(-(n : ℝ)⁻¹) : ℂ) • ω.form) := @hp
  have q := p.smul hn'
  rw [Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_natCast, neg_smul,
    sub_neg_eq_add, smul_add, smul_inv_smul₀ (by exact_mod_cast hn : (n : ℂ) ≠ 0)] at q
  exact ⟨η,hm,q⟩

omit [CManifold Y] in
/-- Kodaira uses products of frame families. Local units realize those
frames in the actual line, so the generated sections descend via GAGA. -/
private theorem generated_product (a b : ℤ)
    (h : GeneratedTwist (((frames H).zpow a).tensor ((frames L).zpow b)) (frames H) (-1)) :
    Generated ((H ^ a * L ^ b) * H ^ (-1 : ℤ)) := by
  intro x
  obtain ⟨f,hx,hf⟩ := h x
  suffices ∃ s, ((H ^ a * L ^ b) * H ^ (-1 : ℤ)).Reg s ∧ vals s = f by
    obtain ⟨s,hs,rfl⟩ := this
    exact ⟨s,hs,vals_isUnit.mp hx⟩
  apply exists_vals_of_holAt
  intro y
  obtain ⟨u,hu⟩ := H.exists_frame y
  obtain ⟨v,hv⟩ := L.exists_frame y
  refine ⟨(u ^ a * v ^ b) * u ^ (-1 : ℤ), ((hu.zpow a).mul (hv.zpow b)).mul (hu.zpow _), ?_⟩
  simp only [Units.val_mul, map_mul, vals_zpow]
  exact hf y _ _ ⟨_,_,⟨_,⟨u,hu,rfl⟩,rfl⟩,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩ ⟨u,hu,rfl⟩

variable [T2Space Y] [CompactSpace Y]

/-- The generation threshold and the cost of changing the background form
are paid once, before choosing `n`. The extra `+1` pays the `-1` in Kodaira. -/
theorem uniform_generation {ω τ : KForm Y} (h : Weak L ω)
    (hi : (frames H).Isolates) (href : (frames H).HasMetric τ.form) :
    ∃ m : ℕ, ∀ n : ℕ, Generated (H ^ m * L ^ n) := by
  obtain ⟨C,hC⟩ := exists_bound τ
  obtain ⟨r,hr⟩ := strict_large τ ((curvature_kform ω).smul (-1))
  obtain ⟨m,hm⟩ := exists_nat_gt (C + r)
  refine ⟨m, fun n => ?_⟩
  obtain ⟨η,hη,p⟩ := scaled h n
  have hpos : 0 < (↑(m+1 : ℕ) : ℝ) - C - r := by push_cast; linarith
  have q := (p.add hr).add ((strict_kform τ).smul hpos)
  have met := (href.zpow (↑(m+1 : ℕ))).tensor (hη.zpow n)
  have hg : GeneratedTwist (((frames H).zpow (↑(m+1 : ℕ))).tensor ((frames L).zpow n))
      (frames H) (-1) := by
    refine hC _ _ hi href _ met.choose_spec.curvature met ?_
    change Strict _
    convert q using 1
    push_cast
    module
  have ht := generated_product _ _ hg
  rw [zpow_natCast, zpow_natCast, zpow_neg, zpow_one, pow_succ,
    mul_right_comm (H ^ m * H) (L ^ n), mul_inv_cancel_right] at ht
  exact ht
end Analytic

section Algebraic
variable {k : Type} [Field k] (X : SchFT k) [Smooth X.π] [IsProjective X.π]
    (s : (Sp k).pt ℂ) {L : X.X.Line}

/-- Algebraic global generation with *one* twist. GAGA is proved by the
Runge-vanishing assembly, not an extra input to this theorem. -/
theorem generated_of_weak {ω : KForm (X.pt s)} (h : Weak (X.holLine s L) ω) :
    ∃ B : X.X.Line, ∀ n : ℕ, (B * L ^ n).GloballyGenerated := by
  let : QC.GAGA := @QC.GAGA.assemblyStep RungeVanishing.assemblyStep
  have := IsProjective.isProper X.π
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := X.π)
  obtain ⟨τ,hτ⟩ := FS.reference (ι := ι)
  obtain ⟨hi,hm⟩ := FS_properties X s i hτ
  obtain ⟨m,hgen⟩ := uniform_generation (τ := kform X s i τ) h hi hm
  refine ⟨(i.lineMap (PSpace.O1 _)) ^ m, fun n => gen_descent X s ?_⟩
  rw [map_mul, map_pow, map_pow]
  exact hgen n

variable [IsIntegral X.X]

/-- Absorb the fixed twist into the big test line, then take the matching
power `n = s' * 2 * k`. No effectivity of the unperturbed line is inferred. -/
theorem approximable_of_weak {ω : KForm (X.pt s)} (h : Weak (X.holLine s L) ω) :
    Approximable L := by
  have := IsProjective.isProper X.π
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  have := quasiSeparatedSpace_of_quasiSeparated X.π
  obtain ⟨B,hB⟩ := generated_of_weak X s h
  intro A hA s'
  obtain ⟨k,hk,he⟩ := hA.exists_eff_div B
  refine ⟨2, by decide, k, hk, ?_⟩
  have g := he.mul (hB (s' * 2 * k)).eff
  rw [← mul_assoc, div_mul_cancel] at g
  rwa [mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]

theorem approximable_of_semipositive {η : Form (X.pt s)}
    (h : (frames (X.holLine s L)).HasMetric η) (hp : Semipositive η) :
    Approximable L := by
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := X.π)
  obtain ⟨τ,_⟩ := FS.reference (ι := ι)
  exact approximable_of_weak X s (weak_of_semipositive h hp (kform X s i τ))

/-- Sign for an exterior *target*: its curvature must be nonpositive. -/
theorem approximable_inv_of_seminegative {η : Form (X.pt s)}
    (h : (frames (X.holLine s L)).HasMetric η) (hp : Semipositive (-η)) :
    Approximable L⁻¹ := by
  apply approximable_of_semipositive X s _ hp
  rw [map_inv]
  exact inverse h

variable {K : ModSh.{0,0,0} X.X.𝒪} {r : ℕ}

/-- No local freeness of `K` (in particular of the contraction image). -/
theorem bound_of_weak_dual (f : (K.exterior r).Hom L.toMod) (hf : f ≠ 0)
    {ω : KForm (X.pt s)} (h : Weak (X.holLine s L⁻¹) ω) : KernelBound K r :=
  KernelBound.of_exterior_map f hf (approximable_of_weak X s h)

theorem bound_of_seminegative (f : (K.exterior r).Hom L.toMod) (hf : f ≠ 0)
    {η : Form (X.pt s)} (h : (frames (X.holLine s L)).HasMetric η)
    (hp : Semipositive (-η)) : KernelBound K r :=
  KernelBound.of_exterior_map f hf (approximable_inv_of_seminegative X s h hp)
end Algebraic
end SmoothMetric

/-- On the actual image the weak bound is only needed on the dual of the
line receiving the determinant map, not on the ambient Higgs kernel. -/
theorem big_of_slice_weak_dual (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π] [IsIntegral X.X]
    {H L : X.X.Line} {K : ModSh.{0,0,0} X.X.𝒪} {k : ℕ}
    (hM : (power (cotangent X.π) k).VB)
    (u : H.toMod.Hom (K.tensor (power (cotangent X.π) k)))
    (hH : Big H) {a : H.toMod (genericPoint X.X)} (ha : u (genericPoint X.X) a ≠ 0)
    (f : ((sliceSheaf hM u).exterior (sliceRank hM u)).Hom L.toMod) (hf : f ≠ 0)
    {ω : KForm (X.pt cxPt)} (h : SmoothMetric.Weak (X.holLine cxPt L⁻¹) ω) :
    Big (canonical X.π) :=
  big_of_slice_bound hM u hH ha (SmoothMetric.bound_of_weak_dual X cxPt f hf h)

#print axioms SmoothMetric.weak_of_semipositive
#print axioms SmoothMetric.inverse
#print axioms SmoothMetric.uniform_generation
#print axioms SmoothMetric.generated_of_weak
#print axioms SmoothMetric.approximable_of_weak
#print axioms SmoothMetric.approximable_of_semipositive
#print axioms SmoothMetric.approximable_inv_of_seminegative
#print axioms SmoothMetric.bound_of_weak_dual
#print axioms SmoothMetric.bound_of_seminegative
#print axioms big_of_slice_weak_dual
end Positive.Active.Deng
end
