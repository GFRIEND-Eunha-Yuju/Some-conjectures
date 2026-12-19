import GenusRealBridge40
import DengOmittedPatch

/-! Diagnostics only. No assumption is added to the proof of the sheet theorem. -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
open Higgs.Plucker Deng.GradeDet
set_option autoImplicit false
set_option maxRecDepth 4096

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
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
open Higgs.Plucker.Transverse Descent
open LocalFrames Deng.GradedFrame
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)
variable (x : D.Z.ratPt)
local notation "Iₓ" => r.generalChart h D x
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
local notation "aₓ" => (LinearEquiv.symm (Basis.equivFun (finBasis ℂ E₀)) : Cn (finrank ℂ E₀) ≃ₗ[ℂ] E₀)
open private axis_char_one from DengTopMetricFrame

/-- A positive weight is on a selected axis, and contradicts the test. -/
private theorem active_weight_obstruction (k : Fin (Iₓ).n) (χ : Character (Iₓ).m.transition)
    (hp : 0 < GeneralSNC.weight (χ.val (k.castAdd (Iₓ).C.dim))) :
    ((Iₓ).ι k).val ∈ D.boundary.selected ∧ ¬r.BoundaryMeridians h D x := by
  refine ⟨(r.crossing_weight_or_log h aₓ D (Iₓ).ι (Iₓ).C (Iₓ).m k).mpr
    ⟨χ, Or.inl hp⟩, fun hm ↦ ?_⟩
  have hu := (Iₓ).m.all_unipotent (r.boundary_unipotentAxes h D x hm)
  rw [axis_char_one hu χ] at hp
  simp [GeneralSNC.weight] at hp

#print axioms active_weight_obstruction

/-- A spectrum-level obstruction, not a claim that a particular global sheet has
this return. A real isometry can retain positive weight and fail the real
nilpotence test under *every* positive power, however deep the ramification. -/
private theorem rotation_obstruction :
    ∃ (z : ℂ) (T : Module.End ℝ ℂ), ‖z‖ = 1 ∧ (∀ v, T v = z * v) ∧
      (∀ v, ‖T v‖ = ‖v‖) ∧ ∀ n : ℕ, 0 < n →
        0 < GeneralSNC.weight (z ^ n) ∧ ¬IsNilpotent (T ^ n - 1) := by
  let u : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let z := Complex.exp ((Real.sqrt 2 : ℂ) * u)
  let T : Module.End ℝ ℂ := LinearMap.mul ℝ ℂ z
  have hu : u ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hz : ‖z‖ = 1 := by simp [z, u, Complex.norm_exp]
  refine ⟨z,T,hz,fun _ ↦ rfl,fun v ↦ ?_,fun n hn ↦ ?_⟩
  · change ‖z * v‖ = ‖v‖
    rw [norm_mul, hz, one_mul]
  have hne : z ^ n ≠ 1 := by
    intro he
    rw [show z = Complex.exp ((Real.sqrt 2 : ℂ) * u) from rfl, ← Complex.exp_nat_mul,
      ← mul_assoc, Complex.exp_eq_one_iff] at he
    obtain ⟨j,hj⟩ := he
    have hj' : (n : ℂ) * (Real.sqrt 2 : ℂ) = (j : ℂ) := mul_right_cancel₀ hu hj
    apply (irrational_sqrt_two.natCast_mul hn.ne').ne_int j
    exact_mod_cast hj'
  constructor
  · refine lt_of_le_of_ne (GeneralSNC.weight_range _).1 fun hw ↦ ?_
    have hturn := GeneralSNC.weight_turn (u := z ^ n) (by rw [norm_pow, hz, one_pow])
    rw [← hw, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero] at hturn
    exact hne hturn.symm
  · have hp (m : ℕ) (v : ℂ) : (T ^ m) v = z ^ m * v := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_assoc]
        rfl
    rintro ⟨k,hk⟩
    have hpow (m : ℕ) : ((T ^ n - 1) ^ m) 1 = (z ^ n - 1) ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, hp,
          Module.End.one_apply, pow_succ', sub_mul, one_mul]
    have h0 := hpow k
    rw [hk,LinearMap.zero_apply] at h0
    exact pow_ne_zero k (sub_ne_zero.mpr hne) h0.symm

#print axioms rotation_obstruction

/-- Passing to the endomorphism system of Lemma 4.1 need not kill this
obstruction either: on anti-linear endomorphisms the angle doubles. The
commutant of a central pointwise stabilizer is the full endomorphism space. -/
private theorem conjugation_obstruction :
    ∃ e : ℂ ≃ₗ[ℝ] ℂ, (∀ w, ‖e w‖ = ‖w‖) ∧
      ∀ n : ℕ, 0 < n → ¬IsNilpotent (e.conj.toLinearMap ^ n - 1) := by
  obtain ⟨z,T,hz,ht,hn,hp⟩ := rotation_obstruction
  have hzz : z * star z = 1 := by
    change z * (starRingEnd ℂ) z = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hb : Function.Bijective T := by
    constructor
    · intro v w hv
      rw [ht,ht] at hv
      exact mul_left_cancel₀ hz0 hv
    · exact fun w ↦ ⟨star z * w,by rw [ht,← mul_assoc,hzz,one_mul]⟩
  let e := LinearEquiv.ofBijective T hb
  refine ⟨e,hn,fun n hn' ↦ ?_⟩
  let f (v : ℂ) : Module.End ℝ ℂ := (LinearMap.mul ℝ ℂ v).comp Complex.conjAe.toLinearMap
  have hf (v w : ℂ) : f v w = v * star w := rfl
  have hsub (v w : ℂ) : f (v - w) = f v - f w := by
    ext x : 1
    rw [LinearMap.sub_apply,hf,hf,hf,sub_mul]
  have ha (v : ℂ) : e.conj.toLinearMap (f v) = f ((T ^ 2) v) := by
    ext x : 1
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,
      hf,hf,pow_two,Module.End.mul_apply,ht,ht]
    change T _ = _ * star (T y)
    rw [ht, ht, star_mul]
    calc
      _ = z * (v * star y) * (z * star z) := by rw [hzz,mul_one]
      _ = _ := by ring
  have ha' (m : ℕ) (v : ℂ) : (e.conj.toLinearMap ^ m) (f v) = f (((T ^ 2) ^ m) v) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',Module.End.mul_apply,ih,ha,pow_succ' (T ^ 2) m,Module.End.mul_apply]
  rintro ⟨k,hk⟩
  apply (hp (2 * n) (by omega)).2
  refine ⟨k,?_⟩
  ext v : 1
  have lift (m : ℕ) : ((e.conj.toLinearMap ^ n - 1) ^ m) (f v) = f (((T ^ (2 * n) - 1) ^ m) v) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',Module.End.mul_apply,ih,LinearMap.sub_apply,Module.End.one_apply,ha',
        pow_succ' (T ^ (2 * n) - 1) m,Module.End.mul_apply,LinearMap.sub_apply,
        Module.End.one_apply,pow_mul,hsub]
  have he := LinearMap.congr_fun (lift k) 1
  rw [hk,LinearMap.zero_apply,LinearMap.zero_apply,hf,star_one,mul_one] at he
  exact he.symm

#print axioms conjugation_obstruction
end SelectedFrame.Restriction
end Positive.Active
end
