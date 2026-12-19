import TestFixedLoss45
import TestStripCost45
import TestDualIso45

/-! A single effective multiple controls every fixed curve of a strictly
positive line. The constant in the estimate is independent of the curve
and its multiplicity; only the starting index may vary with the twist. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng.SatSingular.FixedLoss45
open Surface44 DualCurve45
attribute [local instance] IsProjective.isProper
variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π] [IsIntegral X]
  (dim : topologicalKrullDim X = 2) {D C B : X.Line}
include π dim

private theorem sum_inter {ts : List (Numerical.Test X)} {Bs : List X.Line}
    (hc : List.Forall₂ (fun (t : Numerical.Test X) C ↦ ∃ s, Cut t.i C s) ts Bs) (L : X.Line) :
    ((ts.map fun t ↦ degree (t.i.lineMap L)).sum : ℤ) =
      pair π dim (numClass Bs.prod) (numClass L) := by
  induction hc with
  | nil => simp [numClass_one π]
  | @cons t B ts Bs h _ ih =>
    obtain ⟨s,hs⟩ := h
    rw [List.map_cons,List.sum_cons,Int.cast_add,List.prod_cons,numClass_mul π,
      map_add,LinearMap.add_apply,pair_cut π dim hs,ih]
    rfl

/-- A ray can start arbitrarily far outside the nef cone. Only its eventual
intersection with the finitely many curves of one fixed slice matters. -/
theorem eventual_cost (hD : ∀ t : Numerical.Test X, 0 < ev t (numClass D)) (hB : Eff B) :
    ∃ c : ℝ, ∀ P : X.Line, ∀ᶠ n : ℕ in atTop,
      (hd π (D^n / P) : ℝ) - hd π (D^n / P / B) ≤
        pair π dim (numClass B) (numClass (D^n / P)) + c := by
  obtain ⟨ts,Bs,M,b,hc,hBM,hb,hu,c,_,cost,_⟩ := StripCost45.exists_strip_cost π dim hB
  refine ⟨c,fun P ↦ ?_⟩
  have good : ∀ᶠ n : ℕ in atTop, ∀ t ∈ ts, 0 ≤ degree (t.i.lineMap (D^n / P)) := by
    apply (eventually_all_finite ts.finite_toSet).mpr
    intro t _
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (ev t (numClass P) / ev t (numClass D)))] with n hn
    have h : 0 ≤ ev t (numClass (D^n / P)) := by
      rw [numClass_div π,numClass_pow π,← Nat.cast_smul_eq_nsmul ℝ,map_sub,map_smul,
        smul_eq_mul,sub_nonneg]
      exact (div_le_iff₀ (hD t)).mp hn
    change 0 ≤ (degree (t.i.lineMap (D^n / P)) : ℝ) at h; exact_mod_cast h
  filter_upwards [good] with n hn
  have e : numClass B = numClass Bs.prod := by
    rw [hBM,numClass_mul π,UnitClass45.numClass_eq_zero_of_unit π hb hu,add_zero]
  rw [e,← sum_inter π dim hc]
  exact_mod_cast cost _ hn

/-- A uniform bound for the multiplicity of a given fixed component. -/
theorem loss_of_effective_power (hD : ∀ t : Numerical.Test X, 0 < ev t (numClass D))
    {k : ℕ} (hk : 0 < k) (he : Eff (D^k))
    {c : ℝ} (low : ∀ n : ℕ, pair π dim (numClass D) (numClass D) * (n:ℝ)^2 ≤
      2 * (hd π (D^n):ℝ) + c * ((n:ℝ) + 1))
    {t : Numerical.Test X} {s : X.Raw} (hc : Cut t.i C s) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n : ℕ in atTop, hd π (D^n / C^m) < hd π (D^n) := by
  obtain ⟨b,hb⟩ := eventual_cost π dim hD he
  have cost (m : ℕ) : ∀ᶠ n : ℕ in atTop,
      (hd π (D^(n+k) / C^m):ℝ) - hd π (D^n / C^m) ≤
      (((n+k:ℕ):ℝ)*pair π dim (numClass D) (numClass D) - (m:ℝ)*ev t (numClass D)) * (k:ℝ) + b := by
    filter_upwards [(tendsto_add_atTop_nat k).eventually (hb (C^m))] with n hn
    rw [show D^(n+k) / C^m / D^k = D^n / C^m by rw [pow_add, div_right_comm, mul_div_cancel_right]] at hn
    rw [numClass_div π, numClass_pow π, numClass_pow π, numClass_pow π,
      ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      map_smul,LinearMap.smul_apply,map_sub,map_smul,map_smul,pair_symm π dim (numClass D) (numClass C),
      pair_cut π dim hc,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hn
    rwa [mul_comm _ (k:ℝ)]
  obtain ⟨m,hm,h⟩ := fixed_loss (g := fun m n ↦ (hd π (D^n / C^m):ℝ))
    (f := fun n ↦ (hd π (D^n):ℝ)) hk (hD t) low cost
  exact ⟨m,hm,h.mono fun _ h ↦ Int.cast_lt.mp h⟩

#print axioms loss_of_effective_power
end Positive.Active.Deng.SatSingular.FixedLoss45
end
