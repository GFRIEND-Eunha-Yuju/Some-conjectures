import TestCurveUpper45
import TestMovableDiv45
import TestUnitClass45

/-! # Uniform cost of removing a fixed effective divisor

Keep the ordered list of actual cuts, including repetitions. The entire fixed error
is the cost of running those same cuts on the trivial line. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Positive.Active.Deng.SatSingular.StripCost45
open Surface44
attribute [local instance] IsProjective.isProper
variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π]
  {ts : List (Numerical.Test X)} {Bs : List X.Line} {B M : X.Line} {b : X.Raw}

/-- In particular the fixed cost at `N = 1` is nonnegative. -/
theorem stripBound_nonneg
    (cuts : List.Forall₂ (fun (t : Numerical.Test X) C ↦ ∃ s, Cut t.i C s) ts Bs)
    (N : X.Line) : 0 ≤ stripBound N ts Bs := by
  induction cuts generalizing N with
  | nil => simp [stripBound]
  | @cons t C us Ds _ _ ih => exact add_nonneg (le_max_left _ _) (ih (N / C))

include π in
/-- Separate the variable twist `L` from the running remainder `N`. No sign
condition is needed on either line, even on the curves in the list. -/
theorem stripBound_mul_le
    (cuts : List.Forall₂ (fun (t : Numerical.Test X) C ↦ ∃ s, Cut t.i C s) ts Bs)
    (L N : X.Line) : stripBound (L * N) ts Bs ≤
      (ts.map fun t ↦ max 0 (degree (t.i.lineMap L))).sum + stripBound N ts Bs := by
  induction cuts generalizing N with
  | nil => simp [stripBound]
  | @cons t C us Ds _ _ ih =>
    have := t.integral
    have := t.closed
    have := IsProjective.of_isClosedImmersion t.i
    have : IsProjective (t.i ≫ π) := IsProjective.comp ..
    have htail := ih (N / C)
    rw [stripBound, stripBound, List.map_cons, List.sum_cons, map_mul,
      degree_mul (t.i ≫ π) t.dim, mul_div_assoc]
    omega

section Fixed
variable (cuts : List.Forall₂ (fun (t : Numerical.Test X) C ↦ ∃ s, Cut t.i C s) ts Bs)
  (hB : B = Bs.prod * M) (hb : M.Reg b) (hu : ∀ x, IsUnit (b x))
include cuts hB hb hu

/-- Sign-free estimate with the individual positive parts, for any given decomposition. -/
theorem hd_strip_cost_max (L : X.Line) :
    hd π L - hd π (L / B) ≤
      (ts.map fun t ↦ max 0 (degree (t.i.lineMap L))).sum + stripBound 1 ts Bs := by
  rw [hB, ← div_div, UnitClass45.hd_div_of_unit π _ hb hu]
  refine (hd_strip_list_le π cuts L).trans ?_
  simpa only [mul_one] using stripBound_mul_le π cuts L 1

omit cuts hB hb hu in
private theorem sum_max_le {α : Type*} (l : List α) (f : α → ℤ) {e : ℤ} (he : 0 ≤ e)
    (h : ∀ t ∈ l, -e ≤ f t) :
    (l.map fun t ↦ max 0 (f t)).sum ≤ (l.map f).sum + (l.length : ℤ) * e := by
  induction l with
  | nil => simp
  | cons t us ih =>
    have ht := h t (by simp)
    have htail := ih (fun u hu ↦ h u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    omega

/-- A deficit of at most `e` on each listed curve costs at most `length * e`.
The fixed constant does not depend on `L` or `e`. -/
theorem hd_strip_cost_of_ge (L : X.Line) {e : ℤ} (he : 0 ≤ e)
    (hL : ∀ t ∈ ts, -e ≤ degree (t.i.lineMap L)) :
    hd π L - hd π (L / B) ≤ (ts.map fun t ↦ degree (t.i.lineMap L)).sum +
      stripBound 1 ts Bs + (ts.length : ℤ) * e := by
  have h := hd_strip_cost_max π cuts hB hb hu L
  have hsum := sum_max_le ts (fun t ↦ degree (t.i.lineMap L)) he hL
  omega

/-- Nonnegativity only on the support of the given decomposition suffices. -/
theorem hd_strip_cost (L : X.Line) (hL : ∀ t ∈ ts, 0 ≤ degree (t.i.lineMap L)) :
    hd π L - hd π (L / B) ≤ (ts.map fun t ↦ degree (t.i.lineMap L)).sum +
      stripBound 1 ts Bs := by
  simpa only [mul_zero, add_zero] using
    hd_strip_cost_of_ge π cuts hB hb hu L (e := 0) le_rfl (by simpa only [neg_zero] using hL)

/-- Existential interface with the prescribed curves, without choosing a new divisor. -/
theorem exists_strip_cost_of_cuts :
    ∃ c : ℤ, ∀ L : X.Line, (∀ t ∈ ts, 0 ≤ degree (t.i.lineMap L)) →
      hd π L - hd π (L / B) ≤ (ts.map fun t ↦ degree (t.i.lineMap L)).sum + c :=
  ⟨stripBound 1 ts Bs, hd_strip_cost π cuts hB hb hu⟩
end Fixed

/-- Choose actual integral Cartier components of an effective line once. The two
bounds share both the decomposition and a single nonnegative integer constant. -/
theorem exists_strip_cost [IsIntegral X] [Smooth π] (dim : topologicalKrullDim X = 2)
    (h : Eff B) :
    ∃ (ts : List (Numerical.Test X)) (Bs : List X.Line) (M : X.Line) (b : X.Raw),
      List.Forall₂ (fun (t : Numerical.Test X) C ↦ ∃ s, Cut t.i C s) ts Bs ∧
      B = Bs.prod * M ∧ M.Reg b ∧ (∀ x, IsUnit (b x)) ∧
      ∃ c : ℤ, 0 ≤ c ∧
        (∀ L : X.Line, (∀ t ∈ ts, 0 ≤ degree (t.i.lineMap L)) →
          hd π L - hd π (L / B) ≤ (ts.map fun t ↦ degree (t.i.lineMap L)).sum + c) ∧
        ∀ (L : X.Line) (e : ℤ), 0 ≤ e → (∀ t ∈ ts, -e ≤ degree (t.i.lineMap L)) →
          hd π L - hd π (L / B) ≤ (ts.map fun t ↦ degree (t.i.lineMap L)).sum + c +
            (ts.length : ℤ) * e := by
  obtain ⟨a, ha, x, hx⟩ := h
  have hn : a ≠ 0 := fun he ↦ hx.ne_zero (congrFun he x)
  obtain ⟨l, M, b, hB, hb, hu, hc⟩ := MovableDiv45.section_decomposition π dim ha hn
  have cuts : List.Forall₂ (fun (t : Numerical.Test X) C ↦ ∃ s, Cut t.i C s)
      (l.map Prod.fst) (l.map Prod.snd) := by
    clear hB
    induction l with
    | nil => exact .nil
    | cons p ps ih =>
      exact .cons (hc p (by simp)).1 (ih (fun q hq ↦ hc q (List.mem_cons_of_mem _ hq)))
  exact ⟨_, _, M, b, cuts, hB, hb, hu, _, stripBound_nonneg cuts 1,
    hd_strip_cost π cuts hB hb hu, fun L e ↦ hd_strip_cost_of_ge π cuts hB hb hu L⟩

#print axioms hd_strip_cost_max
#print axioms hd_strip_cost_of_ge
#print axioms hd_strip_cost
#print axioms exists_strip_cost_of_cuts
#print axioms exists_strip_cost
end Positive.Active.Deng.SatSingular.StripCost45
end
