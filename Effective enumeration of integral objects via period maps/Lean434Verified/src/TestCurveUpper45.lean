import TestSurface44

/-! # Section bounds on integral projective curves, including singular curves

A single complex point suffices for degree zero. For an effective line, cut by
its own section, retaining the entire zero scheme with its local lengths.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.Active.Deng.SatSingular.Surface44
attribute [local instance] IsProjective.isProper
variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π]

section Curve
variable [IsIntegral X] (dim : topologicalKrullDim X = 1)
include dim

/-- On a nonpositive degree line, evaluation at any one complex point is
injective. The point need not be an effective Cartier divisor. -/
theorem hd_le_one_of_degree_nonpos {L : X.Line} (hL : degree L ≤ 0) : hd π L ≤ 1 := by
  have : IsSFT π := by constructor
  let Y : SchFT ℂ := ⟨X, π⟩
  obtain ⟨p, _⟩ := SFT.exists_ratPt_mem (X := Y) (Set.univ_nonempty (α := X))
    isOpen_univ.isLocallyClosed
  have scalar (c : ℂ) : p.val.evalOs (π.spCoord c p.val.support) = c := by
    change p.val.eval (Y.π.spCoord c) = c
    rw [Scheme.Hom.eval_spCoord, p.property, Sp.toRingHom_pt, RingHom.id_apply]
  let e : Numerical.S π L.toMod →ₗ[ℂ] ℂ :=
    { toFun := fun s ↦ p.val.evalOs (s.app p.val.support ())
      map_add' := fun s t ↦ map_add p.val.evalOs (s.app p.val.support ()) (t.app p.val.support ())
      map_smul' := by
        intro c s
        let b : X.Os p.val.support := s.app p.val.support ()
        change p.val.evalOs (π.spCoord c p.val.support * b) = c * p.val.evalOs b
        rw [map_mul, scalar] }
  have hinj : Function.Injective e := by
    refine (injective_iff_map_eq_zero e).mpr ?_
    intro s hz
    let a : X.Raw := fun x ↦ s.app x ()
    have ha : L.Reg a := L.reg_sections s
    by_contra hne
    have hn : a ≠ 0 := by
      intro h
      apply hne
      apply Sheets.Hom.ext
      exact funext fun x ↦ funext fun _ ↦ congrFun h x
    have hu : ¬ IsUnit (a p.val.support) := fun h ↦ (h.map p.val.evalOs).ne_zero hz
    rw [degree_eq_zeros π dim ha hn] at hL
    exact hL.not_gt (Int.natCast_pos.mpr ((finiteZeros π dim.le ha hn).pos _ hu))
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at h
  change (Module.finrank ℂ (Numerical.S π L.toMod) : ℤ) ≤ 1
  exact_mod_cast h

/-- Sharp uniform upper bound with no smoothness, normality or genus input. -/
theorem hd_le_degree_add_one (L : X.Line) : hd π L ≤ max 0 (degree L + 1) := by
  by_cases h : 0 < hd π L
  · obtain ⟨s, hs, x, hx⟩ := (eff_iff_hd π).mpr h
    have hn : s ≠ 0 := fun he ↦ hx.ne_zero (congrFun he x)
    obtain ⟨Z, j, hj, hc⟩ := exists_cut_of_ne hs hn
    have hr := (hc.restriction π L).2.1
    rw [div_self', hc.hd_eq_zeros π dim.le, ← degree_eq_zeros π dim hs hn] at hr
    have hdeg := degree_mul π dim (1 : X.Line) 1
    rw [mul_one] at hdeg
    have h₁ := hd_le_one_of_degree_nonpos π dim (L := 1) (by omega)
    omega
  · exact (le_of_not_gt h).trans (le_max_left _ _)
end Curve

/-- Cost of peeling one fixed integral Cartier curve from an ambient line.
The ambient projective scheme is not required to be smooth or integral. -/
theorem hd_strip_le {t : Numerical.Test X} {B : X.Line} {s : X.Raw}
    (hc : Cut t.i B s) (L : X.Line) :
    hd π L - hd π (L / B) ≤ max 0 (degree (t.i.lineMap L) + 1) := by
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  have : IsProjective (t.i ≫ π) := IsProjective.comp ..
  exact (hc.restriction π L).2.1.trans (hd_le_degree_add_one (t.i ≫ π) t.dim _)

/-- Sum the costs in order, restricting the remaining line before each cut.
Repetitions are allowed; the theorem below pairs the lists by `Forall₂`. -/
def stripBound : X.Line → List (Numerical.Test X) → List X.Line → ℤ
  | L, t :: ts, B :: Bs => max 0 (degree (t.i.lineMap L) + 1) + stripBound (L / B) ts Bs
  | _, _, _ => 0

/-- Simultaneous bound for an ordered list of integral Cartier curves. -/
theorem hd_strip_list_le {ts : List (Numerical.Test X)} {Bs : List X.Line}
    (cuts : List.Forall₂ (fun (t : Numerical.Test X) B ↦ ∃ s, Cut t.i B s) ts Bs)
    (L : X.Line) : hd π L - hd π (L / Bs.prod) ≤ stripBound L ts Bs := by
  induction cuts generalizing L with
  | nil => simp [stripBound]
  | @cons t B us Ds cut _ ih =>
    obtain ⟨s, hc⟩ := cut
    rw [List.prod_cons, ← div_div, stripBound]
    have h := add_le_add (hd_strip_le π hc L) (ih (L / B))
    rwa [sub_add_sub_cancel] at h

#print axioms hd_le_one_of_degree_nonpos
#print axioms hd_le_degree_add_one
#print axioms hd_strip_le
#print axioms hd_strip_list_le
end Positive.Active.Deng.SatSingular.Surface44
end
