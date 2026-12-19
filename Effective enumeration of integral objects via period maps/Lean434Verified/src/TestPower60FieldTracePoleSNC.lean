import TestPower60FieldTracePoleCohom
import TestPower60AntiModel
import OAI.NumberTheory.Transcendence.Geo.Smooth.Split

/-! Relate the order bound for the normalized trace to actual Cartier ideals.
No flatness, irreducible labels or chosen systems of local equations are needed. -/
noncomputable section
namespace Q478.Power60.FieldTrace
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Vojta.Geometry Q478.TheoremSeven.Cone55 Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

variable {X Y : ComplexVariety} {ι : Type*} [Fintype ι]

/-- Produce the Weil divisor of the specified section with the prescribed ideal. -/
lemma exists_cut_of_stalk {I : X.scheme.IdealSheafData} (hi : I.IsCartier)
    {T : X.scheme.Line} {t : X.scheme.Raw} (ht : T.Reg t)
    (eq : ∀ x, I.stalk x = Ideal.span {t x}) : ∃ W, Cut X W t I := by
  have ne (x) : t x ≠ 0 := nonZeroDivisors.ne_zero ((hi.principal x).of_le_span (eq x).le)
  obtain ⟨W,J,h⟩ := cut_of_regular_section (W := X) ht ne
  have e : J = I := ext_stalk fun x => (h.stalk x).trans (eq x).symm
  exact ⟨W,e ▸ h⟩

/-- At a height-one point at most one SNC label contributes, with colength one. -/
lemma snc_cut_le_one {D : ι → X.scheme.IdealSheafData} (hd : X.structural.SNC D)
    {W : WeilDivisor X.scheme} {t : X.scheme.Raw} (hw : Cut X W t (∏ i, D i))
    (P : PrimeDivisor X.scheme) : W P ≤ 1 := by
  classical
  rw [← hw.coeff P, colength_prod hd.isCartier]
  by_cases h : ∃ i, P.1 ∈ (D i).support
  · obtain ⟨i,hi⟩ := h
    have := hd.reduced_label i
    have hi' : (D i).colength P.1 = 1 :=
      colength_eq_one (((hd.isCartier i).maximal_iff hi).mpr P.2)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj =>
      colength_eq_zero.mpr (fun hj' => hj (hd.unique_of_coheight P.2 hj' hi))), hi']
    simp
  · rw [Finset.sum_eq_zero (fun i _ => colength_eq_zero.mpr (not_exists.mp h i))]
    simp

variable (p : Y.scheme ⟶ X.scheme) [IsDominant p] [Smooth X.structural]

/-- Compute the actual OAI pullback coefficient from the comapped Cartier ideal.
The local rational equation is the image of the cutting section at the centre. -/
lemma polePull_cut {T : X.scheme.Line} {t : X.scheme.Raw} (ht : T.Reg t)
    {W : WeilDivisor X.scheme} {I : X.scheme.IdealSheafData} (hw : Cut X W t I)
    (F : PrimeDivisor Y.scheme) :
    polePull p W F = (((I.comap p).colength F.1).toNat : ℚ) := by
  have ne (x) : t x ≠ 0 := nonZeroDivisors.ne_zero
    ((hw.cartier.principal x).of_le_span (hw.stalk x).le)
  obtain ⟨g,hg,val⟩ := models_of_cut (normal_of_smooth X.structural) ht ne hw
  obtain ⟨U,hx,hU⟩ := hg.charts (p F.1)
  have e : algebraMap (X.scheme.presheaf.stalk (p F.1)) X.scheme.functionField
      (t (p F.1)) = (g (p F.1)).val :=
    (inv_mul_cancel_right₀ (g (p F.1)).ne_zero _).symm.trans
      ((congrArg (· * (g (p F.1)).val) (val (p F.1))).trans (one_mul _))
  have hn := (map_ne_zero_iff _ (functionFieldPullback p).injective).mpr (g (p F.1)).ne_zero
  rw [← e, functionFieldPullback_stalk] at hn
  have hn' : p.stalkMap F.1 (t (p F.1)) ≠ 0 := fun hz => hn (by rw [hz, map_zero])
  rw [polePull_eq p W U (g (p F.1)) hU F hx, ← e, functionFieldPullback_stalk,
    ord_local Y F.1 F.2 hn', colength, stalk_comap, hw.stalk, Ideal.map_span,
    Set.image_singleton, Int.cast_natCast]
  rfl

/-- A single comap identity for the product gives the required inequality, with
coefficient `c` on the source and ramification exponent `m` on the base. -/
theorem poleBound_of_cartier_power {T : X.scheme.Line} {t : X.scheme.Raw} (ht : T.Reg t)
    {W : WeilDivisor X.scheme} {I : X.scheme.IdealSheafData} (hw : Cut X W t I)
    {J : Y.scheme.IdealSheafData} (hj : J.IsCartier) {m c : ℕ}
    (he : I.comap p = J ^ m) (hc : c < m)
    {A : WeilDivisor Y.scheme} {s : Y.scheme.Raw} (ha : Cut Y A s (J ^ c)) :
    PoleBound p A W m := by
  intro F
  rw [polePull_cut p ht hw F, he, ← ha.coeff F, hj.colength_pow, hj.colength_pow,
    ENat.toNat_mul, ENat.toNat_mul, ENat.toNat_natCast, ENat.toNat_natCast]
  push_cast
  have h : (c : ℚ) ≤ ((m - 1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_sub_one_of_lt hc
  calc
    _ ≤ (m : ℚ) * (((m - 1 : ℕ) : ℚ) * (J.colength F.1).toNat) := by gcongr
    _ = _ := by ring

#print axioms exists_cut_of_stalk
#print axioms snc_cut_le_one
#print axioms polePull_cut
#print axioms poleBound_of_cartier_power
end Q478.Power60.FieldTrace
