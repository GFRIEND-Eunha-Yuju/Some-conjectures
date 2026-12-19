import TestPower60Deep
import TestKodaira60Relative

/-! A detecting stratum above a vertical prime has dimension at least the
cohomological degree.  No positivity or numerical triviality is needed. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

lemma degree_le_of_projective {Z : Scheme.{0}} [NoetherianSpace Z]
    (f : Z ⟶ Sp ℂ) [IsProjective f] {N : ModSh.{0,0,0} Z.𝒪} (hn : N.QC)
    {j : ℕ} {a : N.H j} (ha : a ≠ 0) : (j : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
  by_contra! lt
  have hd (z : Z) (_ : IsClosed ({f z} : Set (Sp ℂ))) : Order.height z < j :=
    WithBot.coe_lt_coe.mp ((Scheme.height_le_dim z).trans_lt lt)
  exact ha ((Kodaira60.relative_vanishing f hd hn j le_rfl).elim _ _)

variable {W : ComplexVariety} [Smooth W.structural] {hw : W.IsNormal}
    {R : WeilDivisor W.scheme} {j : ℕ} {c : (divMod W hw R).H j}
    {S : Finset (PrimeDivisor W.scheme)} {F : ↥S} {s : Set ↥S}

lemma Deep.degree (h : Deep W hw R j c S F s) :
    (j : WithBot ℕ∞) ≤ topologicalKrullDim (multiIdeal (centres S) s).subscheme ∧
    ((j + Nat.card s : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim W.scheme := by
  let i := multiInclusion (centres S) s
  obtain ⟨_,_,ha,proj,_,_,d,_⟩ := h
  have hv : (divMod W hw R).VB := fun y ↦ (line W hw R (smooth_equation W R) y).vbAt
  have hn := (i.map𝒪.isBC_unitMod (divMod W hw R)).qc hv.fp.qc
  have := i.isClosedEmbedding.isInducing.noetherianSpace
  have bound := degree_le_of_projective (i ≫ W.structural) hn ha
  refine ⟨bound,?_⟩
  rw [Nat.cast_add,← d]
  exact add_le_add bound le_rfl

#print axioms degree_le_of_projective
#print axioms Deep.degree
end Q478.Power60
