import TestPower60Branch
import TestTop60Transfer

/-! # Actual good pairs above an affine branch complement

In particular, the upstairs logarithmic divisor does NOT include the
auxiliary divisors in a covering construction. The entire preimage of the
original affine open is used. No connectedness or integrality is assumed. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo Q478.Top60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000
attribute [local irreducible] Cx.H Cx.Hom.H CxSh.sectionCx CxSh.god

variable {Z Y : Scheme.{0}} {ι : Type} {f : Z ⟶ Sp ℂ} {D : ι → Z.IdealSheafData}
    {V : Z.Opens} {m : ℕ} {U : Z.Line} {a : Z.Raw} {b : ι → ℕ}

/-- Use the specified projective scheme itself as the compactification. -/
def affinePair [IsProjective f] (snc : f.SNC D) (ha : IsAffineOpen V)
    (hc : ∀ x, x ∈ V ↔ ∀ i, x ∉ (D i).support) : SNC ℂ := by
  classical
  letI : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have := IsProjective.isProper f
  have : IsSFT f := {}
  have : IsAffine V.toScheme := ha
  have : IsSFT (V.ι ≫ f) := {}
  exact { bar := ⟨Z,f⟩
          Label := ι
          D := D
          snc := snc
          U := ⟨V.toScheme,V.ι ≫ f⟩
          j := ⟨V.ι,rfl⟩
          range := fun x ↦ by change x ∈ Set.range V.ι ↔ _; rw [V.range_ι]; exact hc x }

variable [Fintype ι] {p : Y ⟶ Z} {E : ι → Y.IdealSheafData}

lemma Branch.preimage (h : Branch f U m D b a) (mult : ∀ i, (D i).comap p = E i ^ m) (y : Y) :
    y ∈ p ⁻¹ᵁ Z.unitOpen a ↔ ∀ i, y ∉ (E i).support := by
  have hm : m ≠ 0 := (Nat.zero_lt_of_lt h.order).ne'
  change p y ∈ Z.unitOpen a ↔ _
  rw [h.complement]
  apply forall_congr'
  intro i
  rw [← support_pow (E i) m hm,← mult i,support_comap]
  rfl

/-- The labels are the actual reduced inverse images, not the nonreduced
scheme-theoretic inverse images. -/
def Branch.upstairs [IsFinite p] [IsProjective (p ≫ f)] (h : Branch f U m D b a)
    (snc : (p ≫ f).SNC E) (mult : ∀ i, (D i).comap p = E i ^ m) : SNC ℂ :=
  affinePair snc (h.affine.preimage p) (h.preimage mult)

variable [IsFinite p] [IsProjective (p ≫ f)] (h : Branch f U m D b a)
    (snc : (p ≫ f).SNC E) (mult : ∀ i, (D i).comap p = E i ^ m)
    [HodgeComparison] {d : ℕ}

/-- Vanishing on the actual covering scheme. Descent to the fractional
summand on Z is a separate assertion. -/
theorem Branch.log_vanish (hd : ∀ y, (p ≫ f).rdim y ≤ d) :
    (logForms (h.upstairs snc mult) d).Acyclic := by
  have : IsAffine (h.upstairs snc mult).U.X := h.affine.preimage p
  exact log_acyclic _ (RingHom.id ℂ) hd

theorem Branch.wedge_vanish (hd : ∀ y, (p ≫ f).rdim y ≤ d) :
    ∃ (L : Y.Line) (t : Y.Raw), L.Reg t ∧
      (∀ y, (∏ i, E i).stalk y = Ideal.span {t y}) ∧
      ((ordinaryWedge (h.upstairs snc mult) d).twist L).Acyclic := by
  obtain ⟨L,t,ht,e,he,_⟩ := compare_wedge (h.upstairs snc mult) (d := d) hd
  refine ⟨L,t,ht,?_,?_⟩
  · have eq : boundaryIdeal (h.upstairs snc mult) = ∏ i, E i := by
      apply congrArg (fun inst : Fintype ι ↦ ∏ i ∈ @Finset.univ ι inst, E i)
      exact Subsingleton.elim _ _
    rw [← eq]; exact he
  intro q hq
  exact @Function.Injective.subsingleton _ _ _
    (e.toHom.bijective_H (fun y ↦ (e y).bijective) q).injective (h.log_vanish snc mult hd q hq)

#print axioms affinePair
#print axioms Branch.preimage
#print axioms Branch.log_vanish
#print axioms Branch.wedge_vanish
end Q478.Power60
