import TestPower60Branch

/-! # The torsion line of an adapted branch cover

Pull back the entire weighted ideal, not the reduced support.  The new
ideal is a power of a Cartier ideal by SNC on the source.  In particular,
division uses a non-zero-divisor at every stalk even on disconnected schemes.
No flatness of the given morphism is used here. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {X Y : Scheme.{0}} {ι : Type} [Fintype ι] {f : X ⟶ Sp ℂ}
    {D : ι → X.IdealSheafData} {b : ι → ℕ} {m : ℕ} {U : X.Line} {a : X.Raw}
    {p : Y ⟶ X} {E : ι → Y.IdealSheafData} {L : ι → Y.Line} {t : ι → Y.Raw}

/-- The product of the given labelled sections cuts out the weighted ideal. -/
lemma weighted_product (b : ι → ℕ) (st : ∀ i y, (E i).stalk y = Ideal.span {t i y}) :
    Weighted E b (∏ i, t i ^ b i) := by
  intro y
  rw [stalk_prod, Finset.prod_apply, ← Ideal.prod_span_singleton]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [stalk_pow, st, Ideal.span_singleton_pow, Pi.pow_apply]

/-- The order and multiplicities commute in the sheaf of ideals, before
passing to a stalk or choosing generators for any of the labels. -/
lemma Weighted.adapted (ha : Weighted D b a) (mult : ∀ i, (D i).comap p = E i ^ m) (y : Y) :
    ((∏ i, E i ^ b i) ^ m).stalk y = Ideal.span {p.rawMap a y} := by
  have eq : (∏ i, D i ^ b i).comap p = (∏ i, E i ^ b i) ^ m := by
    rw [comap_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [comap_pow, mult, ← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [← eq, stalk_comap, ha, Ideal.map_span, Set.image_singleton]
  rfl

/-- Given the same Cartier cut in two lines, divide the two actual sections.
Only the denominator needs to be known to be a non-zero-divisor. -/
lemma unit_quotient {M N : Y.Line} {s r : Y.Raw} {J : Y.IdealSheafData}
    (hc : J.IsCartier) (hs : M.Reg s) (hr : N.Reg r)
    (es : ∀ y, J.stalk y = Ideal.span {s y}) (er : ∀ y, J.stalk y = Ideal.span {r y}) :
    ∃ u : Y.Rawˣ, (M / N).Reg u.val ∧ u.val * r = s := by
  have nd (y : Y) : r y ∈ (Y.Os y)⁰ := (hc.principal y).of_le_span (er y).le
  choose u hu eu using fun y ↦ exists_unit_of_span_eq (nd y) ((er y).symm.trans (es y))
  have hunit : IsUnit (u : Y.Raw) := Pi.isUnit_iff.mpr hu
  have eq : u * r = s := funext eu
  refine ⟨hunit.unit, hr.div nd ?_, eq⟩
  rw [mul_div_cancel, mul_comm r, hunit.unit_spec, eq]
  exact hs

/-- The unit lives in the m-th power of the *specified* quotient line. The
identity is in raw sections, so a root of this unit corrects the original
product without any further choice of frame. -/
theorem Branch.torsion_unit (h : Branch f U m D b a) (snc : (p ≫ f).SNC E)
    (mult : ∀ i, (D i).comap p = E i ^ m)
    (st : ∀ i y, (E i).stalk y = Ideal.span {t i y}) (reg : ∀ i, (L i).Reg (t i)) :
    ∃ u : Y.Rawˣ, ((p.lineMap U / ∏ i, L i ^ b i) ^ m).Reg u.val ∧
      u.val * (∏ i, t i ^ b i) ^ m = p.rawMap a := by
  have hc : (∏ i, E i ^ b i).IsCartier := isCartier_prod fun i _ ↦ (snc.isCartier i).pow _
  have hr : (∏ i, L i ^ b i).Reg (∏ i, t i ^ b i) :=
    LineBundle.reg_prod (fun i _ ↦ (reg i).pow (b i))
  rw [div_pow, ← map_pow]
  refine unit_quotient (hc.pow m) (h.reg.pull p) (hr.pow m) (h.weighted.adapted mult) ?_
  intro y
  rw [stalk_pow, weighted_product b st y, Ideal.span_singleton_pow, Pi.pow_apply]

#check Branch.torsion_unit
#print axioms weighted_product
#print axioms Weighted.adapted
#print axioms unit_quotient
#print axioms Branch.torsion_unit
end Q478.Power60
