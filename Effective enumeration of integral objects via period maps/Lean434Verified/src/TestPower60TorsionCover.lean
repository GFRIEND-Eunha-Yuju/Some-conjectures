import TestPower60Torsion
import TestPower60CyclicCover

/-! # Kill the torsion by taking just the unit root

The representing object is supplied by `Cyclic.exists_root_cover`. The same
universal root trivializes the quotient, identifies the two lines by a
specific scale and corrects the product of the labelled sections. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {X Y Z : Scheme.{0}} {p : Y ⟶ X} {q : Z ⟶ Y} {m : ℕ}
    {M N : Y.Line} {u : Y.Rawˣ} {v : Z.Raw} {r : Y.Raw} {a : X.Raw} {U : X.Line}

/-- A root of a unit is a unit over any base, and hence is a frame of
precisely the pullback of the input line. -/
lemma Cyclic.Represents.unit_frame (rep : Cyclic.Represents M m u.val q v) (hm : 0 < m) :
    ∃ w : Z.Rawˣ, w.val = v ∧ q.lineMap M = Z.principalLine w := by
  have hv : IsUnit v := (isUnit_pow_iff hm.ne').mp (by rw [rep.root.pow]; exact u.isUnit.map q.rawMap)
  have hr : (q.lineMap M).Reg hv.unit.val := rep.root.reg
  exact ⟨hv.unit, hv.unit_spec, hr.eq_principalLine⟩

/-- The scale that identifies the two pulled-back lines also gives an
actual m-th root of the original section, not just of its ideal. -/
theorem Cyclic.Represents.correct_product
    (rep : Cyclic.Represents (p.lineMap U / N) m u.val q v) (hm : 0 < m)
    (reg : N.Reg r) (eq : u.val * r ^ m = p.rawMap a) :
    ∃ w : Z.Rawˣ, w.val = v ∧
      Z.principalLine w * q.lineMap N = (q ≫ p).lineMap U ∧
      Cyclic.Root U m a (q ≫ p) (w.val * q.rawMap r) := by
  obtain ⟨w, hw, line⟩ := rep.unit_frame hm
  have iso : Z.principalLine w * q.lineMap N = (q ≫ p).lineMap U := by
    rw [← line, map_div, div_mul_cancel, Scheme.Hom.comp_lineMap]; rfl
  refine ⟨w, hw, iso, ?_, ?_⟩
  · rw [← iso, LineBundle.reg_principalLine_mul]
    exact reg.pull q
  · rw [hw, mul_pow, rep.root.pow, ← map_pow, ← map_mul, eq, Scheme.Hom.comp_rawMap]; rfl

/-- Pull back prescribed section equations through any morphism and
multiply by a raw unit. No integrality or flatness is needed. -/
lemma Weighted.pull_unit {ι : Type} [Fintype ι] {E : ι → Y.IdealSheafData} {b : ι → ℕ}
    (hr : Weighted E b r) (q : Z ⟶ Y) (w : Z.Rawˣ) :
    Weighted (fun i ↦ (E i).comap q) b (w.val * q.rawMap r) := by
  intro z
  have eq : (∏ i, E i ^ b i).comap q = ∏ i, (E i).comap q ^ b i := by
    simp only [comap_prod, comap_pow]
  rw [← eq, stalk_comap, hr, Ideal.map_span, Set.image_singleton, Pi.mul_apply,
    Ideal.span_singleton_mul_left_unit (Pi.isUnit_iff.mp w.isUnit z)]
  rfl

variable {ι : Type} [Fintype ι] {f : X ⟶ Sp ℂ} {b : ι → ℕ} {D : ι → X.IdealSheafData}
    {E : ι → Y.IdealSheafData} {L : ι → Y.Line} {t : ι → Y.Raw}

/-- The same finite flat surjection kills the torsion and produces a root
with multiplicities b, rather than m*b, on the actual inverse images. -/
theorem Branch.torsion_cover (h : Branch f U m D b a) (snc : (p ≫ f).SNC E)
    (mult : ∀ i, (D i).comap p = E i ^ m)
    (st : ∀ i y, (E i).stalk y = Ideal.span {t i y}) (reg : ∀ i, (L i).Reg (t i)) :
    ∃ u : Y.Rawˣ, ((p.lineMap U / ∏ i, L i ^ b i) ^ m).Reg u.val ∧
      u.val * (∏ i, t i ^ b i) ^ m = p.rawMap a ∧
      ∃ (Z : Scheme.{0}) (q : Z ⟶ Y) (w : Z.Rawˣ), IsFinite q ∧ Flat q ∧ Surjective q ∧
        Cyclic.Represents (p.lineMap U / ∏ i, L i ^ b i) m u.val q w.val ∧
        Z.principalLine w * q.lineMap (∏ i, L i ^ b i) = (q ≫ p).lineMap U ∧
        Cyclic.Root U m a (q ≫ p) (w.val * q.rawMap (∏ i, t i ^ b i)) ∧
        Weighted (fun i ↦ (E i).comap q) b (w.val * q.rawMap (∏ i, t i ^ b i)) := by
  have hm := Nat.zero_lt_of_lt h.order
  obtain ⟨u, hu, eq⟩ := h.torsion_unit snc mult st reg
  obtain ⟨Z, q, v, rep, cover⟩ := Cyclic.exists_root_cover hu
  obtain ⟨fin, flat, surj⟩ := cover hm
  have hr : (∏ i, L i ^ b i).Reg (∏ i, t i ^ b i) :=
    LineBundle.reg_prod (fun i _ ↦ (reg i).pow (b i))
  obtain ⟨w, hw, iso, root⟩ := rep.correct_product hm hr eq
  exact ⟨u, hu, eq, Z, q, w, fin, flat, surj, hw.symm ▸ rep, iso, root,
    (weighted_product b st).pull_unit q w⟩

#check Branch.torsion_cover
#print axioms Cyclic.Represents.unit_frame
#print axioms Cyclic.Represents.correct_product
#print axioms Weighted.pull_unit
#print axioms Branch.torsion_cover
end Q478.Power60
