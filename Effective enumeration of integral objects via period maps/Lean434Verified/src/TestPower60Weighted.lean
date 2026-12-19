import TestPower60AntiStratum
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-! # Combining the two actual sections into one ramification datum
A new transverse section occurs with multiplicity one; the old multiplicities
are scaled by n, while the root order becomes m*n. No reduced replacement
is made in the equality of ideal sheaves. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000
open scoped Classical

variable {Z : Scheme.{0}} {ι : Type} [Fintype ι] {π : Z ⟶ Sp ℂ}
  {D : ι → Z.IdealSheafData} {b : ι → ℕ} {m n : ℕ} {a t : Z.Raw}
  {I A U : Z.Line} {J : Z.IdealSheafData}

/-- This includes the entire ideal, not only the support. -/
def Weighted (D : ι → Z.IdealSheafData) (b : ι → ℕ) (a : Z.Raw) : Prop :=
  ∀ x, (∏ i, D i ^ b i).stalk x = Ideal.span {a x}

lemma Weighted.unit_iff (ha : Weighted D b a) (hb : ∀ i, 0 < b i) (x : Z) :
    IsUnit (a x) ↔ ∀ i, x ∉ (D i).support := by
  rw [← Ideal.span_singleton_eq_top,← ha x,stalk_prod]
  constructor
  · intro eq i hi
    have hle : (∏ j, (D j ^ b j).stalk x) ≤ (D i).stalk x := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact Ideal.mul_le_left.trans (by rw [stalk_pow]; exact Ideal.pow_le_self (hb i).ne')
    exact (mem_support_iff_stalk_ne_top ..).mp hi (eq_top_iff.mpr (eq ▸ hle))
  · intro h
    have off (i : ι) : (D i).stalk x = ⊤ := by
      by_contra hn
      exact h i ((mem_support_iff_stalk_ne_top ..).mpr hn)
    simp only [stalk_pow,off,← Ideal.one_eq_top,one_pow,Finset.prod_const_one]

lemma Weighted.extend (ha : Weighted D b a) (ht : ∀ x, J.stalk x = Ideal.span {t x}) (n : ℕ) :
    Weighted (fun i ↦ Option.elim i J D) (fun i ↦ Option.elim i 1 (fun j ↦ b j * n))
      (t * a^n) := by
  intro x
  rw [Fintype.prod_option]
  simp only [Option.elim_none,Option.elim_some,pow_one,pow_mul,Finset.prod_pow]
  rw [stalk_mul,stalk_pow,ha x,ht x,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]
  rfl

omit [Fintype ι] in
lemma extend_bounds (hm : 0 < m) (hn : 1 < n) (hb : ∀ i, 0 < b i ∧ b i < m) :
    ∀ i : Option ι, let e := Option.elim i 1 (fun j ↦ b j * n)
                    0 < e ∧ e < m*n := by
  rintro (_|i)
  · exact ⟨Nat.one_pos,hn.trans_le (Nat.le_mul_of_pos_left n hm)⟩
  · exact ⟨Nat.mul_pos (hb i).1 (by omega), Nat.mul_lt_mul_of_pos_right (hb i).2 (by omega)⟩

/-- Regularity on precisely the input root. The second section has the same
unit locus but lives in a line which is ample for n sufficiently large. -/
theorem combine_sections (ht : (A^n).Reg t) (ha : I.Reg a) (hp : U^m = I*A) (hn : 0 < n) :
    (U^(m*n)).Reg (t*a^n) ∧ (A^n*I).Reg (t*a) ∧
    Z.unitOpen (t*a^n) = Z.unitOpen (t*a) := by
  rw [pow_mul,hp,mul_pow,mul_comm (I^n),Scheme.unitOpen_mul,Z.unitOpen_pow a hn.ne',
    Scheme.unitOpen_mul]
  exact ⟨ht.mul (ha.pow n),ht.mul ha,rfl⟩

#print axioms Weighted.unit_iff
#print axioms Weighted.extend
#print axioms extend_bounds
#print axioms combine_sections
end Q478.Power60
