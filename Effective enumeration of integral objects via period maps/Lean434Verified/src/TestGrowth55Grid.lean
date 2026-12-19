import TestGrowth55Basis

/-! A fixed grid of functions produces distinct residues modulo k times
the order group for all k. No asymptotic estimate or bounded-error loss. -/
noncomputable section
open Function Module
namespace Positive.Active.Deng.Growth55
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {K F G : Type} [Field K] [Field F] [Algebra K F]
  [AddCommGroup G] [LinearOrder G] {d : ℕ}

/-- The readout need not preserve the order; each parameter has a
specified, integral unit coordinate. -/
structure Grid (v : FlagOrder K F G) (d : ℕ) where
  read : G →+ (Fin d → ℤ)
  param : Fin d → F
  nz : ∀ i, param i ≠ 0
  unit : ∀ i j, read (v.ord (param i)) j = if i = j then 1 else 0

namespace Grid
variable {v : FlagOrder K F G} (b : Grid v d) {k : ℕ}

def mon (a : Fin d → Fin k) := ∏ i, b.param i ^ (a i).val

theorem mon_ne (a : Fin d → Fin k) : b.mon a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ ↦ pow_ne_zero _ (b.nz i))

private theorem mon_aux (a : Fin d → Fin k) (s : Finset (Fin d)) (j : Fin d) :
    b.read (v.ord (∏ i ∈ s, b.param i ^ (a i).val)) j = if j ∈ s then ((a j).val : ℤ) else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [v.one]
  | @insert i s hi ih =>
    have hp : (∏ l ∈ s, b.param l ^ (a l).val) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun l _ ↦ pow_ne_zero _ (b.nz l))
    rw [Finset.prod_insert hi,v.mul (pow_ne_zero _ (b.nz i)) hp,v.pow (b.nz i),map_add,
      map_nsmul,Pi.add_apply,Pi.smul_apply,b.unit,ih]
    by_cases e : i = j
    · subst i; simp [hi]
    simp [e,Ne.symm e]

theorem read_mon (a : Fin d → Fin k) (j : Fin d) :
    b.read (v.ord (b.mon a)) j = (a j).val := by
  simpa [mon] using b.mon_aux a Finset.univ j

private theorem digit {x y : ℤ} {a c : Fin k}
    (e : (k : ℤ) * x + a.val = (k : ℤ) * y + c.val) : a = c := by
  have h : (k : ℤ) * (x - y) = (c.val : ℤ) - a.val := by rw [mul_sub]; omega
  rcases lt_trichotomy x y with lt|eq|gt
  · have hh := mul_le_mul_of_nonneg_left (show x-y ≤ -1 by omega) (Int.natCast_nonneg k)
    rw [h,mul_neg_one] at hh; omega
  · rw [eq] at e; exact Fin.ext (by omega)
  · have hh := mul_le_mul_of_nonneg_left (show 1 ≤ x-y by omega) (Int.natCast_nonneg k)
    rw [h,mul_one] at hh; omega

theorem separate [IsOrderedAddMonoid G] (hk : 0 < k) {x y : G} {a c : Fin d → Fin k}
    (h : k • x + v.ord (b.mon a) = k • y + v.ord (b.mon c)) : x = y ∧ a = c := by
  have eq : a = c := by
    funext j
    have e := congrFun (congrArg b.read h) j
    simp only [map_add,map_nsmul,Pi.add_apply,b.read_mon,nsmul_eq_mul] at e
    exact digit e
  subst c
  exact ⟨smul_right_injective G hk.ne' (add_right_cancel h),rfl⟩

/-- A sharp count, valid for every finite subspace and every positive k. -/
theorem count [IsOrderedAddMonoid G] (hk : 0 < k) (U V : Submodule K F)
    [Module.Finite K U] [Module.Finite K V] {z : F} (hz : z ≠ 0)
    (sub : ∀ x ∈ U, ∀ a : Fin d → Fin k, x ^ k * b.mon a * z ∈ V) :
    finrank K U * k ^ d ≤ finrank K V := by
  obtain ⟨x,hx,hi⟩ := v.basis U
  let I := Fin (finrank K U) × (Fin d → Fin k)
  let f (i : I) : V := ⟨_,sub (x i.1) (hx i.1).1 i.2⟩
  have li : LinearIndependent K f := by
    apply LinearIndependent.of_comp V.subtype
    refine v.independent (fun i ↦ mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hx i.1).2)
      (b.mon_ne i.2)) hz) ?_
    rintro ⟨i,a⟩ ⟨j,c⟩ e
    change v.ord (x i ^ k * b.mon a * z) = v.ord (x j ^ k * b.mon c * z) at e
    rw [v.mul (mul_ne_zero (pow_ne_zero _ (hx i).2) (b.mon_ne a)) hz,
      v.mul (mul_ne_zero (pow_ne_zero _ (hx j).2) (b.mon_ne c)) hz,
      v.mul (pow_ne_zero _ (hx i).2) (b.mon_ne a),v.mul (pow_ne_zero _ (hx j).2) (b.mon_ne c),
      v.pow (hx i).2,v.pow (hx j).2] at e
    obtain ⟨e₁,e₂⟩ := b.separate hk (add_right_cancel e)
    exact Prod.ext (hi e₁) e₂
  simpa [I,Fintype.card_fun] using li.fintype_card_le_finrank

#print axioms separate
#print axioms count
end Grid
end Positive.Active.Deng.Growth55
