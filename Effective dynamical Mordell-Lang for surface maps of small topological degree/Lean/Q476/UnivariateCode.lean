import Q476.UnitIdeal

namespace Q476.Algo.UnivariateCode
open Polynomial
variable {K : Type*} [Field K] {n : ℕ}
abbrev U (K : Type*) := PolyExpr (Fin 1) K

noncomputable def poly (p : U K) : Polynomial K :=
  MvPolynomial.aeval (fun _ => (X : Polynomial K)) p.toMv

theorem onto (p : Polynomial K) :
    ∃ a : UnitIdeal.Code 1 K, poly (UnitIdeal.expression a) = p := by
  suffices ∃ q : U K, poly q = p by
    obtain ⟨q,hq⟩ := this
    obtain ⟨a,ha⟩ := UnitIdeal.onto q.toMv
    exact ⟨a, by unfold poly; rw [ha]; exact hq⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨.add a b, by simp [poly, PolyExpr.toMv]⟩
  | monomial d a =>
    refine ⟨.mul (.const a) (.pow (.var 0) d), ?_⟩
    simp [poly, PolyExpr.toMv, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.algebraMap_eq]

def plug (g : Fin n → U K) : PolyExpr (Fin n) K → U K
  | .const a => .const a
  | .var i => g i
  | .add a b => .add (plug g a) (plug g b)
  | .mul a b => .mul (plug g a) (plug g b)
  | .pow a d => .pow (plug g a) d

theorem plug_poly (g : Fin n → U K) (p : PolyExpr (Fin n) K) :
    poly (plug g p) = MvPolynomial.aeval (fun i => poly (g i)) p.toMv := by
  unfold poly
  induction p <;> simp [plug, PolyExpr.toMv, *]

theorem eval_poly (p : U K) (a : K) : (poly p).eval a = p.value (fun _ => a) := by
  unfold poly
  induction p <;> simp [PolyExpr.value, PolyExpr.toMv, Polynomial.algebraMap_eq, *]

variable [DecidableEq K] [CharZero K]

def equal (p q : U K) : Bool :=
  PolyExpr.identicalZero (.add p (.mul (.const (-1)) q))

theorem equal_iff (p q : U K) : equal p q = true ↔ poly p = poly q := by
  unfold equal
  rw [PolyExpr.identicalZero_iff]
  simp only [PolyExpr.toMv, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro h
    unfold poly
    rw [h]
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [← PolyExpr.value_eq_eval, ← PolyExpr.value_eq_eval]
    have hx : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim i 0)
    rw [hx, ← eval_poly, ← eval_poly, h]

def nonconstant (p : U K) : Bool := !equal p (.const (p.value (fun _ => 0)))

theorem nonconstant_iff (p : U K) :
    nonconstant p = true ↔ 1 ≤ (poly p).natDegree := by
  have hc (a : K) : poly (.const a) = C a := by
    simp [poly, PolyExpr.toMv, Polynomial.algebraMap_eq]
  rw [nonconstant, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, equal_iff, hc]
  constructor
  · intro h
    by_contra! hz
    have hh := Polynomial.eq_C_of_natDegree_eq_zero (show (poly p).natDegree = 0 by omega)
    apply h
    rw [← eval_poly, hh]
    simp
  · intro h he
    rw [he, natDegree_C] at h
    omega

end Q476.Algo.UnivariateCode

