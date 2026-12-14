import Q474.Arithmetic.LaurentEval
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.LinearAlgebra.Basis.Defs

/-! Presenting the Laurent algebra by pairs of inverse variables. -/
namespace Q474.Arithmetic
open scoped BigOperators
noncomputable section

def laurentIdeal (K ι : Type*) [Field K] :
    Ideal (MvPolynomial (Option (Bool × ι)) K) :=
  Ideal.span (Set.range (laurentRelation (ι := ι) K))

abbrev LaurentResidue (K ι : Type*) [Field K] :=
  MvPolynomial (Option (Bool × ι)) K ⧸ laurentIdeal K ι

variable {Γ ι : Type*} [CommGroup Γ]

private theorem laurent_pair (K : Type*) [Field K] (i : ι) :
    Ideal.Quotient.mk (laurentIdeal K ι) (MvPolynomial.X (some (true, i))) *
      Ideal.Quotient.mk (laurentIdeal K ι) (MvPolynomial.X (some (false, i))) = 1 := by
  have h : Ideal.Quotient.mk (laurentIdeal K ι) (laurentRelation K i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  rw [laurentRelation, map_sub, map_mul, map_one] at h
  exact sub_eq_zero.mp h

def laurentUnit (K : Type*) [Field K] (i : ι) : (LaurentResidue K ι)ˣ where
  val := Ideal.Quotient.mk (laurentIdeal K ι) (MvPolynomial.X (some (true, i)))
  inv := Ideal.Quotient.mk (laurentIdeal K ι) (MvPolynomial.X (some (false, i)))
  val_inv := laurent_pair K i
  inv_val := (mul_comm _ _).trans (laurent_pair K i)

variable [Fintype ι]

def laurentUnitCharacter (K : Type*) [Field K] (χ : Γ →* Multiplicative (ι → ℤ)) :
    Γ →* (LaurentResidue K ι)ˣ where
  toFun x := ∏ i, laurentUnit K i ^ (χ x).toAdd i
  map_one' := by simp
  map_mul' := by
    intro x y
    have h : (χ x * χ y).toAdd = (χ x).toAdd + (χ y).toAdd := rfl
    simp only [map_mul, h, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

private theorem laurentUnitCharacter_generator (K : Type*) [Field K] [DecidableEq ι]
    (χ : Γ →* Multiplicative (ι → ℤ)) (g : ι → Γ)
    (hg : ∀ i j, (χ (g i)).toAdd j = if i = j then 1 else 0) (i : ι) :
    laurentUnitCharacter K χ (g i) = laurentUnit K i := by
  change (∏ j, laurentUnit K j ^ (χ (g i)).toAdd j) = _
  rw [Finset.prod_eq_single i]
  · simp [hg]
  · intro j _ hji
    simp [hg, Ne.symm hji]
  · simp

def laurentBack (K : Type*) [Field K] (χ : Γ →* Multiplicative (ι → ℤ)) :
    MonoidAlgebra (Polynomial K) Γ →+* LaurentResidue K ι :=
  MonoidAlgebra.liftNCRingHom
    (Polynomial.eval₂RingHom ((Ideal.Quotient.mk (laurentIdeal K ι)).comp MvPolynomial.C)
      (Ideal.Quotient.mk (laurentIdeal K ι) (MvPolynomial.X none)))
    ((Units.coeHom (LaurentResidue K ι)).comp (laurentUnitCharacter K χ))
    (fun _ _ => mul_comm _ _)

private theorem laurentBack_single (K : Type*) [Field K] (χ : Γ →* Multiplicative (ι → ℤ))
    (x : Γ) (p : Polynomial K) :
    laurentBack K χ (MonoidAlgebra.single x p) =
      Polynomial.eval₂ ((Ideal.Quotient.mk (laurentIdeal K ι)).comp MvPolynomial.C)
        (Ideal.Quotient.mk (laurentIdeal K ι) (MvPolynomial.X none)) p *
      (laurentUnitCharacter K χ x : LaurentResidue K ι) := by
  exact MonoidAlgebra.liftNCRingHom_single
    (Polynomial.eval₂RingHom ((Ideal.Quotient.mk (laurentIdeal K ι)).comp MvPolynomial.C)
      (Ideal.Quotient.mk (laurentIdeal K ι) (MvPolynomial.X none)))
    ((Units.coeHom (LaurentResidue K ι)).comp (laurentUnitCharacter K χ))
    (fun _ _ => mul_comm _ _) x p

theorem laurentBack_comp (K : Type*) [Field K] [DecidableEq ι]
    (χ : Γ →* Multiplicative (ι → ℤ)) (g : ι → Γ)
    (hg : ∀ i j, (χ (g i)).toAdd j = if i = j then 1 else 0) :
    (laurentBack K χ).comp (laurentEval g) = Ideal.Quotient.mk (laurentIdeal K ι) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, laurentEval_C, laurentBack_single, Polynomial.eval₂_C,
      map_one, Units.val_one, mul_one, RingHom.comp_apply]
  · rintro (_ | ⟨b, i⟩)
    · rw [RingHom.comp_apply, laurentEval_X_none, laurentBack_single, Polynomial.eval₂_X,
        map_one, Units.val_one, mul_one]
    · cases b
      · rw [RingHom.comp_apply, laurentEval_X_neg, laurentBack_single, Polynomial.eval₂_one,
          one_mul, map_inv, laurentUnitCharacter_generator K χ g hg i]
        rfl
      · rw [RingHom.comp_apply, laurentEval_X_pos, laurentBack_single, Polynomial.eval₂_one,
          one_mul, laurentUnitCharacter_generator K χ g hg i]
        rfl

theorem laurentEval_ker_of_coordinates (K : Type*) [Field K] [DecidableEq ι]
    (χ : Γ →* Multiplicative (ι → ℤ)) (g : ι → Γ)
    (hg : ∀ i j, (χ (g i)).toAdd j = if i = j then 1 else 0) :
    RingHom.ker (laurentEval (K := K) g) = laurentIdeal K ι := by
  apply le_antisymm
  · intro p hp
    change laurentEval g p = 0 at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← laurentBack_comp K χ g hg, RingHom.comp_apply, hp, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact laurentEval_relation g i

def laurentCoordinates (B : Module.Basis ι ℤ (Additive Γ)) :
    Γ →* Multiplicative (ι → ℤ) where
  toFun x := Multiplicative.ofAdd (fun i => B.repr (Additive.ofMul x) i)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    change B.repr (0 : Additive Γ) i = 0
    simp
  map_mul' := by
    intro x y
    apply Multiplicative.toAdd.injective
    funext i
    change B.repr (Additive.ofMul x + Additive.ofMul y) i =
      B.repr (Additive.ofMul x) i + B.repr (Additive.ofMul y) i
    rw [map_add, Finsupp.add_apply]

theorem laurentBasis_product (B : Module.Basis ι ℤ (Additive Γ)) (x : Γ) :
    ∏ i, (B i).toMul ^ B.repr (Additive.ofMul x) i = x :=
  congrArg Additive.toMul (B.sum_repr (Additive.ofMul x))

theorem laurentEval_surjective_basis (K : Type*) [Field K]
    (B : Module.Basis ι ℤ (Additive Γ)) :
    Function.Surjective (laurentEval (K := K) (fun i => (B i).toMul)) :=
  laurentEval_surjective _ fun x =>
    ⟨fun i => B.repr (Additive.ofMul x) i, laurentBasis_product B x⟩

theorem laurentEval_ker (K : Type*) [Field K] (B : Module.Basis ι ℤ (Additive Γ)) :
    RingHom.ker (laurentEval (K := K) (fun i => (B i).toMul)) = laurentIdeal K ι := by
  classical
  apply laurentEval_ker_of_coordinates K (laurentCoordinates B)
  intro i j
  change B.repr (B i) j = _
  exact B.repr_self_apply i j

end
end Q474.Arithmetic
