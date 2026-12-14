import Q474.TorusHeight
import Q474.Arithmetic.Independence
import Q474.Arithmetic.ClearPrime

open Q474.Geometry AddMonoidAlgebra
namespace Q474.Arithmetic
open scoped Classical
noncomputable section
variable {α K : Type} [Field K]
local notation "Λ" => Multiplicative (α → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ
local notation "L" => AddMonoidAlgebra K (Option α → ℤ)

def exponentRow (b : Λ) : Option α → ℤ := fun i => i.elim 0 b.toAdd

def exponentPart (K : Type) [Field K] (α : Type) :
    Multiplicative (α → ℤ) →* AddMonoidAlgebra K (Option α → ℤ) where
  toFun b := single (exponentRow b) 1
  map_one' := by
    have h : exponentRow (1 : Multiplicative (α → ℤ)) = 0 := by
      funext j
      cases j <;> rfl
    rw [h, ← one_def]
  map_mul' b c := by
    have h : exponentRow (b * c) = exponentRow b + exponentRow c := by
      funext j
      cases j <;> rfl
    rw [h, single_mul_single, one_mul]

variable [Fintype α]

def torusEmbed : R →+* L :=
  MonoidAlgebra.liftNCRingHom (Polynomial.eval₂RingHom singleZeroRingHom
    (single (Pi.basisFun ℤ (Option α) none) 1)) (exponentPart K α) (fun _ _ => mul_comm _ _)

theorem torusEmbed_single (b : Λ) (c : Polynomial K) :
    torusEmbed (MonoidAlgebra.single b c) =
      Polynomial.eval₂RingHom singleZeroRingHom (single (Pi.basisFun ℤ (Option α) none) 1) c *
        single (exponentRow b) 1 := by
  unfold torusEmbed
  erw [MonoidAlgebra.liftNCRingHom_single]
  rfl

def clockElement (K α : Type) [Field K] : MonoidAlgebra (Polynomial K) (Multiplicative (α → ℤ)) :=
  MonoidAlgebra.single 1 Polynomial.X

theorem torusEmbed_clock :
    torusEmbed (clockElement K α) = single (Pi.basisFun ℤ (Option α) none) 1 := by
  rw [clockElement, torusEmbed_single]
  have h : exponentRow (1 : Λ) = 0 := by funext j; cases j <;> rfl
  rw [h, ← one_def, mul_one]
  simp

theorem torusEmbed_term (u : Option α → ℤ) (c : K) (hu : 0 ≤ u none) :
    single u c ∈ (torusEmbed (α := α) (K := K)).range := by
  refine ⟨MonoidAlgebra.single (Multiplicative.ofAdd (u ∘ some))
    (Polynomial.C c * Polynomial.X ^ (u none).toNat), ?_⟩
  have he : (u none).toNat • Pi.basisFun ℤ (Option α) none +
      exponentRow (Multiplicative.ofAdd (u ∘ some)) = u := by
    funext j
    cases j with
    | none => simp [exponentRow, Int.toNat_of_nonneg hu]
    | some i => simp [exponentRow]
  rw [torusEmbed_single, map_mul, map_pow]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
    show ∀ a : K, (singleZeroRingHom (M := Option α → ℤ)) a = single 0 a from fun _ => rfl,
    single_pow, one_pow, single_mul_single, zero_add, mul_one, he]

theorem torusEmbed_den (x : L) :
    ∃ (d : ℕ) (a : R), x * torusEmbed (clockElement K α) ^ d = torusEmbed a := by
  let d := x.coeff.support.sup fun u => (u none).natAbs
  refine ⟨d,?_⟩
  suffices x * torusEmbed (clockElement K α) ^ d ∈ torusEmbed.range by
    obtain ⟨a,ha⟩ := this
    exact ⟨a,ha.symm⟩
  rw [torusEmbed_clock, ← sum_coeff_single x, Finsupp.sum, Finset.sum_mul]
  apply Subring.sum_mem
  intro u hu
  rw [single_pow, single_mul_single]
  apply torusEmbed_term
  have h : (u none).natAbs ≤ d := Finset.le_sup
    (f := fun a : Option α → ℤ => (a none).natAbs) hu
  simp
  omega

variable [NumberField K]

theorem torusEmbed_eval (g : α → K) (hg : ∀ j, g j ≠ 0)
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j)
    (m : ℕ) (hm : 0 < m) (p : R) :
    torusEvaluation (orbitTuple g hg m) (torusEmbed p) = recurrenceEval χ m p := by
  have hc : (torusEvaluation (orbitTuple g hg m)).comp
      (Polynomial.eval₂RingHom singleZeroRingHom (single (Pi.basisFun ℤ (Option α) none) 1)) =
      Polynomial.evalRingHom (m : K) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [show ∀ c : K, (singleZeroRingHom (M := Option α → ℤ)) c = single 0 c
        from fun _ => rfl, torusEvaluation_single]
    · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, torusEvaluation_basis]
      simp [orbitTuple, hm]
  refine MonoidAlgebra.induction_linear (motive := fun a : R =>
    torusEvaluation (orbitTuple g hg m) (torusEmbed a) = recurrenceEval χ m a) p ?_ ?_ ?_
  · simp
  · intro a b ha hb
    rw [map_add, map_add, map_add, ha, hb]
  intro b c
  rw [torusEmbed_single, map_mul, ← RingHom.comp_apply, hc, torusEvaluation_single,
    one_mul, Fintype.prod_option, recurrenceEval, orbitEval_single, hχ, ← Finset.prod_pow]
  simp only [exponentRow, Option.elim_none, Option.elim_some, zpow_zero, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  change ((g j ^ m) ^ (b.toAdd j)) = (g j ^ b.toAdd j) ^ m
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

theorem torusEmbed_injective (g : α → K) (hg : ∀ j, g j ≠ 0)
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hi : Function.Injective χ) :
    Function.Injective (torusEmbed (α := α) (K := K)) := by
  intro a b he
  apply recurrence_eq_of_tail χ hi a b 1
  intro m hm
  rw [← torusEmbed_eval g hg χ hχ m hm, he, torusEmbed_eval g hg χ hχ m hm]

end
end Q474.Arithmetic
