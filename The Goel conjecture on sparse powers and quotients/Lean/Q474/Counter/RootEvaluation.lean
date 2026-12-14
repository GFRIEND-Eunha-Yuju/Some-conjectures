import Q474.Counter.RootSupport
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Field.Basic

/-! Evaluation of the additive exponent algebra along an arithmetic progression. -/

namespace Q474.Counter

variable {K Γ ι : Type*} [Field K] [CommGroup Γ]

private def rootCharacter (χ : Γ →* Kˣ) (m : ℕ) : Multiplicative (Additive Γ) →* K where
  toFun x := (χ x.toAdd.toMul : K) ^ m
  map_one' := by
    change (χ (1 : Γ) : K) ^ m = 1
    simp
  map_mul' x y := by
    change (χ (x.toAdd.toMul * y.toAdd.toMul) : K) ^ m =
      (χ x.toAdd.toMul : K) ^ m * (χ y.toAdd.toMul : K) ^ m
    rw [map_mul, Units.val_mul, mul_pow]

noncomputable def rootEval (χ : Γ →* Kˣ) (m : ℕ) :
    AddMonoidAlgebra K (Additive Γ) →+* K :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id K) (rootCharacter χ m)
    (fun _ _ => mul_comm _ _)

@[simp] theorem rootEval_single (χ : Γ →* Kˣ) (m : ℕ) (x : Additive Γ) (c : K) :
    rootEval χ m (AddMonoidAlgebra.single x c) = c * (χ x.toMul : K) ^ m :=
  AddMonoidAlgebra.liftNCRingHom_single (RingHom.id K) (rootCharacter χ m)
    (fun _ _ => mul_comm _ _) x c

theorem rootEval_rootForm [Fintype ι] (χ : Γ →* Kˣ) (g : ι → Γ) (b : ι → Kˣ)
    (c : ι → K) (w r : ℕ) (hg : ∀ i, χ (g i) = b i ^ w) (m : ℕ) :
    rootEval χ m (rootForm g (fun i => c i * (b i : K) ^ r)) =
      ∑ i, c i * (b i : K) ^ (w * m + r) := by
  rw [rootForm, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [rootEval_single]
  change c i * (b i : K) ^ r * (χ (g i) : K) ^ m = c i * (b i : K) ^ (w * m + r)
  rw [hg i, Units.val_pow_eq_pow_val, Nat.add_comm (w * m) r, pow_add, pow_mul, mul_assoc]

end Q474.Counter
