import Q472.Lattice.NumberField
import Q472.Lattice.Fibres

/-!
Specialize the certificate search to multiplicative relations in a number
field. The finite lists for power fibres are allowed to contain extra terms.
Northcott is used only to justify termination of the certificate search.
-/

namespace Q472.Lattice.Relations

variable {K : Type*} [Field K] {r : ℕ}

def evaluate (a : Fin r → Kˣ) : (Fin r → ℤ) →+ Additive Kˣ where
  toFun z := ∑ i, z i • Additive.ofMul (a i)
  map_zero' := by simp
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact zpow_add (a i) (x i) (y i)

private theorem convert_sum (a : Fin r → Kˣ) (z : Fin r → ℤ) (s : Finset (Fin r)) :
    (∑ i ∈ s, z i • Additive.ofMul (a i)).toMul = ∏ i ∈ s, a i ^ z i := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    change a i ^ z i * (∑ j ∈ s, z j • Additive.ofMul (a j)).toMul = _
    rw [ih]

theorem evaluate_iff (a : Fin r → Kˣ) (z : Fin r → ℤ) :
    evaluate a z = 0 ↔ (∏ i, a i ^ z i) = 1 := by
  rw [← convert_sum]
  rfl

variable [_root_.NumberField K] [DecidableEq K]

def generators (a : Fin r → Kˣ) (roots : ℕ → Kˣ → List Kˣ)
    (covers : ∀ n : ℕ, 2 ≤ n → ∀ x y : Kˣ, y ^ n = x → y ∈ roots n x) :
    Finset (Fin r → ℤ) :=
  Presentation.kernelGenerators (evaluate a) (Fibres.tests roots covers)
    (NumberField.boundedDivision K)

theorem generators_iff (a : Fin r → Kˣ) (roots : ℕ → Kˣ → List Kˣ)
    (covers : ∀ n : ℕ, 2 ≤ n → ∀ x y : Kˣ, y ^ n = x → y ∈ roots n x)
    (z : Fin r → ℤ) :
    (∏ i, a i ^ z i) = 1 ↔
      z ∈ Submodule.span ℤ (↑(generators a roots covers) : Set (Fin r → ℤ)) := by
  rw [← evaluate_iff]
  exact Presentation.kernelGenerators_spec (evaluate a) (Fibres.tests roots covers)
    (NumberField.boundedDivision K) z

end Q472.Lattice.Relations
