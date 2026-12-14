import Q473.PrimeBridge.Main
import Q473.ModelBridge.Catalog

/-! Integral endomorphism coordinates chosen after passing to a subgroup. -/
namespace Q473.PrimeBridge

open Q473.ModelBridge Q473.Rank Q473.GroupTheory

variable {p : ℕ} [Fact p.Prime] {N I : Type} [Fintype N] [DecidableEq N] [Fintype I]

def GeometricQuotient {R H : Type} [Ring R] [AddCommGroup H]
    (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (N → ℤ))
    (C : ℕ) (W : Submodule (ZMod p) (I × N → ZMod p)) : Prop :=
  ∃ (q q' α : Module.End ℤ_[p] (I × N → ℤ_[p])) (a : ℕ) (f : I → I → R),
    (∀ x, q' (q x) = (p ^ 1) • x) ∧ (∀ y, q (q' y) = (p ^ 1) • y) ∧
    Nat.card ((I × N → ℤ_[p]) ⧸ LinearMap.range α) = p ^ a ∧ p ^ a ≤ C ∧
    (∀ x, torsionReduction (p ^ 1) q
      ((multipleLattice ℤ_[p] (I × N → ℤ_[p]) (p ^ 1)).mkQ x) = 0 ↔
      (fun i => PadicInt.toZMod (x i)) ∈ W) ∧
    (∀ x i a, q' (α x) (i, a) =
      ∑ y : I × N, (matrixAction ρ b (f i y.1) a y.2 : ℤ_[p]) * x y)

variable {ι : Type*} {R H : ι → Type} [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
  [∀ i, Module.Free ℤ (R i)] [∀ i, Module.Finite ℤ (R i)]
  (ρ : ∀ i, R i →+* Module.End ℤ (H i))
  (h : ∀ i, H i ≃ₗ[ℤ] (N → ℤ))

theorem quotientData_of_integral_expansion {i j : ι} (b : H i ≃ₗ[ℤ] (N → ℤ))
    (hexp : ∀ r : R i, ∃ z : Fin (Module.finrank ℤ (R j)) → ℤ,
      ∀ a b' : N, (matrixAction (ρ i) b r a b' : ℤ_[p]) =
        linComb (basisMatrices ρ h j) (fun s => (z s : ℤ_[p])) a b')
    (C : ℕ) (W : Submodule (ZMod p) (I × N → ZMod p))
    (hq : GeometricQuotient (ρ i) b C W) :
    QuotientData (basisMatrices ρ h j) C W := by
  obtain ⟨q, q', α, d, f, hl, hr, hc, hb, hk, hm⟩ := hq
  choose z hz using hexp
  refine ⟨q, q', α, d, fun u v s => (z (f u v) s : ℤ_[p]), hl, hr, hc, hb, hk, ?_⟩
  intro x
  funext y
  rcases y with ⟨u, a⟩
  rw [integralBlockAction_apply, hm]
  exact Finset.sum_congr rfl fun y _ =>
    congrArg (fun m : ℤ_[p] => m * x y) (hz (f u y.1) a y.2).symm

variable {G : Type} [Group G]

def GeometricFamily (C : ℕ) (τ : G →* Matrix N N (ZMod p)) : Prop :=
  ∀ J : Subgroup G, J.index ≤ solvableLineBound (Fintype.card N) →
    ∃ i : ι, ∀ b : H i ≃ₗ[ℤ] (N → ℤ),
    ∃ (τ' : G →* Matrix N N (ZMod p)) (P Q : Matrix N N (ZMod p)),
      Q * P = 1 ∧ (∀ u ∈ J, P * τ u = τ' u * P) ∧
      ∀ r : ℕ, r ≤ Fintype.card N →
      ∀ W : Submodule (ZMod p) (Fin r × N → ZMod p),
      (∀ u ∈ J, Set.MapsTo (diagonalBlocks (I := Fin r) (τ' u))
        (W : Set (Fin r × N → ZMod p)) (W : Set (Fin r × N → ZMod p))) →
      GeometricQuotient (ρ i) b C W

theorem stableQuotients_of_models {T : Type} (representative : T → ι)
    (hrep : ∀ i : ι, ∃ t : T, Realises ρ h i (representative t))
    (C : ℕ) (τ : G →* Matrix N N (ZMod p)) (hf : GeometricFamily ρ C τ) :
    StableQuotients (S := fun t => Fin (Module.finrank ℤ (R (representative t))))
      (fun t => basisMatrices ρ h (representative t)) C τ := by
  intro J hJ
  obtain ⟨i, hi⟩ := hf J hJ
  obtain ⟨t, b, _, _, hz⟩ := hrep i
  obtain ⟨τ', P, Q, hinv, hconj, hsub⟩ := hi b
  refine ⟨t, τ', P, Q, hinv, hconj, ?_⟩
  intro r hr W hW
  refine quotientData_of_integral_expansion ρ h (j := representative t) b ?_ C W (hsub r hr W hW)
  intro x
  obtain ⟨z, _, heq⟩ := hz x
  exact ⟨z, heq ℤ_[p]⟩

theorem stableQuotients_of_realises (s : Set ι) (e : Fin (Nat.card ↥s) ≃ ↥s)
    (hrep : ∀ i : ι, ∃ j ∈ s, Realises ρ h i j)
    (C : ℕ) (τ : G →* Matrix N N (ZMod p)) (hf : GeometricFamily ρ C τ) :
    StableQuotients (S := fun t => Fin (Module.finrank ℤ (R (e t).val)))
      (fun t => basisMatrices ρ h (e t).val) C τ := by
  refine stableQuotients_of_models ρ h (fun t => (e t).val) ?_ C τ hf
  intro i
  obtain ⟨j, hj, hreal⟩ := hrep i
  obtain ⟨t, ht⟩ := e.surjective ⟨j, hj⟩
  exact ⟨t, by simpa only [ht] using hreal⟩

end Q473.PrimeBridge
