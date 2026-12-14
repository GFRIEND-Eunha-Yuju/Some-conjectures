import Q473.ModelBridge.Power
import Q473.ModelBridge.FactorSplit

/-! Base change of the isogeny decomposition on rational homology. -/
noncomputable section
open scoped TensorProduct Classical
namespace Q473.ModelBridge

open Q473.Variety

section
variable (L : Type) [Field L] [CharZero L] {B N σ : Type} [Fintype B] [Fintype N]
    (V : B → Type) [∀ b, AddCommGroup (V b)] [∀ b, Module ℚ (V b)]

/-- Extend the rational coordinates to the coefficient field and distribute
the tensor product across both finite products. -/
def powerBaseChange (m : B → ℕ) (E : (N → ℚ) ≃ₗ[ℚ] (∀ b, Fin (m b) → V b)) :
    (N → L) ≃ₗ[L] (∀ b, Fin (m b) → L ⊗[ℚ] V b) :=
  (TensorProduct.piScalarRight ℚ L L N).symm.trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) E).trans
      ((TensorProduct.piRight ℚ L L (fun b => Fin (m b) → V b)).trans
        (LinearEquiv.piCongrRight (fun b =>
          TensorProduct.piRight ℚ L L (fun _ : Fin (m b) => V b)))))

theorem powerBaseChange_tmul (m : B → ℕ) (E : (N → ℚ) ≃ₗ[ℚ] (∀ b, Fin (m b) → V b))
    (a : L) (v : N → ℚ) (b : B) (i : Fin (m b)) :
    powerBaseChange L V m E (TensorProduct.piScalarRight ℚ L L N (a ⊗ₜ[ℚ] v)) b i =
      a ⊗ₜ[ℚ] E v b i := by
  unfold powerBaseChange
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

private theorem mulVec_piScalarRight (M : Matrix N N ℤ) (a : L) (v : N → ℚ) :
    (M.map (fun z => (z : L))).mulVec (TensorProduct.piScalarRight ℚ L L N (a ⊗ₜ[ℚ] v)) =
      TensorProduct.piScalarRight ℚ L L N
        (a ⊗ₜ[ℚ] (M.map (fun z => (z : ℚ))).mulVec v) := by
  funext i
  simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def, map_sum, map_mul,
    map_intCast, Finset.sum_mul, mul_assoc]

variable (D : B → Type) [∀ b, DivisionRing (D b)] [∀ b, CharZero (D b)]
  [∀ b, Module (D b) (V b)] [∀ b, IsScalarTower ℚ (D b) (V b)]

theorem powerBaseChange_action {M : σ → Matrix N N ℤ}
    (m : B → ℕ) (E : (N → ℚ) ≃ₗ[ℚ] (∀ b, Fin (m b) → V b))
    (P : σ → ∀ b, Matrix (Fin (m b)) (Fin (m b)) (D b))
    (hE : ∀ a (v : N → ℚ) b i, E (((M a).map (fun z => (z : ℚ))).mulVec v) b i =
      ∑ j, (P a b i j) • E v b j)
    (a : σ) (v : N → L) (b : B) (i : Fin (m b)) :
    powerBaseChange L V m E (((M a).map (fun z => (z : L))).mulVec v) b i =
      ∑ j, factorAction L (V b) (P a b i j) (powerBaseChange L V m E v b j) := by
  obtain ⟨z, rfl⟩ := (TensorProduct.piScalarRight ℚ L L N).surjective v
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c x =>
    rw [mulVec_piScalarRight, powerBaseChange_tmul, hE, TensorProduct.tmul_sum]
    simp only [powerBaseChange_tmul, factorAction_tmul]
  | add x y hx hy =>
    simp only [map_add, Matrix.mulVec_add, Pi.add_apply, hx, hy, Finset.sum_add_distrib]

end

/-- The rational decomposition and the splitting of each simple algebra
induce the simultaneous action required by SplitHomology. -/
theorem power_split_of_rational (L : Type) [Field L] [CharZero L]
    {K B N σ : Type} [Field K] {A : AbelianVariety K} [Fintype B] [Fintype N]
    {M : σ → Matrix N N ℤ} (τ V D : B → Type) [∀ b, Fintype (τ b)]
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℚ (V b)]
    [∀ b, DivisionRing (D b)] [∀ b, CharZero (D b)]
    [∀ b, Module (D b) (V b)] [∀ b, IsScalarTower ℚ (D b) (V b)]
    (g t s d m : B → ℕ) (hw : ∀ b, FactorWitness A (g b) (t b) (s b) (d b))
    (E : (N → ℚ) ≃ₗ[ℚ] (∀ b, Fin (m b) → V b))
    (P : σ → ∀ b, Matrix (Fin (m b)) (Fin (m b)) (D b))
    (hE : ∀ a (v : N → ℚ) b i, E (((M a).map (fun z => (z : ℚ))).mulVec v) b i =
      ∑ j, (P a b i j) • E v b j)
    (basis : ∀ b, Module.Basis (Fin (t b)) (D b) (V b))
    (φ : ∀ b, (L ⊗[ℚ] D b) ≃ₐ[L] (τ b → Matrix (Fin (s b)) (Fin (s b)) L)) :
    ∃ (C : Type) (_ : Fintype C) (g t s d m : C → ℕ)
      (f : (N → L) ≃ₗ[L]
        (∀ c, Fin (t c) → Fin (m c) → Matrix (Fin (s c)) (Fin (s c)) L))
      (Q : σ → ∀ c, Matrix (Fin (m c)) (Fin (m c)) (Matrix (Fin (s c)) (Fin (s c)) L)),
      (∀ c, FactorWitness A (g c) (t c) (s c) (d c)) ∧
      ∀ a (v : N → L) c u i, f (((M a).map (fun z => (z : L))).mulVec v) c u i =
        ∑ j, Q a c i j * f v c u j := by
  exact power_split (A := A) (M := M) (L := L) τ (fun b => L ⊗[ℚ] V b) D
    g t s d m hw (powerBaseChange L V m E) P (fun b x => factorAction L (V b) x)
    (powerBaseChange_action L V D (M := M) m E P hE)
    (fun b => factorSplit (basis b) (φ b)) (fun b x => φ b ((1 : L) ⊗ₜ[ℚ] x))
    (fun b => factorSplit_smul (basis b) (φ b))

end Q473.ModelBridge
