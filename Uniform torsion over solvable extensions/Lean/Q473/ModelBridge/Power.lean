import Q473.ModelBridge.GeometricFactors

/-! Reordering the simple factors, their powers and the embeddings of their centres. -/
namespace Q473.ModelBridge

open Q473.Variety

variable {L B : Type} [Field L] (τ H : B → Type)
    [∀ b, AddCommGroup (H b)] [∀ b, Module L (H b)]

/-- The same splitting is used on each occurrence of a simple factor.
The embedding of the centre becomes part of the outer index. -/
def powerCoordinates (t s m : B → ℕ)
    (e : ∀ b, H b ≃ₗ[L] (τ b → Fin (t b) → Matrix (Fin (s b)) (Fin (s b)) L)) :
    (∀ b, Fin (m b) → H b) ≃ₗ[L]
      (∀ c : Σ b, τ b, Fin (t c.1) → Fin (m c.1) →
        Matrix (Fin (s c.1)) (Fin (s c.1)) L) where
  toFun v c u i := e c.1 (v c.1 i) c.2 u
  invFun X b i := (e b).symm (fun w u => X ⟨b, w⟩ u i)
  left_inv v := by
    funext b i
    exact (e b).symm_apply_apply (v b i)
  right_inv X := by
    funext c u i
    change e c.1 ((e c.1).symm (fun w r => X ⟨c.1, w⟩ r i)) c.2 u = _
    rw [LinearEquiv.apply_symm_apply]
  map_add' v w := by
    funext c u i
    exact congrFun (congrFun (map_add (e c.1) (v c.1 i) (w c.1 i)) c.2) u
  map_smul' a v := by
    funext c u i
    exact congrFun (congrFun (map_smul (e c.1) a (v c.1 i)) c.2) u

variable {K N σ : Type} [Field K] [Fintype N]

/-- The matrix action on a power commutes with simultaneous splitting
of all the simple homology modules. No choice of coordinates depends
on the acting endomorphism. -/
theorem power_split {A : AbelianVariety K} {M : σ → Matrix N N ℤ}
    [Fintype B] [∀ b, Fintype (τ b)] (D : B → Type)
    (g t s d m : B → ℕ) (hw : ∀ b, FactorWitness A (g b) (t b) (s b) (d b))
    (E : (N → L) ≃ₗ[L] (∀ b, Fin (m b) → H b))
    (P : σ → ∀ b, Matrix (Fin (m b)) (Fin (m b)) (D b))
    (ρ : ∀ b, D b → H b → H b)
    (hE : ∀ a (v : N → L) b i, E (((M a).map (fun z => (z : L))).mulVec v) b i =
      ∑ j, ρ b (P a b i j) (E v b j))
    (e : ∀ b, H b ≃ₗ[L] (τ b → Fin (t b) → Matrix (Fin (s b)) (Fin (s b)) L))
    (φ : ∀ b, D b → τ b → Matrix (Fin (s b)) (Fin (s b)) L)
    (he : ∀ b x v w u, e b (ρ b x v) w u = φ b x w * e b v w u) :
    ∃ (C : Type) (_ : Fintype C) (g t s d m : C → ℕ)
      (f : (N → L) ≃ₗ[L]
        (∀ c, Fin (t c) → Fin (m c) → Matrix (Fin (s c)) (Fin (s c)) L))
      (Q : σ → ∀ c, Matrix (Fin (m c)) (Fin (m c)) (Matrix (Fin (s c)) (Fin (s c)) L)),
      (∀ c, FactorWitness A (g c) (t c) (s c) (d c)) ∧
      ∀ a (v : N → L) c u i, f (((M a).map (fun z => (z : L))).mulVec v) c u i =
        ∑ j, Q a c i j * f v c u j := by
  refine ⟨Σ b, τ b, inferInstance, fun c => g c.1, fun c => t c.1, fun c => s c.1,
    fun c => d c.1, fun c => m c.1, E.trans (powerCoordinates τ H t s m e),
    fun a c => Matrix.of fun i j => φ c.1 (P a c.1 i j) c.2, fun c => hw c.1, ?_⟩
  intro a v c u i
  change e c.1 (E (((M a).map (fun z => (z : L))).mulVec v) c.1 i) c.2 u =
    ∑ j, φ c.1 (P a c.1 i j) c.2 * e c.1 (E v c.1 j) c.2 u
  rw [hE, map_sum]
  simp only [Finset.sum_apply, he]

end Q473.ModelBridge
