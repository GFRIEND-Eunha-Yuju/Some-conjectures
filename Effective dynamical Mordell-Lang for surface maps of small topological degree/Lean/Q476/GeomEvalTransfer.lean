import Mathlib
import Q476.GeomPivotBasis

/-!
# Q476. Transfer of standard monomials to a function field

The coordinate algebra embeds in the algebra of pointwise functions and
in its function field. Both embeddings preserve and reflect linear span
membership. The same exponents are therefore standard on either side.
-/

namespace Q476.GeomEvalTransfer

open GeomPivotBasis

variable (K : Type*) [Field K] {T Γ : Type*} [LinearOrder T]

/-- An injective linear map preserves and reflects every pivot test. -/
theorem standard_map_iff {ι V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (key : ι → T) (deg : ι → Γ) (v : ι → V)
    (L : V →ₗ[K] W) (hL : Function.Injective L) (e : ι) :
    standard K key deg (fun d => L (v d)) e ↔ standard K key deg v e := by
  have hspan (s : Set ι) :
      Submodule.span K ((fun d => L (v d)) '' s) =
        (Submodule.span K (v '' s)).map L := by
    rw [Submodule.map_span, Set.image_image]
  unfold standard
  rw [hspan]
  apply not_congr
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hx
    exact (hL he) ▸ hy
  · intro hx
    exact Submodule.mem_map.mpr ⟨v e, hx, rfl⟩

variable {σ : Type*}

/-- A monomial after an algebra embedding is the image of the original monomial. -/
theorem standard_algHom_iff {A R : Type*} [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] (a : σ → A) (φ : A →ₐ[K] R)
    (hφ : Function.Injective φ) (key : (σ →₀ ℕ) → T) (deg : (σ →₀ ℕ) → Γ)
    (e : σ →₀ ℕ) :
    standard K key deg (fun d => d.prod fun i n => φ (a i) ^ n) e ↔
      standard K key deg (fun d => d.prod fun i n => a i ^ n) e := by
  have hprod :
      (fun d : σ →₀ ℕ => d.prod fun i n => φ (a i) ^ n) =
      (fun d : σ →₀ ℕ => φ.toLinearMap (d.prod fun i n => a i ^ n)) := by
    funext d
    simp only [AlgHom.toLinearMap_apply, Finsupp.prod, map_prod, map_pow]
  rw [hprod]
  exact standard_map_iff K key deg (fun d => d.prod fun i n => a i ^ n)
    φ.toLinearMap hφ e

variable {X E : Type*} [Field E] [Algebra K E]
    (B : Subalgebra K (X → K)) (a : σ → B)
    (η : B →ₐ[K] E) (hη : Function.Injective η)
    (key : (σ →₀ ℕ) → T) (deg : (σ →₀ ℕ) → Γ)

include hη in
theorem standard_eval_iff (e : σ →₀ ℕ) :
    standard K key deg (fun d => d.prod fun i n => (a i : X → K) ^ n) e ↔
      standard K key deg (fun d => d.prod fun i n => η (a i) ^ n) e := by
  have hinj : Function.Injective B.val := fun _ _ h => Subtype.ext h
  exact (standard_algHom_iff K a B.val hinj key deg e).trans
    (standard_algHom_iff K a η hη key deg e).symm

include hη in
/-- A family of actual monomial evaluations may be specified pointwise. -/
theorem standard_of_eval_iff (v : (σ →₀ ℕ) → X → K)
    (hv : ∀ d, v d = d.prod fun i n => (a i : X → K) ^ n) (e : σ →₀ ℕ) :
    standard K key deg v e ↔
      standard K key deg (fun d => d.prod fun i n => η (a i) ^ n) e := by
  rw [funext hv]
  exact standard_eval_iff K B a η hη key deg e

end Q476.GeomEvalTransfer
