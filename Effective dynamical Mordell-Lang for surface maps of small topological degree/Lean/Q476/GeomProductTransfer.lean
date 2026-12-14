import Mathlib

/-!
# Q476. Dimension of products of coordinate spaces under embeddings

Each factor is the span of the coordinates in a single projective block.
An algebra map carries the product to the corresponding product of images.
For an embedding the induced linear map onto that product is bijective.
-/

namespace Q476.GeomProductTransfer

open scoped Pointwise

variable (K : Type*) [Field K] {σ A R : Type*}
    [CommRing A] [CommRing R] [Algebra K A] [Algebra K R]

theorem map_product (a : σ → A) (φ : A →ₐ[K] R) (block : σ → Fin 3) (n : Fin 3 → ℕ) :
    (∏ i : Fin 3, (Submodule.span K (a '' {j | block j = i})) ^ n i).map φ.toLinearMap =
      ∏ i : Fin 3, (Submodule.span K ((fun j => φ (a j)) '' {j | block j = i})) ^ n i := by
  simp only [Fin.prod_univ_three, Submodule.map_mul, Submodule.map_pow,
    Submodule.map_span, Set.image_image, AlgHom.toLinearMap_apply]

/-- This equality also applies to a space of infinite dimension. -/
theorem finrank_image (P : Submodule K A) (φ : A →ₐ[K] R) (hφ : Function.Injective φ) :
    Module.finrank K (P.map φ.toLinearMap) = Module.finrank K P := by
  let L : P →ₗ[K] P.map φ.toLinearMap :=
    (φ.toLinearMap.comp P.subtype).codRestrict _ (fun x =>
      Submodule.mem_map.mpr ⟨x.val, x.property, rfl⟩)
  have hL : Function.Bijective L := by
    constructor
    · intro x y h
      have hxy : φ x.val = φ y.val := congrArg (fun z : P.map φ.toLinearMap => z.val) h
      exact Subtype.ext (hφ hxy)
    · intro y
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact (LinearEquiv.ofBijective L hL).finrank_eq.symm

theorem finrank_product_map (a : σ → A) (φ : A →ₐ[K] R) (hφ : Function.Injective φ)
    (block : σ → Fin 3) (n : Fin 3 → ℕ) :
    Module.finrank K
      ↥(∏ i : Fin 3, (Submodule.span K ((fun j => φ (a j)) '' {j | block j = i})) ^ n i) =
    Module.finrank K
      ↥(∏ i : Fin 3, (Submodule.span K (a '' {j | block j = i})) ^ n i) := by
  rw [← map_product K a φ block n]
  exact finrank_image K _ φ hφ

variable {X E : Type*} [Field E] [Algebra K E]

/-- Evaluation on points and embedding into the function field give the
same dimension, even when some exponents are zero. -/
theorem finrank_product_eval (B : Subalgebra K (X → K)) (a : σ → B)
    (η : B →ₐ[K] E) (hη : Function.Injective η) (block : σ → Fin 3) (n : Fin 3 → ℕ) :
    Module.finrank K ↥(∏ i : Fin 3,
      (Submodule.span K ((fun j => (a j : X → K)) '' {j | block j = i})) ^ n i) =
    Module.finrank K ↥(∏ i : Fin 3,
      (Submodule.span K ((fun j => η (a j)) '' {j | block j = i})) ^ n i) := by
  have hinj : Function.Injective B.val := fun _ _ h => Subtype.ext h
  exact (finrank_product_map K a B.val hinj block n).trans
    (finrank_product_map K a η hη block n).symm

end Q476.GeomProductTransfer
