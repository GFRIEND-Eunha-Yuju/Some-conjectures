import DengTensorLine

/-! # Prescribing the source line of an ordinary tensor power

A generically nonzero map from a big line into a positive tensor power
can be replaced by one from any prescribed line, at the cost of multiplying
the degree. Only the generic stalk is used to check nonvanishing; all maps
are morphisms of sheaves. The prescribed line need not be ample.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace Positive.Active.Deng
open Higgs SymBoundary

variable {X : Scheme.{0}} {M N : ModSh.{0,0,0} X.𝒪} {L A : X.Line} {k d : ℕ}

/-- A power in the group of lines gives the right-associated tensor power. -/
def linePowerEquiv (L : X.Line) (d : ℕ) : (L ^ d).toMod.Equiv (power L.toMod d) := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact ModSh.Equiv.refl X.𝒪.self
  | succ d ih =>
    rw [pow_succ']
    exact ((L ^ d).toMod.tensorTwist L).symm.trans ((ModSh.Equiv.refl L.toMod).tensor ih)

/-- Raise the given map to the `d`-th tensor power, then flatten the target. -/
def tensorLinePower (f : L.toMod.Hom (power M k)) (d : ℕ) :
    (L ^ d).toMod.Hom (power M (k * d)) :=
  (powerBlocks M k d).toHom.comp ((powerMap f d).comp (linePowerEquiv L d).toHom)

variable [IsIntegral X]
local notation "η" => genericPoint X

/-- At the generic point both factors are vector spaces over the function field.
No flatness hypothesis on either sheaf is needed. -/
theorem powerMap_injective_generic (f : M.Hom N) (hf : Function.Injective (f η)) (d : ℕ) :
    Function.Injective (powerMap f d η) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  induction d with
  | zero => exact fun _ _ e => e
  | succ d ih =>
    exact TensorProduct.map_injective_of_flat_flat (f η) (powerMap f d η) hf ih

/-- The image of `1` detects injectivity from a line at the generic point. -/
theorem tensorLinePower_injective_generic (f : L.toMod.Hom (power M k))
    (hf : f η (1 : X.𝒪 η) ≠ 0) (d : ℕ) : Function.Injective (tensorLinePower f d η) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  have hi : Function.Injective (f η) := by
    intro a b e
    rw [← ModSh.lineCoeff_apply, ← ModSh.lineCoeff_apply] at e
    exact smul_left_injective (X.𝒪 η) hf e
  exact (powerBlocks M k d η).injective.comp
    ((powerMap_injective_generic f hi d).comp (linePowerEquiv L d η).injective)

/-- A section of `L ^ d / A` gives the first arrow in `A → L ^ d → M^{⊗(k*d)}`.
Keep its nonzero generic value rather than just nonvanishing of the global map. -/
theorem tensor_of_eff_power (f : L.toMod.Hom (power M k))
    (hf : f η (1 : X.𝒪 η) ≠ 0) (he : Eff (L ^ d / A)) :
    ∃ g : A.toMod.Hom (power M (k * d)), g η (1 : X.𝒪 η) ≠ 0 := by
  obtain ⟨s, hs, hs₀⟩ := eff_iff_atGen.mp he
  rw [div_eq_mul_inv, mul_comm] at hs
  let u : A.toMod.Hom (L ^ d).toMod := ModSh.homOfLine s (fun x _ => hs x)
  refine ⟨(tensorLinePower f d).comp u, ?_⟩
  apply (map_ne_zero_iff (tensorLinePower f d η) (tensorLinePower_injective_generic f hf d)).mpr
  change (1 : X.Fn) • X.atGen s ≠ 0
  rwa [one_smul]

/-- The multiplier may depend on `A`. This form also applies in degree zero. -/
theorem tensor_multiple_of_big_line [CompactSpace X] [QuasiSeparatedSpace X]
    (hL : Big L) (f : L.toMod.Hom (power M k)) (hf : f η (1 : X.𝒪 η) ≠ 0) (A : X.Line) :
    ∃ d : ℕ, 0 < d ∧ ∃ g : A.toMod.Hom (power M (k * d)), g η (1 : X.𝒪 η) ≠ 0 := by
  obtain ⟨d, hd, he⟩ := hL.exists_eff_div A
  exact ⟨d, hd, tensor_of_eff_power f hf he⟩

/-- Prescribe any auxiliary line and retain a strictly positive tensor degree. -/
theorem ample_tensor_of_big_line [CompactSpace X] [QuasiSeparatedSpace X]
    (hk : 0 < k) (hL : Big L) (f : L.toMod.Hom (power M k))
    (hf : f η (1 : X.𝒪 η) ≠ 0) (A : X.Line) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : A.toMod.Hom (power M m), g η (1 : X.𝒪 η) ≠ 0 := by
  obtain ⟨d, hd, g, hg⟩ := tensor_multiple_of_big_line hL f hf A
  exact ⟨k * d, Nat.mul_pos hk hd, g, hg⟩

variable {π : X ⟶ Sp ℂ} {D : Set X} {n ℓ : ℕ} {E : ModSh.{0,0,0} X.𝒪} {H : X.Line}
  {C : Chain (logCotangent π D) E} {i : H.toMod.Hom E}

/-- Apply the change of source to the ordinary cotangent tensors of the last
Higgs iterate, with exactly the inputs of `Chain.big_ordinary_tensor`. -/
theorem Chain.ample_ordinary_tensor [Nontrivial X] [IsProper π]
    (h : SNCN π D n) (hi : i ≠ 0) (hH : Big (H / boundaryLine D ^ ℓ))
    (hlen : C.p₀ ≤ ℓ) (hpiece : ∀ k, C.Last i k → (C.piece k).VB)
    (hweak : ∀ k, C.Last i k → ∀ v : (C.θ k).ker.mod η,
      v ≠ 0 → DiagonalAt (H / boundaryLine D ^ ℓ) v) (A : X.Line) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : A.toMod.Hom (power (cotangent π) m), g η (1 : X.𝒪 η) ≠ 0 := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨k, b, -, -, -, hd, hbig, f, hf⟩ :=
    Chain.big_ordinary_tensor (C := C) h hi hH hlen hpiece hweak
  exact ample_tensor_of_big_line hd hbig f hf A

#print axioms tensorLinePower
#print axioms tensorLinePower_injective_generic
#print axioms tensor_of_eff_power
#print axioms tensor_multiple_of_big_line
#print axioms ample_tensor_of_big_line
#print axioms Chain.ample_ordinary_tensor

end Positive.Active.Deng
end
