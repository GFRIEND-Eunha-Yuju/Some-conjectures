import DengTensorDeterminant
import DengAmpleTensor

/-! # Untwisted cotangent tensors: the two positivity steps

Campana--Păun, arXiv:1508.02456v4, Theorem 8.5 and Corollary 8.6,
restricted to empty boundary and epsilon zero. A prescribed-source
argument lets us use just the trivial source and a single canonical twist
in the first step. The two geometric positivity statements are inputs,
not consequences of the determinant calculation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open Higgs SymBoundary
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {D : Set X} {n k ℓ : ℕ}
    {E M : ModSh.{0,0,0} X.𝒪} {H : X.Line}

/-- The canonical twist version needed here only tests nonvanishing of a
single global section. It is not a universal assertion about all twists. -/
def CanonicalTest (π : X ⟶ Sp ℂ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ g : (1 : X.Line).toMod.Hom ((power (cotangent π) m).twist (canonical π)),
    (∀ x, Function.Injective (g x)) → Approximable (canonical π)

/-- Positivity of a determinant only for the quotient by a given big line,
encoded by the determinant of its two-term presentation. -/
def QuotientTest (π : X ⟶ Sp ℂ) (L : X.Line) : Prop :=
  Approximable (canonical π) → ∀ m : ℕ, 0 < m →
    ∀ g : L.toMod.Hom (power (cotangent π) m), (∀ x, Function.Injective (g x)) →
      Approximable ((power (cotangent π) m).detLine / L)

variable [IsIntegral X]
local notation "η" => genericPoint X

/-- Tensor an inverse-line section with the line. -/
theorem unit_twist_inclusion (f : (H⁻¹).toMod.Hom M) (hf : f η (1 : X.𝒪 η) ≠ 0) :
    ∃ g : (1 : X.Line).toMod.Hom (M.twist H), ∀ x, Function.Injective (g x) := by
  have hs := ModSh.twRegOn_lineCoeff (U := Set.univ) f
  rw [inv_inv] at hs
  let t : (M.twist H).Raw := fun x => ModSh.lineCoeff f x
  let g : (1 : X.Line).toMod.Hom (M.twist H) := ModSh.homOfLine t (by
    rw [inv_one]
    intro x hx
    apply ModSh.twist_one_regAt.mpr
    exact hs hx)
  refine ⟨g, line_injective g ?_⟩
  change (1 : X.𝒪 η) • t η ≠ 0
  rw [one_smul]
  exact hf

/-- The first positivity step uses no divisor other than the canonical
bundle. The degree is a positive multiple of the original one. -/
theorem canonical_twisted_tensor [CompactSpace X] [QuasiSeparatedSpace X]
    (hk : 0 < k) (hH : Big H) (f : H.toMod.Hom (power (cotangent π) k))
    (hf : f η (1 : X.𝒪 η) ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ 0 < k * d ∧ ∃ g : (1 : X.Line).toMod.Hom
      ((power (cotangent π) (k*d)).twist (canonical π)), ∀ x, Function.Injective (g x) := by
  obtain ⟨d,hd,g,hg⟩ := tensor_multiple_of_big_line hH f hf (canonical π)⁻¹
  exact ⟨d,hd,Nat.mul_pos hk hd,unit_twist_inclusion g hg⟩

/-- The remaining two inputs do not assume bigness of the canonical bundle.
The comparison for the quotient need only concern the original tensor degree. -/
theorem big_of_ordinary_tensor [Nontrivial X] [IsProper π]
    (h : (cotangent π).VBOfRank n) (hk : 0 < k) (hH : Big H)
    (f : H.toMod.Hom (power (cotangent π) k)) (hf : f η (1 : X.𝒪 η) ≠ 0)
    (hcan : CanonicalTest π) (hq : QuotientTest π H) : Big (canonical π) := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨d,_,hd,g,hg⟩ := canonical_twisted_tensor hk hH f hf
  exact big_of_tensor_det h k hH (hq (hcan (k*d) hd g hg) k hk f (line_injective f hf))

#print axioms unit_twist_inclusion
#print axioms canonical_twisted_tensor
#print axioms big_of_ordinary_tensor
end Positive.Active.Deng
end
