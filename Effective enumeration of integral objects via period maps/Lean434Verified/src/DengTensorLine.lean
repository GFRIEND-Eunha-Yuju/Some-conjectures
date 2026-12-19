import DengTensorTranspose
import DengPowerBlocks
import DengPositiveOrder

/-! # A big line mapping into ordinary cotangent tensors

Deng (6.8), last nonzero order. This gives a sheaf map into the actual
right-associated tensor power. In particular no global quotient of the
cotangent bundle is used. The positivity theorem for cotangent tensors
is a separate step.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology
open scoped TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open Higgs SymBoundary
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {D : Set X} {n k ℓ d : ℕ}
  {E M K : ModSh.{0,0,0} X.𝒪} {H : X.Line}

/-- A multilinear map on the dual, nonzero at `x`, yields a regular
section of the ordinary tensor power with coefficients, nonzero at `x`.
The test tuple need not be diagonal or extend away from `x`. -/
theorem tensor_section (hM : M.VB) (x : X)
    (φ : ModSh.Multi (fun _ : Fin d => cotDual hM) K)
    (v : Fin d → cotDual hM x) (hne : φ x v ≠ 0) :
    ∃ s : (K.tensor (power M d)).Raw,
      (K.tensor (power M d)).RegOn Set.univ s ∧ s x ≠ 0 := by
  induction d generalizing K with
  | zero =>
    let w : ∀ i : Fin 0, (cotDual hM).Raw := fun i => Fin.elim0 i
    let a : K.Raw := fun y => φ y (fun i => w i y)
    have ha (y : X) : K.RegAt y a := φ.regAt (v := w) (fun i => Fin.elim0 i)
    have hn : a x ≠ 0 := by
      simpa only [a, show (fun i => w i x) = v from Subsingleton.elim _ _] using hne
    refine ⟨fun y => K.tensorRid.symm y (a y), fun y _ => K.tensorRid.symm.toHom.regAt (ha y), ?_⟩
    exact (K.tensorRid.symm x).map_ne_zero_iff.mpr hn
  | succ d ih =>
    have hn : tensorizeLast hM φ x (Fin.init v) ≠ 0 := by
      intro hz
      apply hne
      rw [← tensorizeLast_apply hM φ x v, hz, map_zero, LinearMap.zero_apply]
    obtain ⟨s,hs,hn'⟩ := ih (tensorizeLast hM φ) (Fin.init v) hn
    let e := K.tensorAssoc M (power M d)
    exact ⟨fun y => e y (s y), fun _ hy => e.toHom.regAt (hs hy),
      (e x).map_ne_zero_iff.mpr hn'⟩

/-- Convert the inverse-line coefficient into the domain of a morphism. -/
theorem tensor_line_of_dual (hM : M.VB) (x : X)
    (φ : ModSh.Multi (fun _ : Fin d => cotDual hM) (H⁻¹).toMod)
    (v : Fin d → cotDual hM x) (hne : φ x v ≠ 0) :
    ∃ g : H.toMod.Hom (power M d), g x (1 : X.𝒪 x) ≠ 0 := by
  obtain ⟨s,hs,hn⟩ := tensor_section hM x φ v hne
  let e := (power M d).tensorTwist H⁻¹
  let t : (power M d).Raw := fun y => e y (s y)
  have ht : (power M d).TwRegOn H⁻¹ Set.univ t := fun _ hy => e.toHom.regAt (hs hy)
  refine ⟨ModSh.homOfLine t ht, ?_⟩
  rw [ModSh.homOfLine_apply, one_smul]
  exact (e x).map_ne_zero_iff.mpr hn

variable [IsIntegral X]
local notation "η" => genericPoint X

/-- Form a tensor on the entire target M, without line projections. -/
theorem tensor_line_of_kernel (hM : M.VB) (u : H.toMod.Hom (K.tensor M))
    {a : H.toMod η} (hu : u η a ≠ 0)
    (hweak : ∀ v : K η, v ≠ 0 → DiagonalAt H v) :
    ∃ b : ℕ, 0 < b ∧ ∃ g : (H^b).toMod.Hom (power M (2*b)), g η (1 : X.𝒪 η) ≠ 0 := by
  obtain ⟨b,hb,ψ,f,hf⟩ := big_tensor_dual hM u hu hweak
  exact ⟨b,hb,tensor_line_of_dual hM η ψ (fun _ => f) hf⟩

variable {C : Chain (logCotangent π D) E} {i : H.toMod.Hom E}

/-- The exponent and the domain are tied to the actual terminal order
and the same big twist used to clear the boundary. -/
theorem Chain.Last.ordinary_tensor (hk : C.Last i k) (h : SNCN π D n)
    (hle : k ≤ ℓ) (hpiece : (C.piece k).VB)
    (hweak : ∀ v : (C.θ k).ker.mod η, v ≠ 0 → DiagonalAt (H / boundaryLine D ^ ℓ) v) :
    ∃ b : ℕ, 0 < b ∧ ∃ g : ((H / boundaryLine D ^ ℓ)^b).toMod.Hom
      (power (cotangent π) (k*(2*b))), g η (1 : X.𝒪 η) ≠ 0 := by
  obtain ⟨u,hu⟩ := hk.clear h hpiece hle
  have hm := power_vb h.dim.cot.vb k
  obtain ⟨a,ha⟩ := generic_kernel_tensor (C.θ k) hpiece hm u hu.1
  obtain ⟨b,hb,f,hf⟩ := tensor_line_of_kernel hm u ha hweak
  let e := powerBlocks (cotangent π) k (2*b)
  exact ⟨b,hb,e.toHom.comp f,(e η).map_ne_zero_iff.mpr hf⟩

/-- Positive degree, bigness and generic nonvanishing, simultaneously. -/
theorem Chain.big_ordinary_tensor [Nontrivial X] [IsProper π]
    (h : SNCN π D n) (hi : i ≠ 0) (hH : Big (H / boundaryLine D ^ ℓ))
    (hlen : C.p₀ ≤ ℓ) (hpiece : ∀ k, C.Last i k → (C.piece k).VB)
    (hweak : ∀ k, C.Last i k → ∀ v : (C.θ k).ker.mod η,
      v ≠ 0 → DiagonalAt (H / boundaryLine D ^ ℓ) v) :
    ∃ k b : ℕ, C.Last i k ∧ 0 < k ∧ 0 < b ∧ 0 < k*(2*b) ∧ Big ((H / boundaryLine D ^ ℓ)^b) ∧
      ∃ g : ((H / boundaryLine D ^ ℓ)^b).toMod.Hom (power (cotangent π) (k*(2*b))),
        g η (1 : X.𝒪 η) ≠ 0 := by
  obtain ⟨k,hk⟩ : ∃ k, C.Last i k := C.exists_max i hi
  have hle := hk.1.trans hlen
  have hp := hk.pos_of_diagonal h hH hle (hpiece k hk) (hweak k hk)
  obtain ⟨b,hb,g,hg⟩ := hk.ordinary_tensor h hle (hpiece k hk) (hweak k hk)
  exact ⟨k,b,hk,hp,hb,Nat.mul_pos hp (Nat.mul_pos (by decide) hb),hH.pow hb,g,hg⟩

#print axioms tensor_line_of_dual
#print axioms Chain.Last.ordinary_tensor
#print axioms Chain.big_ordinary_tensor
end Positive.Active.Deng
end
