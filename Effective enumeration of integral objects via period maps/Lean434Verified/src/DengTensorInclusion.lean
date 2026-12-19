import DengTensorLine

/-! # A big invertible subsheaf of an ordinary cotangent tensor power

Check injectivity on every stalk, not injectivity after taking residual
fibres. A line can vanish along a divisor in the latter sense. -/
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
variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp ℂ} {D : Set X} {n k ℓ : ℕ}
  {E M : ModSh.{0,0,0} X.𝒪} {H : X.Line}
local notation "η" => genericPoint X

/-- A morphism out of a vector bundle on an integral scheme has zero kernel
as soon as its generic kernel is zero. The target need not be locally free. -/
theorem injective_of_generic (f : E.Hom M) (hE : E.VB)
    (hf : Function.Injective (f η)) (x : X) : Function.Injective (f x) := by
  intro a b hab
  obtain ⟨s,hs,es⟩ := E.exists_regAt a
  obtain ⟨t,ht,et⟩ := E.exists_regAt b
  rw [← es, ← et] at hab ⊢
  have he := (f.regAt hs).eventuallyEq (f.regAt ht) hab
  exact (hE x).eq_of_generic hs ht (hf ((he.filter_mono (genericPoint_specializes x)).self_of_nhds))

/-- Evaluating at the single generic generator suffices for a line. -/
theorem line_injective (g : H.toMod.Hom M) (hg : g η (1 : X.𝒪 η) ≠ 0) :
    ∀ x, Function.Injective (g x) := by
  have hH : H.toMod.VBOfRank 1 := ModSh.vbOfRank_of_freeAt (fun x => H.freeAt x) (by simp)
  apply injective_of_generic g hH.vb
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  intro a b he
  rw [← ModSh.lineCoeff_apply, ← ModSh.lineCoeff_apply] at he
  exact smul_left_injective (X.𝒪 η) hg he

variable {C : Chain (logCotangent π D) E} {i : H.toMod.Hom E}

/-- Retain the actual big line and order of the terminal Higgs operator. -/
theorem Chain.big_ordinary_inclusion [Nontrivial X] [IsProper π]
    (h : SNCN π D n) (hi : i ≠ 0) (hH : Big (H / boundaryLine D ^ ℓ))
    (hlen : C.p₀ ≤ ℓ) (hpiece : ∀ k, C.Last i k → (C.piece k).VB)
    (hweak : ∀ k, C.Last i k → ∀ v : (C.θ k).ker.mod η,
      v ≠ 0 → DiagonalAt (H / boundaryLine D ^ ℓ) v) :
    ∃ k b : ℕ, C.Last i k ∧ 0 < k ∧ 0 < b ∧ 0 < k*(2*b) ∧ Big ((H / boundaryLine D ^ ℓ)^b) ∧
      ∃ g : ((H / boundaryLine D ^ ℓ)^b).toMod.Hom (power (cotangent π) (k*(2*b))),
        ∀ x, Function.Injective (g x) := by
  obtain ⟨k,b,hk,hk',hb,hd,hbig,g,hg⟩ :=
    Chain.big_ordinary_tensor (C := C) h hi hH hlen hpiece hweak
  exact ⟨k,b,hk,hk',hb,hd,hbig,g,line_injective g hg⟩

#print axioms injective_of_generic
#print axioms line_injective
#print axioms Chain.big_ordinary_inclusion
end Positive.Active.Deng
end
