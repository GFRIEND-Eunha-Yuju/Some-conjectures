import Mathlib
import Q473.DepthBridge.Primary

/-! The first level of the integral representation and its reduction modulo p. -/

namespace Q473.PrimeBridge

open Q473.DepthBridge

universe u v

variable {p : ℕ} [Fact p.Prime]

/-- The two reduction maps agree after identifying the two residue rings. -/
theorem levelOne_reduction (a : ℤ_[p]) :
    ZMod.ringEquivCongr (pow_one p) (PadicInt.toZModPow 1 a) = PadicInt.toZMod a := by
  let c := ZMod.ringEquivCongr (pow_one p)
  have h : c.toRingHom.comp (PadicInt.toZModPow 1) =
      (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    apply ZMod.ringHom_eq_of_ker_eq
    trans RingHom.ker (PadicInt.toZModPow 1 : ℤ_[p] →+* ZMod (p ^ 1))
    · ext b
      rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply]
      change c (PadicInt.toZModPow 1 b) = 0 ↔ PadicInt.toZModPow 1 b = 0
      constructor
      · exact fun hb => c.injective (hb.trans (map_zero c).symm)
      · intro hb
        rw [hb, map_zero]
    · rw [PadicInt.ker_toZModPow, pow_one, PadicInt.ker_toZMod,
        PadicInt.maximalIdeal_eq_span_p]
  exact DFunLike.congr_fun h a

/-- One nonzero coordinate vector works simultaneously for all stabilizers
of the original point, with no surjectivity hypothesis on the coordinates. -/
theorem levelOne_fixed_vector {N : Type} [Fintype N] [DecidableEq N]
    {Γ : Type u} {X : Type v} [Group Γ] [AddCommGroup X] [SMul Γ X]
    (τ : Γ →* Matrix.GeneralLinearGroup N ℤ_[p])
    (e : killedBy X p 1 →+ (N → ZMod (p ^ 1))) (he : Function.Injective e)
    (hrep : ∀ (z : Γ) (x y : killedBy X p 1), z • (x : X) = (y : X) →
      ((τ z).val.map (PadicInt.toZModPow 1)).mulVec (e x) = e y)
    (x : X) (hx : x ≠ 0) (hpx : p • x = 0) :
    ∃ v : N → ZMod p, v ≠ 0 ∧ ∀ σ : Γ, σ • x = x →
      ((τ σ).val.map PadicInt.toZMod).mulVec v = v := by
  let y : killedBy X p 1 := ⟨x, show (p ^ 1) • x = 0 by rwa [pow_one]⟩
  refine ⟨fun i => ZMod.ringEquivCongr (pow_one p) (e y i), ?_, ?_⟩
  · intro hz
    have hey : e y = 0 := by
      funext i
      apply (ZMod.ringEquivCongr (pow_one p)).injective
      exact (congrFun hz i).trans (map_zero (ZMod.ringEquivCongr (pow_one p))).symm
    have hy : y = 0 := he (hey.trans (map_zero e).symm)
    exact hx (congrArg (fun t : killedBy X p 1 => (t : X)) hy)
  · intro σ hσ
    funext i
    have hi := congrFun (hrep σ y y hσ) i
    change (∑ j, PadicInt.toZModPow 1 ((τ σ).val i j) * e y j) = e y i at hi
    have h := congrArg (ZMod.ringEquivCongr (pow_one p)) hi
    simp only [map_sum, map_mul, levelOne_reduction] at h
    exact h

end Q473.PrimeBridge
