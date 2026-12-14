import Q473.ModelBridge.RationalHomology

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge

variable {K : Type} [Field K] {A : AbelianVariety K}

theorem rational_action_of_ground_maps
    (X : SimpleData A) (H : RationalHomology (AlgebraicClosure K))
    (e : ∀ r : X.O, ∃ f : GroundMap X.B X.B, f.app (CMBasePoint _) = X.act r)
    (inj : ∀ f g : GroundMap X.B X.B,
      f.app (CMBasePoint _) = g.app (CMBasePoint _) → f = g) :
    ∃ ρ : X.O →+* Module.End ℚ (H.H X.B),
      ∀ (f : GroundMap X.B X.B) (r : X.O), f.app (CMBasePoint _) = X.act r →
        H.map f = ρ r := by
  choose m hm using e
  have hz : m 0 = groundZero X.B X.B := by
    apply inj
    rw [hm, map_zero]
    rfl
  have ho : m 1 = GroundMap.times X.B 1 := by
    apply inj
    rw [hm, map_one]
    apply AddMonoidHom.ext
    intro x
    exact (one_smul ℕ x).symm
  have hp (r t : X.O) : m (r * t) = (m r).comp (m t) := by
    apply inj
    rw [hm, map_mul, ← hm, ← hm]
    rfl
  let pair (r t : X.O) (b : Bool) := if b then m r else m t
  have ha (r t : X.O) : m (r + t) = groundSum (pair r t) := by
    apply inj
    rw [hm, map_add, ← hm, ← hm]
    apply AddMonoidHom.ext
    intro x
    change _ + _ = ∑ b, (pair r t b).app (CMBasePoint _) x
    simp [pair]
  let ρ : X.O →+* Module.End ℚ (H.H X.B) :=
    { toFun := fun r => H.map (m r)
      map_zero' := by
        ext x
        rw [hz, H.zero]
        rfl
      map_one' := by
        ext x
        rw [ho, H.times, Nat.cast_one, one_smul]
        rfl
      map_mul' := by
        intro r t
        ext x
        rw [hp, H.comp]
        rfl
      map_add' := by
        intro r t
        ext x
        rw [ha, H.sum]
        simp [pair] }
  refine ⟨ρ, fun f r hf => ?_⟩
  exact congrArg H.map (inj f (m r) (hf.trans (hm r).symm))

end Q473.ModelBridge
