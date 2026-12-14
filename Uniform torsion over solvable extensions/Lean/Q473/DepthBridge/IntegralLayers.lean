import Q473.DepthBridge.LayerPoints
import Q473.PrimeBridge.Lift

/-! Recovering the integral block matrix from its actions on torsion layers. -/

namespace Q473.DepthBridge

open Q473.PrimeBridge

variable {p : ℕ} {I N X : Type} [Fintype N] [AddCommGroup X]

private theorem layerPoint_endomorphism (E : LayerCoordinates p N X)
    (f : AddMonoid.End X) (M : Matrix N N ℤ) (n : ℕ) (hn : 0 < n)
    (hc : ∀ x y : killedBy X p n, f x.val = y.val → ∀ a,
      E.coord n hn y a = ∑ b : N, (M a b : ZMod (p ^ n)) * E.coord n hn x b)
    (u : N → ZMod (p ^ n)) :
    f (layerPoint E n u) =
      layerPoint E n (fun a => ∑ b : N, (M a b : ZMod (p ^ n)) * u b) := by
  let x := (E.coord n hn).symm u
  have hx : (p ^ n) • x.val = 0 := x.property
  have hy : (p ^ n) • f x.val = 0 := by rw [← map_nsmul, hx, map_zero]
  let y : killedBy X p n := ⟨f x.val, hy⟩
  have he : E.coord n hn y = fun a => ∑ b : N, (M a b : ZMod (p ^ n)) * u b := by
    funext a
    have hu : E.coord n hn x = u := (E.coord n hn).apply_symm_apply u
    rw [hc x y rfl a, hu]
  rw [← he, layerPoint_pos E n hn, layerPoint_pos E n hn, AddEquiv.symm_apply_apply]

variable [Fact p.Prime] [Fintype I]

/-- Equality of the point actions on every positive layer determines each
coefficient of the resulting integral vector. -/
theorem integral_layers (E : LayerCoordinates p N X)
    (f : I → I → AddMonoid.End X) (M : I → I → Matrix N N ℤ)
    (hc : ∀ i j (n : ℕ) (hn : 0 < n) (x y : killedBy X p n),
      f i j x.val = y.val → ∀ a,
        E.coord n hn y a = ∑ b : N, (M i j a b : ZMod (p ^ n)) * E.coord n hn x b)
    (u v : I × N → ℤ_[p])
    (he : ∀ (n : ℕ) (_ : 0 < n) (i : I),
      powerPoint E n (fun q => PadicInt.toZModPow n (v q)) i =
        ∑ j : I, f i j (powerPoint E n (fun q => PadicInt.toZModPow n (u q)) j)) :
    ∀ i a, v (i, a) = ∑ z : I × N, (M i z.1 a z.2 : ℤ_[p]) * u z := by
  intro i a
  apply padic_ext_positive
  intro n hn
  let w (j : I) (c : N) := ∑ b : N,
    (M i j c b : ZMod (p ^ n)) * PadicInt.toZModPow n (u (j, b))
  have hrow : (fun b => PadicInt.toZModPow n (v (i, b))) = ∑ j : I, w j := by
    apply layerPoint_injective E n
    rw [map_sum]
    refine (he n hn i).trans (Finset.sum_congr rfl ?_)
    intro j _
    exact layerPoint_endomorphism E (f i j) (M i j) n hn (hc i j n hn)
      (fun b => PadicInt.toZModPow n (u (j, b)))
  have ha := congrFun hrow a
  rw [Finset.sum_apply] at ha
  rw [map_sum, Fintype.sum_prod_type]
  simp only [map_mul, map_intCast]
  exact ha

end Q473.DepthBridge
