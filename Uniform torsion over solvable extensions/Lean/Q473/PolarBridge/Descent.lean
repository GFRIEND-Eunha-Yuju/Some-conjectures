import Q473.Polar.Bridge
import Q473.Polar.Inverse
import Q473.Polar.Marking

namespace Q473.PolarBridge

open Q473.Polar

variable {P u : ℕ} {G H L M I : Type*}
variable [AddCommGroup G] [AddCommGroup H] [AddCommGroup L] [AddCommGroup M]

private theorem levelChange_exists (p : PolarPrime P) (Z : G →+ G)
    (hN : ∀ x : G, (3 : ℕ) ^ u • x = 0) :
    ∃ T : (G × G) ≃+ (G × G), ∃ r s : ℤ, r * p.p + s * 3 ^ u = 1 ∧
      (∀ x, T x = r • polarNum p.p p.a p.c Z x) ∧
      (∀ x, T.symm x = r • polarInvNum p.p p.a p.c Z x) := by
  have hprod (x : G × G) : (3 : ℕ) ^ u • x = 0 := by
    exact Prod.ext (hN x.1) (hN x.2)
  obtain ⟨r, s, T, hs⟩ := exists_polar_level_equiv_nat p.prime p.mod_four hprod
    (polarNum p.p p.a p.c Z) (polarInvNum p.p p.a p.c Z)
    (polarInvNum_num p.p p.a p.c Z) (polarNum_invNum p.p p.a p.c Z)
  exact ⟨T, r, s, hs⟩

/-- The change of level basis is chosen before the Galois element. -/
noncomputable def levelChange (p : PolarPrime P) (Z : G →+ G)
    (hN : ∀ x : G, (3 : ℕ) ^ u • x = 0) : (G × G) ≃+ (G × G) :=
  Classical.choose (levelChange_exists p Z hN)

theorem levelChange_spec (p : PolarPrime P) (Z : G →+ G)
    (hN : ∀ x : G, (3 : ℕ) ^ u • x = 0) :
    ∃ r s : ℤ, r * p.p + s * 3 ^ u = 1 ∧
      (∀ x, levelChange p Z hN x = r • polarNum p.p p.a p.c Z x) ∧
      (∀ x, (levelChange p Z hN).symm x = r • polarInvNum p.p p.a p.c Z x) :=
  Classical.choose_spec (levelChange_exists p Z hN)

def blockAction (σ : G ≃+ G) : (G × G) ≃+ (G × G) := σ.prodCongr σ

theorem blockAction_apply (σ : G ≃+ G) (x : G × G) :
    blockAction σ x = (σ x.1, σ x.2) := rfl

theorem levelChange_commutes (p : PolarPrime P) (Z : G →+ G)
    (hN : ∀ x : G, (3 : ℕ) ^ u • x = 0) (σ : G ≃+ G)
    (hZ : ∀ x, σ (Z x) = Z (σ x)) (x : G × G) :
    blockAction σ (levelChange p Z hN x) = levelChange p Z hN (blockAction σ x) := by
  obtain ⟨r, _, _, hT, _⟩ := levelChange_spec p Z hN
  refine polar_level_equivariance (blockAction σ) _ _ r hT ?_ x
  intro y
  simp only [polarNum, AddMonoidHom.comp_apply, polarMix_apply, polarCore_apply,
    blockAction_apply, map_add, map_nsmul, map_zsmul, hZ]

/-- Compatibility data of a pair of geometric isomorphisms on homology
and on the common level group. The marking uses the two computed inverse
actions. Only the original shear block is required to be rational. -/
structure MarkedDescentData (p q : PolarPrime P) (Z : G →+ G)
    (hN : ∀ x : G, (3 : ℕ) ^ u • x = 0) (α : H ≃+ (G × G))
    (ρ : I → (L ≃+ M)) (f conjugate : I) where
  positive : 0 < u
  faithful : Function.Injective ρ
  σ : G ≃+ G
  rational : ∀ x, σ (Z x) = Z (σ x)
  F : (G × G) → (G × G)
  marking : ∀ z, F ((levelChange p Z hN).symm (α z)) =
    (levelChange q Z hN).symm (α z)
  source : L →+ (G × G)
  target : M →+ (G × G)
  kernel : ∀ y, target y = 0 → ∃ z, y = (3 : ℕ) ^ u • z
  normSq : M → ℕ
  definite : ∀ x, normSq x = 0 ↔ x = 0
  parallelogram : ∀ x y, normSq (x + y) + normSq (x - y) = 2 * normSq x + 2 * normSq y
  isometry : ∀ x, normSq (ρ conjugate x) = normSq (ρ f x)
  reduction : ∀ x, target (ρ f x) = F (source x)
  conjugation : ∀ x, target (ρ conjugate x) =
    blockAction σ (F ((blockAction σ).symm (source x)))

variable {p q : PolarPrime P} {Z : G →+ G}
  {hN : ∀ x : G, (3 : ℕ) ^ u • x = 0} {α : H ≃+ (G × G)}
  {ρ : I → (L ≃+ M)} {f conjugate : I}

theorem marked_iso_fixed (D : MarkedDescentData p q Z hN α ρ f conjugate) :
    conjugate = f := by
  apply D.faithful
  exact polar_marked_descent D.positive (blockAction D.σ)
    (levelChange p Z hN) (levelChange q Z hN) α D.F D.marking
    (levelChange_commutes p Z hN D.σ D.rational)
    (levelChange_commutes q Z hN D.σ D.rational)
    D.source D.target D.kernel D.normSq D.definite D.parallelogram
    (ρ f) (ρ conjugate) D.isometry D.reduction D.conjugation

theorem MarkedDescentData.fixed (D : MarkedDescentData p q Z hN α ρ f conjugate) :
    conjugate = f :=
  marked_iso_fixed D

end Q473.PolarBridge
