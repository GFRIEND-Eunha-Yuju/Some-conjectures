import Q473.DepthBridge.Concrete
import Q473.ModelBridge.Actual

/-! The product Tate action on geometric points of a specified abelian variety. -/

namespace Q473.DepthBridge

open Q473.Limit Q473.Rank Q473.ModelBridge Q473.Variety

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {N I R H : Type}
    [Fintype N] [DecidableEq N] [Fintype I] [Ring R] [AddCommGroup H]

/-- The projection and both corner maps are actual endomorphisms of A.
Finite-level injections intertwine the Tate action with evaluation on points. -/
def ActualQuotient (A : AbelianVariety K) (ρ : R →+* Module.End ℤ H)
    (b : H ≃ₗ[ℤ] (N → ℤ)) (S : Set ↥(padicLattice p (I × N))) (k m : ℕ) : Prop :=
  ∃ (e q q' : ↥(fixedEndRing A ⊥))
    (act : ↥(fixedEndRing A ⊥) →+*
      Module.End ℤ_[p] (((I × N) → ℤ_[p]) × ((I × N) → ℤ_[p])))
    (points : ∀ a, (TateLevel p (I × N) a × TateLevel p (I × N) a) →+ A.Points),
    CornerPair e q q' (p ^ k) ∧
    (∀ u v, act e (u, v) = (u, 0)) ∧
    (∀ a, Function.Injective (points a)) ∧
    (∀ a (t : ↥(fixedEndRing A ⊥)) u v,
      t.val (points a (levelMap p (I × N) a u, levelMap p (I × N) a v)) =
        points a (levelMap p (I × N) a (act t (u, v)).1,
          levelMap p (I × N) a (act t (u, v)).2)) ∧
    (∀ n : ℕ, 0 < n →
      {z : A.Points | e.val z = z ∧ n • z = 0}.Finite ∧
      {z : A.Points | e.val z = z ∧ n • z = 0}.ncard ≤ n ^ (2 * m)) ∧
    (∀ u, q.val (points k (levelMap p (I × N) k u, 0)) = 0 ↔
      padicLatticeEquiv p (I × N) u ∈ S) ∧
    (∀ t : ↥(fixedEndRing A ⊥), ∃ f : I → I → R, ∀ u i a, (act t (u, 0)).1 (i, a) =
      ∑ z : I × N, (matrixAction ρ b (f i z.1) a z.2 : ℤ_[p]) * u z)

/-- The fixed endomorphism ring acts on geometric points by evaluation. -/
theorem ActualQuotient.toTateQuotient {A : AbelianVariety K}
    {ρ : R →+* Module.End ℤ H} {b : H ≃ₗ[ℤ] (N → ℤ)}
    {S : Set ↥(padicLattice p (I × N))} {k m : ℕ}
    (h : ActualQuotient A ρ b S k m) :
    TateQuotient ρ b S k m ↥(fixedEndRing A ⊥) := by
  obtain ⟨e, q, q', act, points, hcorner, hproj, hinj, hcompat, htors, hkernel, hblocks⟩ := h
  letI pointAction : Module ↥(fixedEndRing A ⊥) A.Points :=
    { smul := fun t x => t.val x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun t => map_zero t.val
      smul_add := fun t x y => map_add t.val x y
      zero_smul := fun _ => rfl
      add_smul := fun _ _ _ => rfl }
  let P : ProductRealization p (I × N) ↥(fixedEndRing A ⊥) A.Points e :=
    { act := act
      proj := hproj
      points := points
      inj := hinj
      compat := hcompat }
  exact ⟨A.Points, inferInstance, pointAction, e, q, q', P, hcorner, htors, hkernel, hblocks⟩

end Q473.DepthBridge
