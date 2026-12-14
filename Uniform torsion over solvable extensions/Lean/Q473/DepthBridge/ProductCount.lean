import Mathlib

namespace Q473.DepthBridge

/-- A fixed torsion point of the product projection is determined by its
coordinates in the first factor. The complementary group can be infinite. -/
theorem projected_torsion_bound {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] {r g : ℕ} (E : Z ≃+ ((Fin r → X) × Y)) (e : AddMonoid.End Z)
    (he : ∀ z, E (e z) = ((E z).1, 0)) (n : ℕ) (hn : 0 < n)
    (hf : {x : X | n • x = 0}.Finite) (hb : {x : X | n • x = 0}.ncard ≤ n ^ (2 * g)) :
    {z : Z | e z = z ∧ n • z = 0}.Finite ∧
    {z : Z | e z = z ∧ n • z = 0}.ncard ≤ n ^ (2 * (r * g)) := by
  let f : {z : Z // e z = z ∧ n • z = 0} → Fin r → {x : X // n • x = 0} :=
    fun z i => ⟨(E z.val).1 i, by
      have hz : n • E z.val = 0 := by rw [← map_nsmul, z.property.2, map_zero]
      exact congrArg (fun w : (Fin r → X) × Y => w.1 i) hz⟩
  have hinj : Function.Injective f := by
    intro z w h
    have hfirst : (E z.val).1 = (E w.val).1 := by
      funext i
      exact congrArg Subtype.val (congrFun h i)
    apply Subtype.ext
    apply E.injective
    calc
      E z.val = ((E z.val).1, 0) := (congrArg E z.property.1).symm.trans (he z.val)
      _ = ((E w.val).1, 0) := by rw [hfirst]
      _ = E w.val := (he w.val).symm.trans (congrArg E w.property.1)
  haveI : Finite {x : X // n • x = 0} := hf.to_subtype
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective f hinj), ?_⟩
  rw [← Nat.card_coe_set_eq] at hb ⊢
  refine (Nat.card_le_card_of_injective f hinj).trans ?_
  rw [Nat.card_fun, Nat.card_fin]
  refine (Nat.pow_le_pow_left hb r).trans_eq ?_
  rw [← pow_mul, Nat.mul_assoc, Nat.mul_comm g r]

end Q473.DepthBridge
