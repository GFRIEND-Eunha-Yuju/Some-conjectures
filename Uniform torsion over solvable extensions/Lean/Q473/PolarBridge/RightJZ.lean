import Q473.Polar.Corners
import Q473.ModelBridge.Representatives

/-! Fixed-rank Jordan–Zassenhaus for the opposite order supplies the
finite list of right ideals needed to recover unpolarized factors. -/

noncomputable section
namespace Q473.PolarBridge

open Q473.Polar Q473.ModelBridge

/-- The left Sᵐᵒᵖ-lattices needed here have rank at most that of S. -/
def RightJZ (S : Type) [Ring S] : Prop :=
  ∀ n : ℕ, n ≤ Module.finrank ℤ S → JordanZassenhaus.{0} Sᵐᵒᵖ (Fin n)

variable {S : Type} [Ring S]

private def rightMultiplication (a r : S) :
    ↥(fixedRightIdeal a) →+ ↥(fixedRightIdeal a) where
  toFun x := fixedRightMul x r
  map_zero' := Subtype.ext (zero_mul r)
  map_add' x y := Subtype.ext (add_mul x.val y.val r)

/-- Opposite multiplication reverses the two right factors, as required
for composition of integral endomorphisms. -/
private def oppositeAction (a : S) : Sᵐᵒᵖ →+* Module.End ℤ ↥(fixedRightIdeal a) where
  toFun r := (rightMultiplication a r.unop).toIntLinearMap
  map_zero' := by
    apply LinearMap.ext
    exact fun x => Subtype.ext (mul_zero x.val)
  map_one' := by
    apply LinearMap.ext
    exact fun x => Subtype.ext (mul_one x.val)
  map_add' r s := by
    apply LinearMap.ext
    exact fun x => Subtype.ext (mul_add x.val r.unop s.unop)
  map_mul' r s := by
    apply LinearMap.ext
    exact fun x => Subtype.ext (mul_assoc x.val s.unop r.unop).symm

private def idealInclusion (a : S) : ↥(fixedRightIdeal a) →ₗ[ℤ] S :=
  (fixedRightIdeal a).subtype.toIntLinearMap

private theorem idealInclusion_injective (a : S) : Function.Injective (idealInclusion a) :=
  fun _ _ h => Subtype.ext h

variable [Module.Finite ℤ S] [Module.Free ℤ S]

private theorem representatives_at_rank (h : RightJZ S) (n : ℕ)
    (hn : n ≤ Module.finrank ℤ S) :
    ∃ t : Set S, t.Finite ∧ ∀ a : S, a * a = a →
      Module.finrank ℤ ↥(fixedRightIdeal a) = n →
      ∃ b ∈ t, b * b = b ∧ Nonempty (RightIdealIso a b) := by
  classical
  let I := {a : S // a * a = a ∧ Module.finrank ℤ ↥(fixedRightIdeal a) = n}
  have coords (i : I) : Nonempty (↥(fixedRightIdeal i.val) ≃ₗ[ℤ] (Fin n → ℤ)) := by
    letI : Module.Finite ℤ ↥(fixedRightIdeal i.val) :=
      Module.Finite.of_injective (idealInclusion i.val) (idealInclusion_injective i.val)
    letI : Module.Free ℤ ↥(fixedRightIdeal i.val) :=
      Module.Free.of_equiv
        (LinearEquiv.ofInjective (idealInclusion i.val) (idealInclusion_injective i.val)).symm
    exact ⟨(Module.finBasisOfFinrankEq ℤ _ i.property.2).equivFun⟩
  obtain ⟨s, hs, cover⟩ := h n hn I (fun i => ↥(fixedRightIdeal i.val)) coords
    (fun i => oppositeAction i.val)
  refine ⟨Subtype.val '' s, hs.image _, ?_⟩
  intro a ha hdim
  obtain ⟨j, hj, φ, intertwines⟩ := cover ⟨a, ha, hdim⟩
  refine ⟨j.val, ⟨j, hj, rfl⟩, j.property.1, ⟨⟨φ.toAddEquiv, ?_⟩⟩⟩
  exact fun x r => intertwines (MulOpposite.op r) x

/-- Take the finite union of the actual ideal representatives in all
ranks, including rank zero. -/
theorem RightJZ.representatives (h : RightJZ S) :
    ∃ t : Set S, t.Finite ∧ ∀ a : S, a * a = a →
      ∃ b ∈ t, b * b = b ∧ Nonempty (RightIdealIso a b) := by
  classical
  choose t ht cover using fun k : Fin (Module.finrank ℤ S + 1) =>
    representatives_at_rank h k.val (Nat.le_of_lt_succ k.isLt)
  refine ⟨⋃ k, t k, Set.finite_iUnion ht, ?_⟩
  intro a ha
  have hdim : Module.finrank ℤ ↥(fixedRightIdeal a) ≤ Module.finrank ℤ S :=
    LinearMap.finrank_le_finrank_of_injective (idealInclusion_injective a)
  obtain ⟨b, hb, hb', hphi⟩ := cover ⟨_, Nat.lt_succ_of_le hdim⟩ a ha rfl
  exact ⟨b, Set.mem_iUnion.mpr ⟨_, hb⟩, hb', hphi⟩

end Q473.PolarBridge
