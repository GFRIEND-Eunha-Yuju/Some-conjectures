import Q473.PrimeBridge.StableLift
import Q473.PrimeBridge.LevelOne

/-! First-level residue subspaces as kernels in the full tower of Tate quotients. -/

namespace Q473.DepthBridge

open Q473.PrimeBridge Q473.Limit

/-- Pull the additive subgroup underlying the subspace back along the
coordinatewise identification of the two residue rings at level one. -/
theorem exists_firstLevelKernel {p : ℕ} [Fact p.Prime] {I N : Type} [Fintype I] [Fintype N]
    (W : Submodule (ZMod p) (I × N → ZMod p)) :
    ∃ V : AddSubgroup (I × N → ZMod (p ^ 1)), ∀ x : ↥(padicLattice p (I × N)),
      padicReduction p (I × N) 1 x ∈ V ↔ x ∈ firstLevel W := by
  let f : (I × N → ZMod (p ^ 1)) →+ (I × N → ZMod p) :=
    { toFun := fun z i => ZMod.ringEquivCongr (pow_one p) (z i)
      map_zero' := funext fun _ => map_zero (ZMod.ringEquivCongr (pow_one p))
      map_add' := fun x y => funext fun i =>
        map_add (ZMod.ringEquivCongr (pow_one p)) (x i) (y i) }
  refine ⟨W.toAddSubgroup.comap f, fun x => ?_⟩
  have heq : f (padicReduction p (I × N) 1 x) =
      (fun i => PadicInt.toZMod ((padicLatticeEquiv p (I × N)).symm x i)) :=
    funext fun i => levelOne_reduction ((padicLatticeEquiv p (I × N)).symm x i)
  change f (padicReduction p (I × N) 1 x) ∈ W ↔
    (fun i => PadicInt.toZMod ((padicLatticeEquiv p (I × N)).symm x i)) ∈ W
  rw [heq]

end Q473.DepthBridge
