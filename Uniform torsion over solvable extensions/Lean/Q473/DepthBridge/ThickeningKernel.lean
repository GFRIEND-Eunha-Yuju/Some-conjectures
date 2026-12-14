import Q473.DepthBridge.BlockTopology
import Q473.DepthBridge.GLReduction
import Q473.Limit.PadicReduction
import Q473.Limit.Reduction

/-! Realization of a lattice thickening as the inverse image of a finite subgroup. -/

namespace Q473.DepthBridge

open Q473.Limit

/-- The residue classes of integral points of the rational subspace form an
additive subgroup. Its full inverse image is the given thickening. -/
private theorem exists_reduction_subgroup (p : ℕ) [Fact p.Prime]
    (ι : Type) [Fintype ι] (k : ℕ) (W : Submodule ℚ_[p] (ι → ℚ_[p])) :
    ∃ V : AddSubgroup (ι → ZMod (p ^ k)), ∀ x : ↥(padicLattice p ι),
      padicReduction p ι k x ∈ V ↔ x ∈ thickening (padicLattice p ι) W (p : ℚ_[p]) k := by
  let V : AddSubgroup (ι → ZMod (p ^ k)) :=
    { carrier := padicReduction p ι k '' {x : ↥(padicLattice p ι) | x.val ∈ W}
      zero_mem' := by
        refine ⟨padicLatticeEquiv p ι 0, ?_, ?_⟩
        · exact W.zero_mem
        · funext a
          exact map_zero (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k))
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        refine ⟨padicLatticeEquiv p ι ((padicLatticeEquiv p ι).symm x +
          (padicLatticeEquiv p ι).symm y), ?_, ?_⟩
        · exact W.add_mem (show x.val ∈ W from hx) (show y.val ∈ W from hy)
        · funext a
          exact map_add (PadicInt.toZModPow k) ((padicLatticeEquiv p ι).symm x a)
            ((padicLatticeEquiv p ι).symm y a)
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨padicLatticeEquiv p ι (-(padicLatticeEquiv p ι).symm x), ?_, ?_⟩
        · exact W.neg_mem (show x.val ∈ W from hx)
        · funext a
          exact map_neg (PadicInt.toZModPow k) ((padicLatticeEquiv p ι).symm x a) }
  refine ⟨V, fun x => ?_⟩
  exact Set.ext_iff.mp (saturation_eq_thickening (k := k) (padicLattice p ι) W (p : ℚ_[p])
    (padicReduction p ι k) (padicReduction_eq_iff p ι k)) x

/-- The subgroup is independent of the acting group. Any subgroup preserving
the thickening acts on its residue classes by the reduced block matrices. -/
theorem exists_thickeningKernel (p : ℕ) [Fact p.Prime] (N : Type) [Fintype N] [DecidableEq N]
    (r k : ℕ) (W : Submodule ℚ_[p] (Fin r × N → ℚ_[p])) :
    letI := padicBlockAction p N (Matrix.GeneralLinearGroup N ℤ_[p]) r
    ∃ V : AddSubgroup (Fin r × N → ZMod (p ^ k)),
      (∀ x : ↥(padicLattice p (Fin r × N)), padicReduction p (Fin r × N) k x ∈ V ↔
        x ∈ thickening (padicLattice p (Fin r × N)) W (p : ℚ_[p]) k) ∧
      ∀ U : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]),
        (∀ g : Matrix.GeneralLinearGroup N ℤ_[p], g ∈ U →
          ∀ x ∈ thickening (padicLattice p (Fin r × N)) W (p : ℚ_[p]) k,
            g • x ∈ thickening (padicLattice p (Fin r × N)) W (p : ℚ_[p]) k) →
        ∀ g : Matrix.GeneralLinearGroup N ℤ_[p], g ∈ U →
          ∀ z : Fin r × N → ZMod (p ^ k), z ∈ V →
            (fun i : Fin r × N =>
              (g.val.map (PadicInt.toZModPow k)).mulVec (fun a => z (i.1, a)) i.2) ∈ V := by
  letI := padicBlockAction p N (Matrix.GeneralLinearGroup N ℤ_[p]) r
  obtain ⟨V, hV⟩ := exists_reduction_subgroup p (Fin r × N) k W
  refine ⟨V, hV, ?_⟩
  intro U hU g hg z hz
  obtain ⟨x, rfl⟩ := padicReduction_surjective p (Fin r × N) k z
  have heq : padicReduction p (Fin r × N) k (g • x) =
      (fun i : Fin r × N => (g.val.map (PadicInt.toZModPow k)).mulVec
        (fun a => padicReduction p (Fin r × N) k x (i.1, a)) i.2) :=
    funext fun i => congrFun (glReduction_apply p N k g (padicBlock p N x i.1)) i.2
  rw [← heq]
  exact (hV _).mpr (hU g hg x ((hV x).mp hz))

end Q473.DepthBridge
