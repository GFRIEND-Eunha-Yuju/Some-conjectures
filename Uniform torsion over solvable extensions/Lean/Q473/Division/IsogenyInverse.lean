import Q473.Division.SimpleComplete

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {B C : AbelianVariety k}

/-- The same multiplier gives both compositions, by surjectivity on points. -/
theorem quasiInverse_both_of_points (f : GroundMap B C)
    (hs : Function.Surjective (f.app (CMBasePoint k))) [Finite (f.app (CMBasePoint k)).ker] :
    ∃ (n : ℕ) (r : GroundMap C B), 0 < n ∧ r.comp f = GroundMap.times B n ∧
      f.comp r = GroundMap.times C n := by
  obtain ⟨n,r,hn,hr⟩ := quasiInverse_of_points f hs
  refine ⟨n,r,hn,hr,groundMap_ext _ _ ?_⟩
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := hs y
  have e : r.app (CMBasePoint k) (f.app (CMBasePoint k) x) = n • x :=
    congrArg (fun g : GroundMap B B => g.app (CMBasePoint k) x) hr
  exact (congrArg (f.app (CMBasePoint k)) e).trans (map_nsmul (f.app (CMBasePoint k)) n x)

end Q473.Division
