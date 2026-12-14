import Q473.Division.PoincareProjection
import Q473.Division.IncludedFactor
import Q473.Division.InfinitePoints

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge Q473.ModelBridge
namespace Q473.Division

/-- Vanishing of a coordinate map would embed all the points of a positive-
dimensional variety in the finite kernel of the addition map. -/
theorem PoincareFactors.nonzero {k : Type} [Field k] [IsAlgClosed k] {P : AbelianVariety k}
    (s : PoincareFactors P) [Finite (s.addition (CMBasePoint k)).ker]
    (b : s.I) (i : Fin (s.count b)) : (s.inc b i).app (CMBasePoint k) ≠ 0 := by
  classical
  intro h
  let j : (s.B b).sections (CMBasePoint k) → (s.addition (CMBasePoint k)).ker := fun x =>
    ⟨Pi.single (⟨b,i⟩ : s.index) x, by
      rw [AddMonoidHom.mem_ker, s.addition_single, h, AddMonoidHom.zero_apply]⟩
  apply not_finite_iff_infinite.mpr (infinite_closed_points (s.B b) (s.simple b).1)
  apply Finite.of_injective j
  intro x y e
  have he := congrArg (fun z : (s.addition (CMBasePoint k)).ker => z.val ⟨b,i⟩) e
  simpa [j] using he

/-- From the ordinary one-directional addition isogeny to projections and
relations between actual morphisms of abelian varieties. -/
theorem geometricIsogenyDecomposition (h : PoincareDecomposition) :
    GeometricIsogenyDecomposition := by
  intro K _ _ A P
  obtain ⟨s,hs,hk⟩ := h (K := K) P.variety
  obtain ⟨n,proj,hn,hsum,hdiag,hoff⟩ := s.projection_exists hs
  let X (b : s.I) := includedFactor P (s.B b) (s.simple b) (s.inc b ⟨0,s.pos b⟩)
    (s.nonzero b ⟨0,s.pos b⟩)
  exact ⟨{
    I := s.I
    X := X
    count := s.count
    n := n
    pos := hn
    proj := proj
    inc := s.inc
    sum := hsum
    diag := hdiag
    off := hoff
    distinct := s.independent }⟩

end Q473.Division
