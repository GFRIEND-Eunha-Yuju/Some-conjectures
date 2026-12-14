import Q473.PrimeBridge.TorusDatum
import Q473.PrimeBridge.TorusLevels
import Q473.PrimeBridge.Intertwine
import Q473.Variety.CompatibleMatrix

/-! One uniformisation gives all torsion coordinates, in every integral basis. -/
noncomputable section
namespace Q473.PrimeBridge
open Q473.Main Q473.ModelBridge Q473.DepthBridge

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
    (data : ∀ i, TorusAction i (ρ i))

def torusFamily (i : Member g d) (p : ℕ) [Fact p.Prime]
    (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) :
    LayerCoordinates p (Fin (2*g)) i.variety.Points :=
  changeCoordinates (data i).basis c
    (torusLevels i.variety (data i).embedding (data i).torus p)

theorem torusFamily_action (i : Member g d) (p : ℕ) [Fact p.Prime]
    (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) (f : MemberOrder i)
    (n : ℕ) (hn : 0 < n) (x y : killedBy i.variety.Points p n)
    (h : f.val x.val = y.val) (a : Fin (2*g)) :
    (torusFamily ρ data i p c).coord n hn y a =
      ∑ j, (matrixAction (ρ i) c f a j : ZMod (p^n)) *
        (torusFamily ρ data i p c).coord n hn x j := by
  have hM := i.variety.divisionEquiv_matrix (data i).embedding (data i).torus
    (matrixAction (ρ i) (data i).basis f) (p ^ n)
    (pow_pos (Fact.out : p.Prime).pos n) x y (by
      intro j
      rw [← h]
      exact (data i).action f x.val j)
  have he := changeCoordinates_intertwine (ρ i) (data i).basis c
    (torusLevels i.variety (data i).embedding (data i).torus p) f n hn x y hM
  exact (congrFun he a).symm

end Q473.PrimeBridge
