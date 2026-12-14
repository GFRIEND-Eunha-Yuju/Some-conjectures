import Q473.HeightBridge.ChartRings
import Q473.HeightBridge.LineBundle

open AlgebraicGeometry

namespace Q473.Height.HyperplaneFrames

noncomputable section

universe u

variable {A D : Type*}

/-- A local generator of the hyperplane line bundle, measured in the
generic trivialization fixed by the normalized projective coordinate. -/
def H {F : Type*} (x : D → F) (j : A → D) (a : A) : F := x (j a)

theorem H_ne {F : Type*} [Zero F] (x : D → F) (j : A → D)
    (hne : ∀ a, x (j a) ≠ 0) : ∀ a, H x j a ≠ 0 := hne

variable (k : Type*) [Field k] (X : Scheme.{u}) [IsIntegral X]
    [Algebra k X.functionField]
    (constants : ∀ y c, algebraMap k X.functionField c ∈ ChartRings.stalkRing X y)
    (opens : A → X.Opens) (x : D → X.functionField) (j : A → D)
    (regular : ∀ a i y, y ∈ opens a → x i / x (j a) ∈ ChartRings.stalkRing X y)

include regular

/-- The two transition ratios come from opposite charts. -/
theorem H_unit (a b : A) :
    H x j a / H x j b ∈ ChartRings.overlap k (ChartRings.stalkRing X) constants
      (fun t => (opens t : Set X)) a b ∧
    H x j b / H x j a ∈ ChartRings.overlap k (ChartRings.stalkRing X) constants
      (fun t => (opens t : Set X)) a b := by
  constructor
  · intro y hy
    exact regular b (j a) y hy.2
  · intro y hy
    exact regular a (j b) y hy.1

/-- Supply the hyperplane part of the atlas from the projective coordinates.
The remaining transition data belong to the canonical bundle. -/
def lineAtlas (hne : ∀ a, x (j a) ≠ 0)
    (J : A → X.functionField) (hJ : ∀ a, J a ≠ 0)
    (transition : ∀ a b,
      J a / J b ∈ ChartRings.overlap k (ChartRings.stalkRing X) constants
        (fun t => (opens t : Set X)) a b ∧
      J b / J a ∈ ChartRings.overlap k (ChartRings.stalkRing X) constants
        (fun t => (opens t : Set X)) a b) : LineAtlas k X.functionField A where
  chart := ChartRings.chart k (ChartRings.stalkRing X) constants (fun a => (opens a : Set X))
  overlap := ChartRings.overlap k (ChartRings.stalkRing X) constants (fun a => (opens a : Set X))
  left := ChartRings.left k (ChartRings.stalkRing X) constants (fun a => (opens a : Set X))
  right := ChartRings.right k (ChartRings.stalkRing X) constants (fun a => (opens a : Set X))
  J := J
  H := H x j
  J_ne := hJ
  H_ne := H_ne x j hne
  J_unit := transition
  H_unit := H_unit k X constants opens x j regular

variable (L : LineAtlas k X.functionField A) (hH : L.H = H x j)
    (hchart : L.chart =
      ChartRings.chart k (ChartRings.stalkRing X) constants (fun a => (opens a : Set X)))

include hH hchart

theorem coordinate_mem (i : D) : x i ∈ L.Hyper := by
  change ∀ a, x i / L.H a ∈ L.chart a
  rw [hH, hchart]
  intro a y hy
  exact regular a i y hy

theorem one_mem (i₀ : D) (hnorm : x i₀ = 1) : (1 : X.functionField) ∈ L.Hyper := by
  rw [← hnorm]
  exact coordinate_mem k X constants opens x j regular L hH hchart i₀

/-- The distinguished nonzero section used to restrict to a hyperplane. -/
theorem exists_sigma (i₀ : D) (hnorm : x i₀ = 1) :
    ∃ σ : ↥L.Hyper, σ.val = 1 ∧ σ.val ≠ 0 ∧ σ ≠ 0 := by
  refine ⟨⟨1, one_mem k X constants opens x j regular L hH hchart i₀ hnorm⟩,
    rfl, one_ne_zero, ?_⟩
  intro h
  exact one_ne_zero (congrArg (fun z : ↥L.Hyper => z.val) h)

end

end Q473.Height.HyperplaneFrames
