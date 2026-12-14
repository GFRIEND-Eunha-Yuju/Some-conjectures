import Q473.HeightBridge.ChartDomain

/-! Chart rings as intersections of local rings in the function field. -/

open CategoryTheory AlgebraicGeometry

namespace Q473.Height.ChartRings

noncomputable section

section Intersections

variable (k : Type*) [Field k] {F T A : Type*} [Field F] [Algebra k F]
    (R : T → Subring F) (constants : ∀ x c, algebraMap k F c ∈ R x)

def ring (U : Set T) : Subalgebra k F where
  carrier := {z | ∀ x ∈ U, z ∈ R x}
  mul_mem' hz hw x hx := (R x).mul_mem (hz x hx) (hw x hx)
  add_mem' hz hw x hx := (R x).add_mem (hz x hx) (hw x hx)
  zero_mem' x _ := (R x).zero_mem
  one_mem' x _ := (R x).one_mem
  algebraMap_mem' c x _ := constants x c

variable (U : A → Set T)

def chart (a : A) : Subalgebra k F := ring k R constants (U a)

def overlap (a b : A) : Subalgebra k F := ring k R constants (U a ∩ U b)

theorem left (a b : A) : chart k R constants U a ≤ overlap k R constants U a b := by
  intro z hz x hx
  exact hz x hx.1

theorem right (a b : A) : chart k R constants U b ≤ overlap k R constants U a b := by
  intro z hz x hx
  exact hz x hx.2

end Intersections

universe u

set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{u}) [IsIntegral X]

def stalkRing (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- A regular section gives a compatible germ at every point of the chart. -/
theorem germ_mem {W : X.Opens} [Nonempty W] (r : Γ(X, W)) (x : X) (hx : x ∈ W) :
    algebraMap Γ(X, W) X.functionField r ∈ stalkRing X x :=
  ⟨X.presheaf.germ W x hx r, X.algebraMap_germ_eq_germToFunctionField hx r⟩

local instance : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩

theorem constants_of_tower (k : Type*) [Field k] (Y : Scheme.{u}) [IsIntegral Y]
    [Algebra k Y.functionField] [Algebra k Γ(Y, ⊤)]
    [IsScalarTower k Γ(Y, ⊤) Y.functionField] :
    ∀ y c, algebraMap k Y.functionField c ∈ stalkRing Y y := by
  intro y c
  rw [IsScalarTower.algebraMap_apply k Γ(Y, ⊤) Y.functionField c]
  exact germ_mem Y (W := ⊤) _ y trivial

theorem section_mem (k : Type*) [Field k] (Y : Scheme.{u}) [IsIntegral Y]
    [Algebra k Y.functionField]
    (constants : ∀ x c, algebraMap k Y.functionField c ∈ stalkRing Y x)
    (W : Y.Opens) [Nonempty W] (r : Γ(Y, W)) :
    algebraMap Γ(Y, W) Y.functionField r ∈ ring k (stalkRing Y) constants (W : Set Y) :=
  fun x hx => germ_mem Y r x hx

variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y] {P A : Type*}

theorem constants_of_base (base : Y ⟶ Spec (CommRingCat.of k)) :
    letI := ChartDomain.fieldAlgebra base
    ∀ y c, algebraMap k Y.functionField c ∈ stalkRing Y y := by
  letI := ChartDomain.fieldAlgebra base
  letI := ChartDomain.chartAlgebra base ⊤
  letI := ChartDomain.scalarTower base ⊤
  exact constants_of_tower k Y

variable [Algebra k Y.functionField]
    (rational : P → (Spec (CommRingCat.of k) ⟶ Y))
    (constants : ∀ x c, algebraMap k Y.functionField c ∈ stalkRing Y x)
    (U : A → Set Y)

theorem chart_mem {a : A} {p : P} (hp : SchemePoints.point rational p ∈ U a)
    {z : Y.functionField} (hz : z ∈ chart k (stalkRing Y) constants U a) :
    z ∈ SchemePoints.R rational p :=
  hz (SchemePoints.point rational p) hp

theorem chart_eval {a : A} {p : P} (hp : SchemePoints.point rational p ∈ U a)
    {z : Y.functionField} (hz : z ∈ chart k (stalkRing Y) constants U a) :
    residueEval (SchemePoints.R rational) (SchemePoints.φ rational) z p =
      SchemePoints.φ rational p ⟨z, chart_mem rational constants U hp hz⟩ :=
  residueEval_of_mem _ _ (chart_mem rational constants U hp hz)

end

end Q473.Height.ChartRings
