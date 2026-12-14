import Q473.Division.SimpleComplete
import Q473.ModelBridge.GeometricBlocks

/-! The addition homomorphism from a family of pairwise non-isogenous
simple factors, with multiplicities. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge Q473.ModelBridge
namespace Q473.Division

variable {k : Type} [Field k] {P : AbelianVariety k}

/-- Only maps from simple factors into the ambient variety occur in the input. -/
structure PoincareFactors (P : AbelianVariety k) where
  I : Type
  [finite : Fintype I]
  B : I → AbelianVariety k
  simple : ∀ b, SimpleOverClosure (B b)
  count : I → ℕ
  pos : ∀ b, 0 < count b
  inc : ∀ b, Fin (count b) → GroundMap (B b) P
  distinct : ∀ b c, b ≠ c → ∀ f : GroundMap (B c) (B b),
    ¬ (Function.Surjective (f.app (CMBasePoint k)) ∧ Finite (f.app (CMBasePoint k)).ker)

attribute [instance] PoincareFactors.finite

namespace PoincareFactors
variable (s : PoincareFactors P)

abbrev index := Σ b : s.I, Fin (s.count b)

abbrev total (T : Over (Spec (.of k))) := ∀ a : s.index, (s.B a.1).sections T

def addition (T : Over (Spec (.of k))) : s.total T →+ P.sections T :=
  AddMonoidHom.mk' (fun x => ∑ b, ∑ i, (s.inc b i).app T (x ⟨b,i⟩)) (by
    intro x y
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib])

theorem addition_natural {S T : Over (Spec (.of k))} (v : S ⟶ T) (x : s.total T) :
    s.addition S (fun a => (s.B a.1).restrict v (x a)) = P.restrict v (s.addition T x) := by
  change (∑ b, ∑ i, (s.inc b i).app S ((s.B b).restrict v (x ⟨b,i⟩))) =
    P.restrict v (∑ b, ∑ i, (s.inc b i).app T (x ⟨b,i⟩))
  simp only [map_sum, GroundMap.natural]

theorem addition_single [DecidableEq s.index] (T : Over (Spec (.of k))) (b : s.I)
    (i : Fin (s.count b)) (x : (s.B b).sections T) :
    s.addition T (Pi.single (⟨b,i⟩ : s.index) x) = (s.inc b i).app T x := by
  let y : s.total T := Pi.single ⟨b,i⟩ x
  change (∑ c, ∑ j, (s.inc c j).app T (y ⟨c,j⟩)) = _
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single i]
    · exact congrArg ((s.inc b i).app T) (Pi.single_eq_same _ _)
    · intro j _ hj
      have h : (⟨b,j⟩ : s.index) ≠ ⟨b,i⟩ := by simpa using hj
      rw [show y ⟨b,j⟩ = 0 from Pi.single_eq_of_ne h _, map_zero]
    · simp
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro j _
    have h : (⟨c,j⟩ : s.index) ≠ ⟨b,i⟩ := fun e => hc (congrArg Sigma.fst e)
    rw [show y ⟨c,j⟩ = 0 from Pi.single_eq_of_ne h _, map_zero]
  · simp

theorem independent [CharZero k] [IsAlgClosed k] (b c : s.I) (hne : b ≠ c)
    (f : GroundMap (s.B c) (s.B b)) : f = groundZero _ _ := by
  apply groundMap_ext
  change f.app (CMBasePoint k) = 0
  by_contra h
  exact s.distinct b c hne f
    ⟨simple_points_surjective (s.simple b) f h, simple_finite_kernel (s.simple c) f h⟩

end PoincareFactors

/-- Poincaré reducibility in the form used here, over algebraic closures of
number fields. Addition of the indicated simple factors is an isogeny. -/
def PoincareDecomposition : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (P : AbelianVariety (AlgebraicClosure K)),
    ∃ s : PoincareFactors P, Function.Surjective (s.addition (CMBasePoint _)) ∧
      Finite (s.addition (CMBasePoint _)).ker

end Q473.Division
