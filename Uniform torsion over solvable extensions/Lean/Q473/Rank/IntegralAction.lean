import Mathlib
import Q473.Rank.Models

/-! Continuous block actions of a fixed integral model on a lattice. -/
noncomputable section
namespace Q473.Rank

variable {σ N I O K : Type} [Fintype σ] [Fintype N] [Fintype I]
  [CommRing O] [CommRing K]

/-- Row evaluation after extending the coefficients of each block. -/
def integralBlockAction (A : σ → Matrix N N ℤ) (φ : O →+* K) (c : I → I → σ → O) :
    (I × N → K) →ₗ[K] (I × N → K) where
  toFun x p := ∑ q : I × N, linComb A (φ ∘ c p.1 q.1) p.2 q.2 * x q
  map_add' := by
    intro x y
    funext p
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro d x
    funext p
    change (∑ q : I × N, linComb A (φ ∘ c p.1 q.1) p.2 q.2 * (d * x q)) =
      d * ∑ q : I × N, linComb A (φ ∘ c p.1 q.1) p.2 q.2 * x q
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem integralBlockAction_apply (A : σ → Matrix N N ℤ) (φ : O →+* K)
    (c : I → I → σ → O) (x : I × N → K) (p : I × N) :
    integralBlockAction A φ c x p =
      ∑ q : I × N, linComb A (φ ∘ c p.1 q.1) p.2 q.2 * x q := rfl

theorem integralBlockAction_map (A : σ → Matrix N N ℤ) (φ : O →+* K)
    (c : I → I → σ → O) (x : I × N → O) :
    integralBlockAction A φ c (φ ∘ x) =
      φ ∘ integralBlockAction A (RingHom.id O) c x := by
  funext p
  simp only [Function.comp_apply, integralBlockAction_apply, linComb_apply, RingHom.id_apply,
    map_sum, map_mul, map_intCast]

theorem integralBlockAction_preserves (A : σ → Matrix N N ℤ) (φ : O →+* K)
    (c : I → I → σ → O) :
    Set.MapsTo (integralBlockAction A φ c)
      (Set.range (fun x : I × N → O => φ ∘ x))
      (Set.range (fun x : I × N → O => φ ∘ x)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (integralBlockAction_map A φ c x).symm⟩

def latticeBlockAction (A : σ → Matrix N N ℤ) (φ : O →+* K) (T : Set (I × N → K))
    (hT : ∀ c : I → I → σ → O, Set.MapsTo (integralBlockAction A φ c) T T)
    (c : I → I → σ → O) (x : ↥T) : ↥T :=
  ⟨integralBlockAction A φ c x.val, hT c x.property⟩

variable [TopologicalSpace O] [TopologicalSpace K] [IsTopologicalRing K]

theorem continuous_integralBlockAction (A : σ → Matrix N N ℤ) (φ : O →+* K)
    (hφ : Continuous φ) :
    Continuous (fun p : (I → I → σ → O) × (I × N → K) =>
      integralBlockAction A φ p.1 p.2) := by
  apply continuous_pi
  intro i
  simp only [integralBlockAction_apply, linComb_apply, Function.comp_apply]
  fun_prop

theorem continuous_latticeBlockAction (A : σ → Matrix N N ℤ) (φ : O →+* K)
    (hφ : Continuous φ) (T : Set (I × N → K))
    (hT : ∀ c : I → I → σ → O, Set.MapsTo (integralBlockAction A φ c) T T) :
    Continuous (Function.uncurry (latticeBlockAction A φ T hT)) := by
  have hpair : Continuous (fun p : (I → I → σ → O) × ↥T => (p.1, p.2.val)) := by
    fun_prop
  exact ((continuous_integralBlockAction A φ hφ).comp hpair).subtype_mk
    (fun p => hT p.1 p.2.property)

end Q473.Rank
