import Mathlib

noncomputable section
namespace ELV

/-- The graph on an indexed configuration cut out by a finite set of distances. -/
def largeGraph {I E : Type} [MetricSpace E] (p : I → E) (D : Finset ℝ) : SimpleGraph I where
  Adj i j := i ≠ j ∧ dist (p i) (p j) ∈ D
  symm := by constructor; intro i j h; exact ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩
  loopless := by exact ⟨fun i h => h.1 rfl⟩

/-- Exactly the k largest distinct positive distances. -/
def IsTop {I E : Type} [MetricSpace E] (p : I → E) (D : Finset ℝ) (k : ℕ) : Prop :=
  D.card = k ∧ (∀ t ∈ D, 0 < t ∧ ∃ i j, dist (p i) (p j) = t) ∧
  ∀ i j, dist (p i) (p j) ∉ D → ∀ t ∈ D, dist (p i) (p j) < t

def joinPts {E F I J : Type} [Zero E] [Zero F] (p : I → E) (q : J → F) :
    I ⊕ J → WithLp 2 (E × F) :=
  Sum.elim (fun i => WithLp.toLp 2 (p i, (0 : F))) (fun j => WithLp.toLp 2 ((0 : E), q j))

end ELV

