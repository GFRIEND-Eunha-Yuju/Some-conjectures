import Mathlib

/-!
# Sections of a twisted Cartier hyperplane in rational functions

At a point p the local equation of the hyperplane is 1 / G p. Hence
the stalk of the restriction of O(dH) is the quotient of (G p)^d R p
by (G p)^d (1 / G p) R p. A family of representatives defines a
section exactly when it locally agrees with one rational function
regular in the twisted frame. This uses the full local ideal, including
its multiplicity.
-/

namespace Q473.Height.HyperplaneGerms

noncomputable section

variable (k : Type) {F T : Type} [Field k] [Field F] [Algebra k F]
    (R : T → Subring F) (constants : ∀ p c, algebraMap k F c ∈ R p)
    (G : T → F) (d : ℕ)

/-- Families representing zero in every quotient stalk. -/
def vanishing : Submodule k (T → F) where
  carrier := {s | ∀ p, s p / G p ^ d * G p ∈ R p}
  zero_mem' := by
    intro p
    simp
  add_mem' := by
    intro s t hs ht p
    rw [Pi.add_apply, add_div, add_mul]
    exact (R p).add_mem (hs p) (ht p)
  smul_mem' := by
    intro c s hs p
    rw [Pi.smul_apply, Algebra.smul_def, mul_div_assoc, mul_assoc]
    exact (R p).mul_mem (constants p c) (hs p)

variable [TopologicalSpace T]

/-- A local lift can be chosen on a neighbourhood of each point. -/
def localLifts : Submodule k (T → F) where
  carrier := {s | ∀ p, ∃ U : Set T, IsOpen U ∧ p ∈ U ∧ ∃ r : F, ∀ q ∈ U,
    r / G q ^ d ∈ R q ∧ (s q - r) / G q ^ d * G q ∈ R q}
  zero_mem' := by
    intro p
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, 0, by simp⟩
  add_mem' := by
    intro s t hs ht p
    obtain ⟨U, hU, hp, r, hr⟩ := hs p
    obtain ⟨V, hV, hp', r', hr'⟩ := ht p
    refine ⟨U ∩ V, hU.inter hV, ⟨hp, hp'⟩, r + r', fun q hq => ?_⟩
    obtain ⟨a,b⟩ := hr q hq.1
    obtain ⟨a',b'⟩ := hr' q hq.2
    constructor
    · rw [add_div]
      exact (R q).add_mem a a'
    · rw [Pi.add_apply, add_sub_add_comm, add_div, add_mul]
      exact (R q).add_mem b b'
  smul_mem' := by
    intro c s hs p
    obtain ⟨U, hU, hp, r, hr⟩ := hs p
    refine ⟨U, hU, hp, c • r, fun q hq => ?_⟩
    obtain ⟨a,b⟩ := hr q hq
    constructor
    · rw [Algebra.smul_def, mul_div_assoc]
      exact (R q).mul_mem (constants q c) a
    · rw [Pi.smul_apply, ← smul_sub, Algebra.smul_def, mul_div_assoc, mul_assoc]
      exact (R q).mul_mem (constants q c) b

def sections : Submodule k ((T → F) ⧸ vanishing k R constants G d) :=
  (localLifts k R constants G d).map (vanishing k R constants G d).mkQ

/-- The section form of the Hilbert polynomial theorem in dimension at most n. -/
def Hilbert (n : ℕ) : Prop :=
  (∀ d, FiniteDimensional k ↥(sections k R constants G d)) ∧
  ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧ ∃ start : ℕ, ∀ d : ℕ, start ≤ d →
    (Module.finrank k ↥(sections k R constants G d) : ℝ) = P.eval (d : ℝ)

end
end Q473.Height.HyperplaneGerms
