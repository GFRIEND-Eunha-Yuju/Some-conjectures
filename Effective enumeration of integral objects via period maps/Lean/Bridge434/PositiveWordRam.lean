import PositiveBoundaryDepth
import PositiveBigMultiplicity
open AlgebraicGeometry CategoryTheory Q478.Cover
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence
namespace Positive
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {C G : Type} [Group G] {k : C → ℕ}
    {X Y : Scheme.{0}} {π : Y ⟶ Sp ℂ} {E : Set Y}

def FixedBoundary (T : (c : C) → Fin (k c) → G) (q : FiniteImage G)
    (μ : X ⟶ Y) (π : Y ⟶ Sp ℂ) (E : Set Y) : Prop :=
  ∀ (n : ℕ) (I : Fin n → X.IdealSheafData) (b : Fin n → ℕ),
    (μ ≫ π).SNC I → (∀ i, IsIrreducible ((I i).support : Set X)) →
    (∀ x, μ x ∈ E ↔ ∃ i, x ∈ (I i).support) → (∀ i, 0 < b i) →
    (boundaryIdeal E).comap μ = ∏ i, I i ^ b i →
    ∀ i, ∃ (c : C) (a : Fin (k c) → ℕ) (g : G) (x : q.carrier),
      monodromyWord (T c) a ≠ 1 ∧ (∑ j, a j) ≤ b i ∧
      q.map (g * monodromyWord (T c) a * g⁻¹) * x = x

theorem ideal_of_fixed [CompactSpace X] {T : (c : C) → Fin (k c) → G}
    {m : ℕ} {q : FiniteImage G} (sep : SeparatesShortWords T m q)
    (μ : X ⟶ Y) (h : NC π E) (hs : SNC (μ ≫ π) (μ ⁻¹' E))
    (hf : FixedBoundary T q μ π E) :
    (boundaryIdeal E).comap μ ≤ boundaryIdeal (μ ⁻¹' E) ^ m := by
  obtain ⟨n,I,b,hi,hr,hu,hp,he⟩ := boundary_multiplicities μ h hs
  apply ram_ideal_of_multiplicity μ hi hu he
  intro i
  obtain ⟨c,a,g,x,hn,hle,hx⟩ := hf n I b hi hr hu hp he i
  exact (depth_of_fixed sep c a hn g x hx).trans hle

#print axioms ideal_of_fixed
end
end Positive
