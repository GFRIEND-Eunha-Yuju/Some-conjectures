import Q473.CountBridge.Assembly

/-! # Dimension drops on the actual base and on the last-coordinate projections -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Q473.Height

namespace Q473.CountBridge

universe u
variable (k : Type u) [Field k]

noncomputable abbrev ptSpec := Spec (CommRingCat.of k)

structure Problem where
  X : Scheme.{u}
  B : Scheme.{u}
  x : X ⟶ B
  β : B ⟶ ptSpec k
  locus : Set X
  parameters : Set B

variable {k}

namespace Problem

abbrev parameter (P : Problem k) :=
  {b : ptSpec k ⟶ P.B // b ≫ P.β = 𝟙 _ ∧ Set.range b ⊆ P.parameters}

abbrev points (P : Problem k) (b : P.parameter) :=
  {p : FiberPoints P.x b.val // Set.range p.val ⊆ P.locus}

def Bounded (P : Problem k) : Prop :=
  ∃ C : ℕ, ∀ b : P.parameter, PointBound (P.points b) C

def FiberDimensionLE (P : Problem k) (r : ℕ) : Prop :=
  ∀ t ∈ P.parameters, topologicalKrullDim
    {y : {z : P.X // P.x z = t} // y.val ∈ P.locus} ≤ r

def BaseDimensionLE (P : Problem k) (d : ℕ) : Prop :=
  topologicalKrullDim P.parameters ≤ d

end Problem

variable {X B : Scheme.{u}} (x : X ⟶ B) (β : B ⟶ ptSpec k)

noncomputable def onParameters (Z : Set B) : Problem k :=
  ⟨X, B, x, β, Set.univ, Z⟩

noncomputable def onSlice (n : ℕ) (Z : Set (power x (n+1))) : Problem k :=
  ⟨power x (n+1), power x n, forget x n, base x n ≫ β, Z,
     (wholeFiberLocus (forget x n) Z)ᶜ⟩

theorem baseBounds_of_problems
    (h : ∀ Z : Set B, IsClosed Z → Z ≠ Set.univ → (onParameters x β Z).Bounded) :
    BaseBounds x β := by
  intro Z hZ hprop
  obtain ⟨C, hC⟩ := h Z hZ hprop
  refine ⟨C, ?_⟩
  intro b hb hmem
  let c : (onParameters x β Z).parameter := ⟨b, hb, hmem⟩
  let j : FiberPoints x b → (onParameters x β Z).points c :=
    fun p => ⟨p, Set.subset_univ _⟩
  exact (hC c).of_injective j (fun _ _ he =>
    congrArg (fun z : (onParameters x β Z).points c => z.val) he)

theorem sliceBounds_of_problems [Subsingleton (ptSpec k)]
    (h : ∀ n (Z : Set (power x (n+1))), IsClosed Z → Z ≠ Set.univ →
      (onSlice x β n Z).Bounded) : SliceBounds x β := by
  intro n Z hZ hprop
  obtain ⟨C, hC⟩ := h n Z hZ hprop
  refine ⟨C, ?_⟩
  intro b hb a ha s hs
  let c : (onSlice x β n Z).parameter := ⟨a, by
    change a ≫ base x n ≫ β = 𝟙 _
    rw [← Category.assoc, ha, hb], by
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t s]
    exact hs⟩
  let j : {p : FiberPoints x b // appendPoint x n a ha p s ∈ Z} →
      (onSlice x β n Z).points c :=
    fun p => ⟨⟨appendPoint x n a ha p.val, appendPoint_forget x n a ha p.val⟩, by
      rintro _ ⟨t, rfl⟩
      rw [Subsingleton.elim t s]
      exact p.property⟩

  apply (hC c).of_injective j
  intro p q hpq
  have eq : appendPoint x n a ha p.val = appendPoint x n a ha q.val :=
    congrArg (fun z : (onSlice x β n Z).points c => z.val.val) hpq
  have hlast (u : FiberPoints x b) :
      appendPoint x n a ha u ≫ last x n = u.val := pullback.lift_snd _ _ _
  apply Subtype.ext
  apply Subtype.ext
  exact (hlast p.val).symm.trans ((congrArg (fun f => f ≫ last x n) eq).trans (hlast q.val))

theorem onParameters_bounded_iff :
    (onParameters x β Set.univ).Bounded ↔ UniformFiberBound x β := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro b hb
    let c : (onParameters x β Set.univ).parameter := ⟨b, hb, Set.subset_univ _⟩
    let j : FiberPoints x b → (onParameters x β Set.univ).points c :=
      fun p => ⟨p, Set.subset_univ _⟩
    exact (hC c).of_injective j (fun _ _ he =>
      congrArg (fun z : (onParameters x β Set.univ).points c => z.val) he)
  · rintro ⟨C, hC⟩
    exact ⟨C, fun b => (hC b.val b.property.1).of_injective Subtype.val Subtype.val_injective⟩

end Q473.CountBridge
