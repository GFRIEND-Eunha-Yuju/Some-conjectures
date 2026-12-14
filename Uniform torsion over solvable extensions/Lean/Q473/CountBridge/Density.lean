import Q473.CountBridge.Power
import Q473.CountBridge.BaseChange
import Q473.Height.Counting
import Q473.Height.Slices

/-! # Density induction on iterated pullbacks of a scheme morphism -/

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Q473.Height

noncomputable section
namespace Q473.CountBridge

universe u
variable {S X B : Scheme.{u}} (x : X ⟶ B) (β : B ⟶ S)

abbrev FiberPoints (b : S ⟶ B) := {a : S ⟶ X // a ≫ x = b}

def overLarge (n M : ℕ) : Set (power x n) :=
  {z | ∃ b : S ⟶ B, b ≫ β = 𝟙 S ∧ ¬ PointBound (FiberPoints x b) M ∧
    ∃ a : S ⟶ power x n, a ≫ base x n = b ∧ z ∈ Set.range a}

def BaseBounds : Prop :=
  ∀ Z : Set B, IsClosed Z → Z ≠ Set.univ →
    ∃ C : ℕ, ∀ b : S ⟶ B, b ≫ β = 𝟙 S → Set.range b ⊆ Z →
      PointBound (FiberPoints x b) C

def appendPoint (n : ℕ) {b : S ⟶ B}
    (a : S ⟶ power x n) (ha : a ≫ base x n = b) (p : FiberPoints x b) :
    S ⟶ power x (n+1) :=
  pullback.lift a p.val (ha.trans p.property.symm)

theorem appendPoint_forget (n : ℕ) {b : S ⟶ B}
    (a : S ⟶ power x n) (ha : a ≫ base x n = b) (p : FiberPoints x b) :
    appendPoint x n a ha p ≫ forget x n = a :=
  pullback.lift_fst _ _ _

def SliceBounds : Prop :=
  ∀ n (Z : Set (power x (n+1))), IsClosed Z → Z ≠ Set.univ →
    ∃ C : ℕ, ∀ (b : S ⟶ B), b ≫ β = 𝟙 S → ∀ (a : S ⟶ power x n)
      (ha : a ≫ base x n = b) (s : S),
      a s ∉ wholeFiberLocus (forget x n) Z →
      PointBound {p : FiberPoints x b // appendPoint x n a ha p s ∈ Z} C

def UniformFiberBound : Prop :=
  ∃ C : ℕ, ∀ b : S ⟶ B, b ≫ β = 𝟙 S → PointBound (FiberPoints x b) C

theorem dense_zero (hbase : BaseBounds x β) (hu : ¬ UniformFiberBound x β)
    (M : ℕ) : Dense (overLarge x β 0 M) := by
  intro z
  by_contra hz
  have proper : closure (overLarge x β 0 M) ≠ Set.univ := by
    intro h
    apply hz
    rw [h]
    exact Set.mem_univ z
  obtain ⟨C, hC⟩ := hbase (closure (overLarge x β 0 M)) isClosed_closure proper
  apply hu
  refine ⟨max M C, ?_⟩
  intro b hb
  by_cases hsmall : PointBound (FiberPoints x b) M
  · exact hsmall.mono (le_max_left _ _)
  · refine (hC b hb ?_).mono (le_max_right _ _)
    rintro _ ⟨s, rfl⟩
    apply subset_closure (s := overLarge x β 0 M)
    exact ⟨b, hb, hsmall, b, Category.comp_id b, s, rfl⟩

theorem dense_succ (hslices : SliceBounds x β) (n : ℕ)
    (ho : IsOpenMap (forget x n)) (ih : ∀ M, Dense (overLarge x β n M))
    (M : ℕ) : Dense (overLarge x β (n+1) M) := by
  intro z
  by_contra hz
  let Z := closure (overLarge x β (n+1) M)
  have hZ : IsClosed Z := isClosed_closure
  have proper : Z ≠ Set.univ := by
    intro h
    apply hz
    change z ∈ Z
    rw [h]
    exact Set.mem_univ _
  obtain ⟨C, hC⟩ := hslices n Z hZ proper
  have sub : overLarge x β n (max M C) ⊆ wholeFiberLocus (forget x n) Z := by
    rintro _ ⟨b, hb, hlarge, a, ha, s, rfl⟩
    by_contra h
    have all (p : FiberPoints x b) : appendPoint x n a ha p s ∈ Z := by
      apply subset_closure (s := overLarge x β (n+1) M)
      refine ⟨b, hb, fun hM => hlarge (hM.mono (le_max_left _ _)),
        appendPoint x n a ha p, ?_, s, rfl⟩
      rw [← forget_base, ← Category.assoc, appendPoint_forget, ha]
    apply hlarge
    refine ((hC b hb a ha s h).of_injective (fun p => ⟨p, all p⟩) ?_).mono (le_max_right _ _)
    intro p q hpq
    exact congrArg Subtype.val hpq
  exact outside_wholeFiberLocus (forget x n) (Z := Z) hz
    (closure_minimal sub (isClosed_wholeFiberLocus ho hZ)
      (ih (max M C) (forget x n z)))

theorem dense_power (hbase : BaseBounds x β) (hslices : SliceBounds x β)
    (ho : ∀ n, IsOpenMap (forget x n)) (hu : ¬ UniformFiberBound x β) :
    ∀ n M, Dense (overLarge x β n M) := by
  intro n
  induction n with
  | zero => exact dense_zero x β hbase hu
  | succ n ih => exact dense_succ x β hslices n (ho n) ih

theorem uniform_of_nondense_power (hbase : BaseBounds x β) (hslices : SliceBounds x β)
    (ho : ∀ n, IsOpenMap (forget x n))
    (hpower : ∃ n, ¬ Dense (sectionPoints (base x n ≫ β))) :
    UniformFiberBound x β := by
  by_contra hu
  obtain ⟨n, hn⟩ := hpower
  apply hn
  have sub : overLarge x β n 0 ⊆ sectionPoints (base x n ≫ β) := by
    rintro z ⟨b, hb, _, a, ha, hmem⟩
    exact ⟨a, by rw [← Category.assoc, ha, hb], hmem⟩
  intro z
  exact closure_mono sub (dense_power x β hbase hslices ho hu n 0 z)

end Q473.CountBridge
