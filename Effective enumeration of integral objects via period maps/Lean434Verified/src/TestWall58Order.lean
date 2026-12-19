import TestWall58Field

/-! At each height-one point impose the order inequality and take the largest
subsheaf of the rational function sheaf satisfying all these bounds. -/
noncomputable section
namespace Q478.Wall58
open AlgebraicGeometry CategoryTheory Module OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000
variable (V : ComplexVariety) (hn : V.IsNormal) (D : WeilDivisor V.scheme)

def boundedAt (x : V.scheme) (f : V.scheme.functionField) : Prop :=
  f = 0 ∨ ∀ E : PrimeDivisor V.scheme, E.1 = x → 0 ≤ V.scheme.ord f E.1 + D E

include hn in
lemma bounded_add {x : V.scheme} {f g : V.scheme.functionField}
    (hf : boundedAt V D x f) (hg : boundedAt V D x g) : boundedAt V D x (f+g) := by
  by_cases h : f + g = 0
  · exact Or.inl h
  rcases hf with rfl|hf
  · rwa [zero_add]
  rcases hg with rfl|hg
  · rw [add_zero]; exact Or.inr hf
  right
  intro E he
  have : IsIntegrallyClosed (V.scheme.presheaf.stalk E.1) := hn _
  have := dvr_stalk_of_normal_codimOne V.scheme E.1 E.2
  have hl := V.scheme.ord_add (x := E.1) h
  have h1 := hf E he
  have h2 := hg E he
  omega

lemma bounded_smul {x : V.scheme} (a : V.scheme.presheaf.stalk x)
    {f : V.scheme.functionField} (hf : boundedAt V D x f) : boundedAt V D x (a • f) := by
  obtain ⟨U, hx, t, rfl⟩ := V.scheme.presheaf.exists_germ_eq a
  let : Nonempty U := ⟨⟨x,hx⟩⟩
  have he : V.scheme.presheaf.germ U x hx t • f = t • f := by
    rw [Algebra.smul_def, V.scheme.algebraMap_germ_eq_germToFunctionField hx t]
    rfl
  rw [he]
  by_cases hz : t = 0
  · exact Or.inl (by rw [hz, zero_smul])
  rcases hf with rfl|hf
  · exact Or.inl (smul_zero _)
  right
  intro E hE
  exact le_trans (hf E hE) (add_le_add_left (V.scheme.ord_le_smul (hE.symm ▸ hx : E.1 ∈ U) hz f) _)

/-- No constraint at other points prior to taking the subsheaf core. -/
def bound (x : V.scheme) : Submodule (V.scheme.𝒪 x) (ratSheaf V.scheme x) where
  carrier := { f | boundedAt V D x f }
  zero_mem' := Or.inl rfl
  add_mem' := bounded_add V hn D
  smul_mem' := bounded_smul V D

def divSub : (ratSheaf V.scheme).Sub :=
  ModSh.Sub.core (M := ratSheaf V.scheme) (bound V hn D)

abbrev divMod := (divSub V hn D).mod

lemma divSub_mono (C : WeilDivisor V.scheme) (h : ∀ E, C E ≤ D E) :
    divSub V hn C ≤ divSub V hn D := by
  apply (ModSh.Sub.gc_stalk_core _ _).mp
  intro x f hf
  have hx : boundedAt V C x f := ModSh.Sub.core_le (M := ratSheaf V.scheme) (bound V hn C) x hf
  exact hx.imp id fun hs E e ↦ (hs E e).trans (add_le_add_right (h E) _)

lemma mem_all_iff (f : V.scheme.functionField) :
    (∀ x, f ∈ divSub V hn D x) ↔ f = 0 ∨ ∀ E : PrimeDivisor V.scheme,
      0 ≤ V.scheme.ord f E.1 + D E := by
  constructor
  · intro h
    by_cases hz : f = 0
    · exact Or.inl hz
    right
    intro E
    have hx : boundedAt V D E.1 f := ModSh.Sub.core_le (M := ratSheaf V.scheme)
      (bound V hn D) E.1 (h E.1)
    exact hx.resolve_left hz E rfl
  · intro h
    apply core_of_const V.scheme (bound V hn D) f
    exact fun _ ↦ h.imp id fun hs E _ ↦ hs E

#print axioms divSub_mono
#print axioms mem_all_iff
end Q478.Wall58
