import TestWall58Global

/-! The honest quotient O(D)/O(C) and its comparison with the first jump.
The final statement requires positive-degree comparison only on this model. -/
noncomputable section
namespace Q478.Wall58
open AlgebraicGeometry CategoryTheory Module OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000
variable (V : ComplexVariety) (hn : V.IsNormal) (D C : WeilDivisor V.scheme)
  (h : ∀ E, C E ≤ D E)

abbrev inc (h : ∀ E, C E ≤ D E) : (divMod V hn C).Hom (divMod V hn D) :=
  ModSh.Sub.inclusion (divSub_mono V hn D C h)

abbrev wall (h : ∀ E, C E ≤ D E) := (inc V hn D C h).range.quotient

lemma exact_wall (h : ∀ E, C E ≤ D E) :
    ShortExact (inc V hn D C h) (inc V hn D C h).range.mkQ where
  inj x := Submodule.inclusion_injective (divSub_mono V hn D C h x)
  exact x := by
    intro s
    rw [ModSh.Sub.mkQ_stalk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  surj := (inc V hn D C h).range.mkQ_surjective

include h in
lemma preimage (f : H0 V D) :
    letI := (divMod V hn D).scalar V.structural.spSections
    f.val ∈ H0 V C ↔ ∃ y, (inc V hn D C h).H 0 y = h0Equiv V hn D f := by
  let := (divMod V hn D).scalar V.structural.spSections
  change _ ↔ ∃ y, _ = (divMod V hn D).hZero (realize V hn D f)
  constructor
  · intro hf
    refine ⟨(divMod V hn C).hZero (realize V hn C ⟨f,hf⟩), ?_⟩
    rw [ModSh.Hom.H_hZero]
    rfl
  · rintro ⟨y,hy⟩
    obtain ⟨g,rfl⟩ := (divMod V hn C).hZero.surjective y
    rw [ModSh.Hom.H_hZero] at hy
    have e := (divMod V hn D).hZero.injective hy
    apply (all_iff_section V hn C f.val).mp
    intro x
    have eq : (g x ()).val = f.val := congrArg
      (fun s : (divMod V hn D).Sections ↦ (s x ()).val) e
    exact eq ▸ (g x ()).property

/-- There is no hypothesis on either space of global sections or on
identifying it with a chosen subspace of rational functions. -/
theorem wall_euler (h : ∀ E, C E ≤ D E)
    (hi : ∀ j : ℕ, 0 < j → Function.Bijective ((inc V hn D C h).H j)) :
    wallEuler V (wall V hn D C h) = (jumpRank V D C : ℤ) := by
  let := (divMod V hn D).scalar V.structural.spSections
  exact euler_eq_jump (V := V) (exact_wall V hn D C h) D C hi
    (h0Equiv V hn D) (preimage V hn D C h)

#print axioms exact_wall
#print axioms preimage
#print axioms wall_euler
end Q478.Wall58
