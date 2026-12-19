import TestPower60BranchPrepared
import TestPower60Cyclic

/-! # Iteration of the actual root functor

The index of the tower records precisely which coordinates have been
extracted. This permits descent one ramified divisor at a time. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 8200
set_option synthInstance.maxHeartbeats 730000

variable {X Y Z : Scheme.{0}} {ι : Type} {f : X ⟶ Sp ℂ} {D : ι → X.IdealSheafData}
    {m : ℕ} {p : Y ⟶ X} {q : Z ⟶ Y} {M : ι → X.Line} {s : ι → X.Raw}
    {E : ι → Y.IdealSheafData} {R : ι → Z.IdealSheafData} {w : Finset ι}

/-- An actual ordered sequence of root covers, including all schemes,
sections, unreduced pullbacks and single-step reduced ideals. -/
inductive RootTower (f : X ⟶ Sp ℂ) (D : ι → X.IdealSheafData)
    (M : ι → X.Line) (m : ℕ) (s : ι → X.Raw) :
    {Y : Scheme.{0}} → (Y ⟶ X) → (ι → Y.IdealSheafData) → Finset ι → Prop
  | base : RootTower f D M m s (𝟙 X) D ∅
  | step {Y Z : Scheme.{0}} {p : Y ⟶ X} {q : Z ⟶ Y} {E : ι → Y.IdealSheafData}
      {R : ι → Z.IdealSheafData} {w : Finset ι} {k : ι} {t : Z.Raw}
      (prev : RootTower f D M m s p E w) (fresh : k ∉ w)
      (pr : IsProjective (p ≫ f)) (old : (p ≫ f).SNC E)
      (hf : IsFinite q) (hl : Flat q) (hs : Surjective q)
      (rep : Cyclic.Represents (p.lineMap (M k)) m (p.rawMap (s k)) q t)
      (below : (D k).comap p = E k) (above : (E k).comap q = R k ^ m)
      (cut : ∀ z, (R k).stalk z = Ideal.span {t z})
      (rest : ∀ i, i ≠ k → (E i).comap q = R i) (snc : (q ≫ p ≫ f).SNC R) :
      RootTower f D M m s (q ≫ p) R (insert k w)

lemma RootTower.mult (h : RootTower f D M m s p E w) (i : ι) :
    (D i).comap p = if i ∈ w then E i ^ m else E i := by
  induction h with
  | base => simp
  | @step Y Z p q E R w k t prev hk _ _ _ _ _ _ below above _ rest _ ih =>
    rw [comap_comp]
    by_cases hi : i = k
    · subst i; rw [below,above,ite_eq_left (Finset.mem_insert_self ..)]
    simp only [ih,Finset.mem_insert,or_iff_right hi]
    split <;> simp only [comap_pow,rest i hi]

/-- Roots on previous steps survive, *with their specified lines*, not only
up to equality of zero loci. -/
lemma RootTower.sections (h : RootTower f D M m s p E w) (i : ι) (hi : i ∈ w) :
    ∃ t : Y.Raw, Cyclic.Root (M i) m (s i) p t ∧
      ∀ y, (E i).stalk y = Ideal.span {t y} := by
  induction h with
  | base => simp at hi
  | @step Y Z p q E R w k t prev hk _ _ _ _ _ rep _ _ cut rest _ ih =>
    by_cases e : i = k
    · subst i; exact ⟨t,(Cyclic.root_comp_iff ..).mpr rep.root,cut⟩
    obtain ⟨u,hu,he⟩ := ih ((Finset.mem_insert.mp hi).resolve_left e)
    refine ⟨_,hu.pull q,fun z ↦ ?_⟩
    rw [← rest i e,stalk_comap,he,Ideal.map_span,Set.image_singleton]
    rfl

lemma RootTower.properties [IsProjective f] (snc : f.SNC D) (h : RootTower f D M m s p E w) :
    IsFinite p ∧ Flat p ∧ Surjective p ∧ IsProjective (p ≫ f) ∧ (p ≫ f).SNC E := by
  induction h with
  | base => exact ⟨inferInstance,inferInstance,inferInstance,by simpa,by simpa using snc⟩
  | @step Y Z p q E R w k t prev hk pr old hf hl hs rep _ _ cut rest snc' ih =>
    obtain ⟨fp,fl,sp,_,_⟩ := ih
    rw [Category.assoc]
    exact ⟨inferInstance,inferInstance,inferInstance,Q478.Twist58.projective _ _,snc'⟩

#print axioms RootTower.mult
#print axioms RootTower.sections
#print axioms RootTower.properties
end Q478.Power60
