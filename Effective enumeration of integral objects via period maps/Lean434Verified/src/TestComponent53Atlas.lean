import TestComponent53Group

/-! # Bisections on the input atlas, before choosing an arithmetic node

Pointwise coverage suffices: a section of the étale target is an open
immersion, hence its range supplies the scheme-theoretic equation needed
on each pullback. No choice of branches on future centres is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence Positive Positive.Active Positive.Whole Positive.TheoremSix
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
variable {S Z : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S}
    {a : Z ⟶ D.U} {z : Z ⟶ Sp K}

structure Bisections (D : Atlas S) (G : Type) [Group G] where
  sec : G → (D.U ⟶ D.R)
  ends : ∀ g, sec g ≫ D.t = 𝟙 D.U
  one : sec 1 = D.unit
  mul : ∀ g h, sec (g * h) = D.join (sec g ≫ D.s ≫ sec h) (sec g)
    (by simp only [Category.assoc, ends, Category.comp_id])

namespace Bisections
variable {G : Type} [Group G] (B : Bisections D G) (A : AtlasAction D a z)

def map (g : G) : Z ⟶ Z :=
  pullback.lift (a ≫ B.sec g) (𝟙 Z) (by simp [B.ends]) ≫ A.act

theorem carries (g : G) : Carries A.act (a ≫ B.sec g) (𝟙 Z) (B.map A g) :=
  ⟨by simp [B.ends], rfl⟩

theorem map_one : B.map A 1 = 𝟙 Z := by
  have u := A.unit (𝟙 Z)
  rw [Category.id_comp, ← B.one] at u
  exact A.unique (B.carries A 1) u

theorem map_mul (g h : G) : B.map A (g * h) = B.map A g ≫ B.map A h := by
  have k := A.pre (B.carries A h) (B.map A g)
  rw [Category.comp_id, ← Category.assoc, (A.ends (B.carries A g)).2.1,
    Category.assoc, Category.assoc] at k
  have j := A.cocycle (by simp [B.ends] :
    (a ≫ B.sec g ≫ D.s ≫ B.sec h) ≫ D.t = (a ≫ B.sec g) ≫ D.s) (B.carries A g) k
  have l := B.carries A (g * h)
  rw [B.mul, Atlas.pre_join] at l
  exact A.unique l j

private theorem sec_open (g : G) : IsOpenImmersion (B.sec g) := by
  have : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion @Etale := by
    rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
    intro X Y f hf
    exact inferInstanceAs (IsOpenImmersion (pullback.diagonal f))
  exact MorphismProperty.of_postcomp _ (W' := @Etale) (B.sec g) D.t inferInstance
    (by rw [B.ends]; infer_instance)

theorem local_map {r : (pullback D.t a : Scheme.{0})} {g : G}
    (h : pullback.fst D.t a r ∈ Set.range (B.sec g)) :
    ∃ V : (pullback D.t a : Scheme.{0}).Opens, r ∈ V ∧
      V.ι ≫ A.act = V.ι ≫ pullback.snd D.t a ≫ B.map A g := by
  have := B.sec_open g
  let V := pullback.fst D.t a ⁻¹ᵁ (B.sec g).opensRange
  refine ⟨V,h,?_⟩
  have sub : Set.range (V.ι ≫ pullback.fst D.t a) ⊆ Set.range (B.sec g) := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  let u := IsOpenImmersion.lift (B.sec g) (V.ι ≫ pullback.fst D.t a) sub
  have eu : u ≫ B.sec g = V.ι ≫ pullback.fst D.t a := IsOpenImmersion.lift_fac ..
  have e : u = (V.ι ≫ pullback.snd D.t a) ≫ a := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← eu, Category.assoc,
      B.ends, Category.comp_id]
  rw [e, Category.assoc, Category.assoc] at eu
  unfold map
  rw [← Category.assoc (pullback.snd D.t a), ← Category.assoc V.ι _ A.act]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, eu]
  · simp

/-- The group, its sections and their coverage refer only to the original
atlas. This applies in particular to actions over all further field extensions. -/
theorem branches [Finite G] [LocallyOfFiniteType z]
    (cover : ∀ r : D.R, ∃ g, r ∈ Set.range (B.sec g)) : FiniteBranches A := by
  apply finiteBranches_of_group (B.map A) (B.map_one A) (B.map_mul A)
  · intro g
    simpa only [Category.id_comp] using (A.ends (B.carries A g)).2.2
  · intro r _
    obtain ⟨g,h⟩ := cover (pullback.fst D.t a r)
    obtain ⟨V,hV,eq⟩ := B.local_map A h
    exact ⟨V,hV,g,eq⟩
end Bisections

#print axioms Bisections.branches
end Positive.Whole.Split53
end
