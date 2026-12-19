import ActiveComponent

/-! # Extension of a pulled-back finite cover along an invariant open

The cover upstairs need not come equipped with any groupoid action.
A cartesian square on the chosen open suffices. When the map to the base
extends globally, both the square and the cover are constructed here.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.Vojta.Geometry Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens} {O A T : SchFT ℂ} {G : Type} [Group G] {o : O.ratPt}
    {σ : FundamentalGroup O.ratPt o →* G} {π : A ⟶ O} {u : T ⟶ N} {g : T ⟶ O}

/-- The open part of a finite étale map to the normalization is the base
change of the given interior cover, compatibly with its map to the open. -/
def Spreads (u : T ⟶ N) (g : T ⟶ O) (π : A ⟶ O) : Prop :=
  ∃ (V B : SchFT ℂ) (q : V ⟶ N) (i : B ⟶ V) (r : B ⟶ T) (f : B ⟶ A),
    IsFinite q.hom ∧ Etale q.hom ∧ IsPullback i.hom r.hom q.hom u.hom ∧
    IsPullback r.hom f.hom g.hom π.hom

/-- The two squares transport all the required properties of the open. -/
theorem Spreads.whole [IsOpenImmersion u.hom] [Surjective g.hom]
    (h : Spreads u g π) (hu : Set.range (u ≫ p).hom ⊆ Set.range U.ι)
    (ha : HasAction D ((u ≫ p).hom ≫ a) g.hom) : Nonempty (Whole D p a U A) := by
  obtain ⟨V,B,q,i,r,f,hfin,het,h1,h2⟩ := h
  have oi : IsOpenImmersion i.hom := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) h1.flip inferInstance
  have sf : Surjective f.hom := MorphismProperty.of_isPullback (P := @Surjective) h2 inferInstance
  have e : i ≫ q = r ≫ u := SFT.Hom.ext h1.w
  refine ⟨⟨V,B,q,i,f,hfin,het,oi,?_,sf,?_⟩⟩
  · rw [← Category.assoc,e,Category.assoc]
    rintro _ ⟨z,rfl⟩
    exact hu ⟨r.hom z,rfl⟩
  · rw [← Category.assoc,e,Category.assoc,SFT.comp_hom,Category.assoc]
    obtain ⟨h,hg,hb⟩ := ha
    obtain ⟨h',hb',hg'⟩ := action_restrict (D := D) h2 _ h hb hg
    exact ⟨h',hg',hb'⟩

/-- Finite étale covers pull back if the map on the open extends to the
normalization, even though it need only be surjective on the open. -/
theorem Spreads.of_global [IsFinite π.hom] [Etale π.hom]
    (k : N ⟶ O) (hk : u ≫ k = g) : Spreads u g π := by
  subst g
  let V : SchFT ℂ := ⟨pullback k.hom π.hom,pullback.fst _ _ ≫ N.π⟩
  let q : V ⟶ N := ⟨pullback.fst _ _,rfl⟩
  let d : V ⟶ A := ⟨pullback.snd k.hom π.hom,by
    change _ = pullback.fst k.hom π.hom ≫ N.π
    rw [← π.over,← k.over,pullback.condition_assoc]⟩
  have sq : IsPullback q.hom d.hom k.hom π.hom := IsPullback.of_hasPullback _ _
  have fin : IsFinite q.hom := MorphismProperty.of_isPullback (P := @IsFinite) sq.flip inferInstance
  have et : Etale q.hom := MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance
  let B : SchFT ℂ := ⟨pullback u.hom q.hom,pullback.fst _ _ ≫ T.π⟩
  let r : B ⟶ T := ⟨pullback.fst _ _,rfl⟩
  let i : B ⟶ V := ⟨pullback.snd u.hom q.hom,by
    change _ = pullback.fst u.hom q.hom ≫ T.π
    rw [← q.over,← u.over,pullback.condition_assoc]⟩
  have h1 : IsPullback r.hom i.hom u.hom q.hom := IsPullback.of_hasPullback _ _
  exact ⟨V,B,q,i,r,i ≫ d,fin,et,h1.flip,h1.paste_vert sq⟩

theorem compatible_of_spreads [IsOpenImmersion u.hom] [Surjective g.hom]
    (hu : Set.range (u ≫ p).hom ⊆ Set.range U.ι)
    (ha : HasAction D ((u ≫ p).hom ≫ a) g.hom)
    (h : ∀ q : FiniteImage G, ∃ (A : SchFT ℂ) (π : A ⟶ O), Realizes σ q π ∧ Spreads u g π) :
    Compatible D p a U σ := by
  intro q
  obtain ⟨A,π,hr,hs⟩ := h q
  exact ⟨A,π,hr,hs.whole hu ha⟩

theorem compatible_of_global [Smooth O.π] [IsOpenImmersion u.hom] [Surjective g.hom]
    (hu : Set.range (u ≫ p).hom ⊆ Set.range U.ι)
    (ha : HasAction D ((u ≫ p).hom ≫ a) g.hom)
    (k : N ⟶ O) (hk : u ≫ k = g) : Compatible D p a U σ := by
  apply compatible_of_spreads hu ha
  intro q
  obtain ⟨A,π,hr⟩ := realization σ q
  have := hr.1
  have := hr.2.1
  exact ⟨A,π,hr,Spreads.of_global k hk⟩

#print axioms Spreads.whole
#print axioms Spreads.of_global
#print axioms compatible_of_spreads
#print axioms compatible_of_global
end
end Positive.Active
