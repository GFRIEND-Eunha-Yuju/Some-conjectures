import ActiveStep
import PositiveActionRestrict
import PositiveFiberComponent

/-! # Restrict a geometric extension to a component of the interior cover

The chosen branch may depend on the finite quotient. The restriction uses
an open and closed immersion on the base of the action, and the cartesian
square preserves the action, the open immersion and surjectivity.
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
    {U : W.X.Opens} {O A : SchFT ℂ} {G : Type} [Group G] {o : O.ratPt}
    {σ : FundamentalGroup O.ratPt o →* G} {π : A ⟶ O}

/-- Extension data on the full, possibly disconnected, finite cover. -/
structure Whole (D : Atlas S) (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens) (A : SchFT ℂ) where
  V : SchFT ℂ
  B : SchFT ℂ
  q : V ⟶ N
  i : B ⟶ V
  f : B ⟶ A
  finite : IsFinite q.hom
  etale : Etale q.hom
  openB : IsOpenImmersion i.hom
  overU : Set.range (i ≫ q ≫ p).hom ⊆ Set.range U.ι
  surj : Surjective f.hom
  action : HasAction D ((i ≫ q ≫ p).hom ≫ a) f.hom

/-- Restricting to a clopen component works for every choice of a point. -/
theorem Whole.component [Smooth O.π] [IsFinite π.hom] [Etale π.hom]
    (d : Whole D p a U A) (x : A.X) :
    ∃ (c : Diagram D p a U O) (v : c.A ⟶ A), v ≫ π = c.ρ ∧
      IsOpenImmersion v.hom ∧ IsClosedImmersion v.hom ∧ x ∈ Set.range v.hom := by
  have smooth : Smooth A.π := by rw [← π.over]; infer_instance
  have hh := A.π.isClopen_component_of_smooth (irreducibleComponent_mem_irreducibleComponents x)
  let T : A.X.Opens := ⟨irreducibleComponent x,hh.isOpen⟩
  have ht : IsClosedImmersion T.ι := .of_isPreimmersion _ (T.range_ι.symm ▸ hh.isClosed)
  have hi : IrreducibleSpace T :=
    isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent
  have hTC : IsSFT (T.ι ≫ A.π) := by constructor
  let C : SchFT ℂ := ⟨_,T.ι ≫ A.π⟩
  let v : C ⟶ A := ⟨T.ι,rfl⟩
  have co : IsOpenImmersion v.hom := by change IsOpenImmersion T.ι; infer_instance
  have cc : IsClosedImmersion v.hom := ht
  have hvc : IsSFT v.hom := by constructor
  have fi : IsFinite (v ≫ π).hom := by change IsFinite (T.ι ≫ π.hom); infer_instance
  have et : Etale (v ≫ π).hom := by change Etale (T.ι ≫ π.hom); infer_instance
  let l := pullback.fst d.f.hom v.hom
  let r := pullback.snd d.f.hom v.hom
  have hl : IsOpenImmersion l := by unfold l; infer_instance
  have := d.surj
  have := d.openB
  have hr : Surjective r := by unfold r; infer_instance
  have hs : IsSFT (l ≫ d.B.π) := by
    have : IsSFT l := MorphismProperty.of_isPullback (P := @IsSFT)
      (IsPullback.of_hasPullback d.f.hom v.hom).flip (by infer_instance)
    infer_instance
  let X : SchFT ℂ := ⟨_,l ≫ d.B.π⟩
  let u : X ⟶ d.B := ⟨l,rfl⟩
  let y : X ⟶ C := ⟨r,by
    change r ≫ C.π = l ≫ d.B.π
    rw [← v.over,← Category.assoc,← d.f.over,← Category.assoc]
    unfold r l
    rw [pullback.condition]⟩
  obtain ⟨h,hf,hc⟩ := d.action
  obtain ⟨h',hc',hf'⟩ := action_restrict (D := D)
    (IsPullback.of_hasPullback d.f.hom v.hom) _ h hc hf
  have oi : IsOpenImmersion (u ≫ d.i).hom := by
    change IsOpenImmersion (l ≫ d.i.hom)
    infer_instance
  have ou : Set.range ((u ≫ d.i) ≫ d.q ≫ p).hom ⊆ Set.range U.ι := by
    rw [Category.assoc]
    rintro _ ⟨z,rfl⟩
    exact d.overU ⟨l z,rfl⟩
  have act : HasAction D (((u ≫ d.i) ≫ d.q ≫ p).hom ≫ a) y.hom := by
    rw [Category.assoc,SFT.comp_hom,Category.assoc]
    exact ⟨h',hf',hc'⟩
  exact ⟨⟨d.V,X,C,d.q,u ≫ d.i,y,v ≫ π,d.finite,d.etale,oi,ou,hr,act,hi,fi,et⟩,
    v,rfl,co,cc,by change x ∈ Set.range T.ι; rw [T.range_ι]; exact mem_irreducibleComponent⟩

/-- Use the sheet labelled by the identity as the point of the branch. -/
theorem Whole.branch [Smooth O.π] {q : FiniteImage G}
    (d : Whole D p a U A) (real : Realizes σ q π) :
    ∃ (c : Diagram D p a U O) (v : c.A ⟶ A), v ≫ π = c.ρ := by
  obtain ⟨fin,et,_,hp,⟨B⟩⟩ := real
  obtain ⟨c,v,hv,_⟩ := d.component (π := π) (B.coord 1).val.val.support
  exact ⟨c,v,hv⟩

/-- A compatible realization suffices for each finite quotient. -/
def Compatible (D : Atlas S) (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens)
    (σ : FundamentalGroup O.ratPt o →* G) : Prop :=
  ∀ q : FiniteImage G, ∃ (A : SchFT ℂ) (π : A ⟶ O), Realizes σ q π ∧ Nonempty (Whole D p a U A)

#print axioms Whole.component
#print axioms Whole.branch
end
end Positive.Active
