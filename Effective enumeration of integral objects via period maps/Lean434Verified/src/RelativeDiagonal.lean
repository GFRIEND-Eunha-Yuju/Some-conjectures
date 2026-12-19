import ComponentCompare
import GenericDescent

/-! # Comparison at one complex embedding

Definition 1.2 selects one complex point `b` of the arithmetic base. The
comparison for §4.1 therefore takes values in the groupoid `D.baseChange b`.
The absolute closed immersion used in `ChartStep` determines the corresponding
closed immersion into this fibre whenever the structure morphisms agree.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive.PathGeneration

namespace Positive.Active
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace RelativeDiagonal
universe u
variable {X B U S : Scheme.{u}} {π : X ⟶ B} {a : X ⟶ U} {p : U ⟶ S} {b : B ⟶ S}

/-- The comparison from the fibre product to the product is mono, hence
separated. This direction of cancellation needs no separation of `S`. -/
theorem closed_lift (hb : a ≫ p = π ≫ b) (hc : IsClosedImmersion (prod.lift π a)) :
    IsClosedImmersion (pullback.lift π a hb.symm) := by
  let i := prod.lift (pullback.fst b p) (pullback.snd b p)
  have eq : pullback.lift π a hb.symm ≫ i = prod.lift π a := by
    apply prod.hom_ext <;> simp [i]
  have hi : IsClosedImmersion (pullback.lift π a hb.symm ≫ i) := by rwa [eq]
  exact IsClosedImmersion.of_comp _ i

end RelativeDiagonal

section
variable {S S' S₀ : Scheme.{0}} {D : Atlas S} {b : Sp ℂ ⟶ S}
  {R : Atlas S'} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {N W X : SchFT ℂ} {a : W.X ⟶ D.U} {p : N ⟶ W}

/-- The object and target squares for a single complex fibre. -/
structure RelativeScalarAtlas (D : Atlas S) (b : Sp ℂ ⟶ S) (J₀ : ComplexAtlas R₀) where
  u : R₀.U ⟶ D.U
  r : R₀.R ⟶ D.R
  base : IsPullback J₀.base u b D.p
  target : IsPullback r R₀.t D.t u
  source : R₀.s ≫ u = r ≫ D.s

namespace RelativeScalarAtlas
variable (P : RelativeScalarAtlas D b J₀)

/-- A finite modification of a closed node over `b` has a unique comparison
on objects, and the comparison is finite. -/
theorem finite_map (hb : a ≫ D.p = W.π ≫ b) (hc : IsClosedImmersion (prod.lift W.π a))
    (w : X ⟶ W) [IsFinite w.hom] :
    ∃ f : X ⟶ J₀.obj, IsFinite f.hom ∧ f.hom ≫ P.u = w.hom ≫ a ∧
      ∀ g : X ⟶ J₀.obj, g.hom ≫ P.u = w.hom ≫ a → g = f := by
  have hclosed := RelativeDiagonal.closed_lift hb hc
  let m := w.hom ≫ pullback.lift W.π a hb.symm ≫ P.base.isoPullback.inv
  have h : m ≫ J₀.base = X.π := by
    unfold m
    rw [Category.assoc, Category.assoc, P.base.isoPullback_inv_fst, pullback.lift_fst, w.over]
  have k : m ≫ P.u = w.hom ≫ a := by
    unfold m
    rw [Category.assoc, Category.assoc, P.base.isoPullback_inv_snd, pullback.lift_snd]
  refine ⟨⟨m,h⟩, inferInstanceAs (IsFinite m), k, ?_⟩
  intro g hg
  exact SFT.Hom.ext (P.base.hom_ext (g.over.trans h.symm) (hg.trans k.symm))

/-- Lift the original arrow itself, so stabilizers are retained. The source
is forced by the chosen complex coordinate and its original projection. -/
theorem arrow_map (J : ComplexAtlas R) (f : J.obj ⟶ J₀.obj) (l : R.R ⟶ D.R)
    (ht : l ≫ D.t = R.t ≫ f.hom ≫ P.u) (hs : R.s ≫ f.hom ≫ P.u = l ≫ D.s) :
    ∃ k : R.R ⟶ R₀.R, k ≫ R₀.s = R.s ≫ f.hom ∧ k ≫ R₀.t = R.t ≫ f.hom ∧ k ≫ P.r = l := by
  let k := P.target.lift l (R.t ≫ f.hom) (by rw [Category.assoc]; exact ht)
  have hk : k ≫ R₀.t = R.t ≫ f.hom := P.target.lift_snd ..
  have hr : k ≫ P.r = l := P.target.lift_fst ..
  refine ⟨k, P.base.hom_ext ?_ ?_, hk, hr⟩
  · rw [Category.assoc, J₀.compat, ← Category.assoc, hk, Category.assoc,
      Category.assoc, f.over, J.compat]
  · rw [Category.assoc, P.source, ← Category.assoc, hr, Category.assoc, hs]

/-- The target square remains Cartesian in the selected fibre. In particular
finiteness on objects gives finiteness on the actual scheme of arrows. -/
theorem finite_comparison (J : ComplexAtlas R) (hb : a ≫ D.p = W.π ≫ b)
    (hc : IsClosedImmersion (prod.lift W.π a)) (w : J.obj ⟶ W) [IsFinite w.hom]
    (l : R.R ⟶ D.R) (tgt : IsPullback l R.t D.t (w.hom ≫ a))
    (src : R.s ≫ w.hom ≫ a = l ≫ D.s) :
    ∃ f : J.obj ⟶ J₀.obj, IsFinite f.hom ∧ f.hom ≫ P.u = w.hom ≫ a ∧
      ∃ k : R.R ⟶ R₀.R, IsFinite k ∧ k ≫ P.r = l ∧
        k ≫ R₀.s = R.s ≫ f.hom ∧ IsPullback k R.t R₀.t f.hom := by
  obtain ⟨f, hf, hu, _⟩ := P.finite_map hb hc w
  obtain ⟨k, hs, ht, hr⟩ := P.arrow_map J f l (by rw [hu]; exact tgt.w) (by rw [hu]; exact src)
  have sq : IsPullback k R.t R₀.t f.hom := by
    refine IsPullback.of_right ?_ ht P.target
    rw [hr, hu]
    exact tgt
  exact ⟨f, hf, hu, k, MorphismProperty.of_isPullback (P := @IsFinite) sq.flip hf, hr, hs, sq⟩

/-- Interface of `ScalarAtlas.component_maps` for a closed component of a
finite modification, with the additional equation selecting one embedding. -/
theorem component_maps (J : ComplexAtlas R) (hb : a ≫ D.p = W.π ≫ b)
    (hc : IsClosedImmersion (prod.lift W.π a)) [IsFinite p.hom]
    (e : J.obj ⟶ N) [IsClosedImmersion e.hom] (l : R.R ⟶ D.R)
    (tgt : IsPullback l R.t D.t ((e ≫ p).hom ≫ a))
    (src : R.s ≫ (e ≫ p).hom ≫ a = l ≫ D.s) :
    ∃ f : J.obj ⟶ J₀.obj, IsFinite f.hom ∧ f.hom ≫ P.u = (e ≫ p).hom ≫ a ∧
      ∃ k : R.R ⟶ R₀.R, k ≫ R₀.s = R.s ≫ f.hom ∧ k ≫ R₀.t = R.t ≫ f.hom ∧ k ≫ P.r = l := by
  have : IsFinite (e ≫ p).hom := inferInstanceAs (IsFinite (e.hom ≫ p.hom))
  obtain ⟨f, hf, hu, k, _, hr, hs, sq⟩ := P.finite_comparison J hb hc (e ≫ p) l tgt src
  exact ⟨f, hf, hu, k, hs, sq.w, hr⟩

end RelativeScalarAtlas
end

namespace RelativeDiagonal
variable {S : Scheme.{0}} (D : Atlas S) (b : Sp ℂ ⟶ S)

/-- The actual complex fibre of the original groupoid. -/
abbrev R₀ : Atlas (Sp ℂ) := D.baseChange b
abbrev uMap : (R₀ D b).U ⟶ D.U := BaseChange.uMap b D
abbrev rMap : (R₀ D b).R ⟶ D.R := BaseChange.rMap b D

theorem obj_isPullback : IsPullback (R₀ D b).p (uMap D b) b D.p :=
  IsPullback.of_hasPullback b D.p

theorem target_isPullback : IsPullback (rMap D b) (R₀ D b).t D.t (uMap D b) :=
  (BaseChange.restrict_isPullback b D.t D.over.symm).flip

theorem source_isPullback : IsPullback (rMap D b) (R₀ D b).s D.s (uMap D b) :=
  (BaseChange.restrict_isPullback b (a := D.s ≫ D.p) (b := D.p) D.s rfl).flip

/-- Obtain the finite type condition on the fibre from the affine absolute
presentation used for the closed nodes. -/
theorem fiber_sft [IsAffine D.U] [LocallyOfFiniteType (terminal.from D.U)] :
    IsSFT (pullback.fst b D.p) := by
  have ht : IsSFT (D.p ≫ terminal.from S) := by rw [terminal.comp_from]; exact {}
  have : IsLocallyNoetherian (⊤_ Scheme.{0}) :=
    isLocallyNoetherian_of_isOpenImmersion (terminalIsTerminal.uniqueUpToIso specZIsTerminal).hom
  have := LocallyOfFiniteType.isLocallyNoetherian (terminal.from D.U)
  have : AlgebraicGeometry.IsNoetherian D.U := {}
  have hp : IsSFT D.p := {
    toIsSeparated := IsSeparated.of_comp D.p (terminal.from S)
    toLocallyOfFiniteType := locallyOfFiniteType_of_comp D.p (terminal.from S) }
  infer_instance

-- This instance is already available by base change whenever `D.p` is SFT.
variable [IsSFT (pullback.fst b D.p)]

/-- The arrow scheme is separated and finite type over ℂ by the finite
relative diagonal. It needs no separate assumption on `D.R`. -/
def J₀ : ComplexAtlas (R₀ D b) where
  base := (R₀ D b).p
  compat := (R₀ D b).over
  objFT := inferInstanceAs (IsSFT (pullback.fst b D.p))
  arrFT := by
    let A := R₀ D b
    have hp : IsSFT A.p := inferInstanceAs (IsSFT (pullback.fst b D.p))
    change IsSFT (A.s ≫ A.p)
    rw [← pullback.lift_fst_assoc A.s A.t A.over]
    constructor

/-- No independent scalar-comparison squares are assumed. -/
def scalarAtlas : RelativeScalarAtlas D b (J₀ D b) where
  u := uMap D b
  r := rMap D b
  base := obj_isPullback D b
  target := target_isPullback D b
  source := BaseChange.s_map b D

end RelativeDiagonal

#print axioms RelativeDiagonal.closed_lift
#print axioms RelativeScalarAtlas.finite_map
#print axioms RelativeScalarAtlas.arrow_map
#print axioms RelativeScalarAtlas.finite_comparison
#print axioms RelativeScalarAtlas.component_maps
#print axioms RelativeDiagonal.fiber_sft
#print axioms RelativeDiagonal.J₀
#print axioms RelativeDiagonal.scalarAtlas
end Positive.Active
end
