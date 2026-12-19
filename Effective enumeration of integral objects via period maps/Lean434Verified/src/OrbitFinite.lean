import AbsoluteAtlas
import SaturatedSmooth
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-! # From separation of complex orbits to quasi-finiteness

The relation is proper over every separated comparison of pairs. Its image
is thus closed. Density of complex points upgrades a test on complex orbits
to surjectivity onto the whole scheme of pairs over the comparison target.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive Positive.PathGeneration
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
variable {A : Atlas (Sp ℂ)} (J : ComplexAtlas A) {Z : SchFT ℂ}

/-- The comparison of pair schemes
is separated, irrespective of the singularities of the target. -/
theorem proper_pairs (hp : J.base = A.p) (c : J.obj ⟶ Z)
    (hover : A.s ≫ c.hom = A.t ≫ c.hom) : IsProper (pullback.lift A.s A.t hover) := by
  have eq : c.hom ≫ Z.π = A.p := c.over.trans hp
  let f := pullback.fst c.hom c.hom
  let g := pullback.snd c.hom c.hom
  let k := pullback.lift f g (show f ≫ A.p = g ≫ A.p by
    rw [← eq, ← Category.assoc, ← Category.assoc, pullback.condition])
  have hk : (pullback.lift A.s A.t hover) ≫ k = pullback.lift A.s A.t A.over := by
    apply pullback.hom_ext <;> simp [k, f, g]
  have : IsProper (pullback.lift A.s A.t hover ≫ k) := by rw [hk]; infer_instance
  have : IsSeparated (k ≫ pullback.fst A.p A.p) := by
    rw [show k ≫ pullback.fst A.p A.p = f from pullback.lift_fst ..]
    infer_instance
  have := IsSeparated.of_comp k (pullback.fst A.p A.p)
  exact IsProper.of_comp _ k

/-- It suffices to check the implication on complex points. -/
theorem surjective_pairs (hp : J.base = A.p) (c : J.obj ⟶ Z)
    (hover : A.s ≫ c.hom = A.t ≫ c.hom)
    (orb : ∀ x y : J.obj.ratPt, c.pt x = c.pt y → ∃ r, J.source r = x ∧ J.target r = y) :
    Surjective (pullback.lift A.s A.t hover) := by
  have := proper_pairs J hp c hover
  let f := pullback.fst c.hom c.hom
  let g := pullback.snd c.hom c.hom
  have e : f ≫ J.base = g ≫ J.base := by
    have eq : c.hom ≫ Z.π = J.base := c.over
    rw [← eq, ← Category.assoc, ← Category.assoc, pullback.condition]
  have : IsSFT J.base := J.objFT
  have : IsSFT (f ≫ J.base) := by constructor
  let Y : SchFT ℂ := ⟨_, f ≫ J.base⟩
  let u : Y ⟶ J.obj := ⟨f,rfl⟩
  let v : Y ⟶ J.obj := ⟨g,e.symm⟩
  let l := pullback.lift A.s A.t hover
  have hl : IsClosed (range l) := l.isClosedMap.isClosed_range
  refine ⟨fun x ↦ hl.closure_subset_iff.mpr ?_ (Y.denseRange_ratPt x)⟩
  rintro _ ⟨z,rfl⟩
  have he : c.pt (u.pt z) = c.pt (v.pt z) := by
    apply Subtype.ext
    apply Scheme.pt.ext
    change (z.val.hom ≫ f) ≫ c.hom = (z.val.hom ≫ g) ≫ c.hom
    rw [Category.assoc, Category.assoc, pullback.condition]
  obtain ⟨r,hs,ht⟩ := orb _ _ he
  have hr : r.val.hom ≫ l = z.val.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      exact congrArg (fun a : J.obj.ratPt => a.val.hom) hs
    · rw [Category.assoc, pullback.lift_snd]
      exact congrArg (fun a : J.obj.ratPt => a.val.hom) ht
  exact ⟨r.val.hom (IsLocalRing.closedPoint ℂ),congrArg (fun k => k (IsLocalRing.closedPoint ℂ)) hr⟩

/-- Each fibre, including fibres over non-closed points, is contained in
the target image of a finite fibre of the étale source. -/
theorem locallyQuasiFinite_of_orbits (hp : J.base = A.p) (c : J.obj ⟶ Z)
    (hover : A.s ≫ c.hom = A.t ≫ c.hom)
    (orb : ∀ x y : J.obj.ratPt, c.pt x = c.pt y → ∃ r, J.source r = x ∧ J.target r = y) :
    LocallyQuasiFinite c.hom := by
  have sur := surjective_pairs J hp c hover orb
  have : LocallyQuasiFinite A.s := Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified A.s
  have : IsSFT A.p := hp ▸ J.objFT
  have := AbsoluteAtlas.source_sft A
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro z
  by_cases h : z ∈ range c.hom
  · obtain ⟨x,rfl⟩ := h
    apply ((A.s.finite_preimage_singleton x).image A.t).subset
    intro y hy
    obtain ⟨q,hx,hy'⟩ := Scheme.Pullback.exists_preimage_pullback (f := c.hom) (g := c.hom)
      x y (show c.hom y = c.hom x from hy).symm
    obtain ⟨r,rfl⟩ := (pullback.lift A.s A.t hover).surjective q
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst] at hx
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd] at hy'
    exact ⟨r,hx,hy'⟩
  · exact finite_empty.subset fun x hx ↦ (h ⟨x,hx⟩).elim

#print axioms proper_pairs
#print axioms surjective_pairs
#print axioms locallyQuasiFinite_of_orbits
end Positive.Active
end
