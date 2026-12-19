import OrbitShrink
import RelativeStep

/-! # Pass from orbit separation on a saturated open to the required window

The input open need not have been chosen inside the prescribed good locus.
No geometric hypotheses on the comparison target other than separatedness
and finite type over the complex numbers are needed.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive Positive.PathGeneration
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
variable {A : Atlas (Sp ℂ)} {J : ComplexAtlas A} {Z X O T : SchFT ℂ}

open RestrictedAtlas in
/-- A quotient window for the restricted relation is a window for the
original relation. This uses cartesianness on targets, not just inclusion of
complex point sets. -/
theorem LocalOrbit.of_restriction (e : X ⟶ J.obj) [IsOpenImmersion e.hom]
    (h : A.s ⁻¹' range e.hom = A.t ⁻¹' range e.hom)
    {v : T ⟶ X} {g : T ⟶ O} (Q : LocalOrbit (complex J e h) v g) :
    LocalOrbit J (v ≫ e) g := by
  refine ⟨?_,?_,?_⟩
  · have mem (y : X.X) : e.hom y ∈ range (v ≫ e).hom ↔ y ∈ range v.hom := by
      refine ⟨?_,?_⟩
      · rintro ⟨z,hz⟩
        exact ⟨z,e.hom.injective hz⟩
      · rintro ⟨z,rfl⟩
        exact ⟨z,rfl⟩
    have sub : range (v ≫ e).hom ⊆ range e.hom := by
      rintro _ ⟨z,rfl⟩
      exact ⟨v.hom z,rfl⟩
    intro r
    by_cases hr : r ∈ A.t ⁻¹' range e.hom
    · rw [← Scheme.Pullback.range_fst] at hr
      obtain ⟨b,rfl⟩ := hr
      change A.s (ι J e b) ∈ _ ↔ A.t (ι J e b) ∈ _
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← s_fac J e h,
        ← t_fac J e, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,mem,mem]
      exact Q.sat b
    · have hr' : r ∉ A.s ⁻¹' range e.hom := by rwa [h]
      exact iff_of_false (fun m ↦ hr' (sub m)) (fun m ↦ hr (sub m))
  · intro Y r x y hx hy
    have ht : r ≫ A.t = (y ≫ v.hom) ≫ e.hom := by rw [Category.assoc]; exact hy
    let w := target J e h
    let b := w.lift r (y ≫ v.hom) ht
    have hb : b ≫ RestrictedAtlas.map J e h = r := w.lift_fst ..
    refine Q.inv b x y ?_ (w.lift_snd ..)
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, source, ← Category.assoc,hb,Category.assoc,hx]
    rfl
  · intro x y hxy
    obtain ⟨r,hs,ht⟩ := Q.orbit x y hxy
    refine ⟨(arrMap J e h).pt r,?_,?_⟩
    · change J.src.pt _ = _
      rw [← SFT.pt_comp,arrMap_src,SFT.pt_comp,SFT.pt_comp]
      exact congrArg e.pt hs
    · change J.tgt.pt _ = _
      rw [← SFT.pt_comp,arrMap_tgt,SFT.pt_comp,SFT.pt_comp]
      exact congrArg e.pt ht

/-- The only quotient input needed on a normal part is one invariant
comparison separating pairs of complex points on a nonempty saturated open. -/
def LocalSeparation (J : ComplexAtlas A) : Prop :=
  ∃ (X Z : SchFT ℂ) (e : X ⟶ J.obj) (_ : IsOpenImmersion e.hom) (_ : Nonempty X.X)
      (h : A.s ⁻¹' range e.hom = A.t ⁻¹' range e.hom) (c : X ⟶ Z),
    let B := RestrictedAtlas.atlas J e h
    let K := RestrictedAtlas.complex J e h
    B.s ≫ c.hom = B.t ≫ c.hom ∧
    ∀ x y : X.ratPt, c.pt x = c.pt y → ∃ r, K.source r = x ∧ K.target r = y

theorem restriction_base (hp : J.base = A.p) (e : X ⟶ J.obj) [IsOpenImmersion e.hom]
    (h : A.s ⁻¹' range e.hom = A.t ⁻¹' range e.hom) :
    (RestrictedAtlas.complex J e h).base = (RestrictedAtlas.atlas J e h).p := by
  change X.π = e.hom ≫ A.p
  rw [← hp]
  exact e.over.symm

theorem restriction_laws [GroupoidLaws A] (e : X ⟶ J.obj) [IsOpenImmersion e.hom]
    (h : A.s ⁻¹' range e.hom = A.t ⁻¹' range e.hom) :
    GroupoidLaws (RestrictedAtlas.atlas J e h) :=
  GroupoidLaws.of_target_isPullback_join (RestrictedAtlas.target J e h)
    (RestrictedAtlas.source J e h) (RestrictedAtlas.unit_map J e h)
    (RestrictedAtlas.inv_map J e h) (RestrictedAtlas.join_map J e h)

/-- Pull back the prescribed dense open, shrink there, then return the
window to the original groupoid. -/
theorem LocalSeparation.window (q : LocalSeparation J) (hp : J.base = A.p)
    (hn : nnNormal A.U) (hc : SaturatedConnected J)
    (V : A.U.Opens) (hd : Dense (V : Set A.U)) :
    ∃ (O T : SchFT ℂ) (v : T ⟶ J.obj) (g : T ⟶ O),
      Nonempty T.X ∧ IsOpenImmersion v.hom ∧ Surjective g.hom ∧ Etale g.hom ∧
      Smooth O.π ∧ IsQuasiProjective O.π ∧ range v.hom ⊆ (V : Set A.U) ∧ LocalOrbit J v g := by
  obtain ⟨X,Z,e,he,hx,h,c,hi,ho⟩ := q
  have hc' := hc.on_open hn e h
  have hp' := restriction_base hp e h
  have hn' := nnNormal_of_open e.hom hn
  obtain ⟨O,T,v,g,ht,hv,hg,het,hs,hq,hr,Q⟩ := hc'.shrink_comparison hp' hn' c hi ho
    (e.hom ⁻¹ᵁ V) (hd.preimage e.hom.isOpenMap)
  refine ⟨O,T,v ≫ e,g,ht,?_,hg,het,hs,hq,?_,LocalOrbit.of_restriction e h Q⟩
  · exact inferInstanceAs (IsOpenImmersion (v.hom ≫ e.hom))
  · rintro _ ⟨z,rfl⟩
    exact hr (mem_range_self z)

theorem openQuotients_of_localSeparation
    (q : ∀ (A : Atlas (Sp ℂ)) [GroupoidLaws A] (J : ComplexAtlas A), J.base = A.p →
      IsAffine A.U → nnNormal A.U → SaturatedConnected J → LocalSeparation J) : OpenQuotients := by
  intro A hA J hp ha hn hc _ V hd _
  exact (q A J hp ha hn hc).window hp hn hc V hd

#print axioms LocalOrbit.of_restriction
#print axioms restriction_laws
#print axioms LocalSeparation.window
#print axioms openQuotients_of_localSeparation
end Positive.Active
end
