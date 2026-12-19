import RegularCover
import PlaceFiber

/-! # Positive rank on the entire normalization (§§4.2–4.3)

Complete a finite étale map by the identity on the clopen complement of its
image. This does not change the cover on the image, even as a scheme. In
particular the two cartesian squares of an interior realization survive.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace Positive.Active
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4500
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} {W N V B T O A : SchFT ℂ}
    {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}
    {u : T ⟶ N} {g : T ⟶ O} {π : A ⟶ O}

/-- The extra summand covers exactly the missing components. In particular
no new point lies over the image of the given map. -/
theorem complete_finite_etale (q : V ⟶ N) [IsFinite q.hom] [Etale q.hom] :
    ∃ (V' : SchFT ℂ) (k : V ⟶ V') (q' : V' ⟶ N),
      IsOpenImmersion k.hom ∧ IsFinite q'.hom ∧ Etale q'.hom ∧
      Surjective q'.hom ∧ k ≫ q' = q ∧
      ∀ z : V'.X, q'.hom z ∈ Set.range q.hom → z ∈ Set.range k.hom := by
  let C : N.X.Opens := ⟨(Set.range q.hom)ᶜ, q.hom.isClosedMap.isClosed_range.isOpen_compl⟩
  have hc : IsClosedImmersion C.ι := .of_isPreimmersion _ (by
    rw [C.range_ι]
    exact q.hom.isOpenMap.isOpen_range.isClosed_compl)
  let t := coprod.desc q.hom C.ι
  have hl : (coprod.inl : V.X ⟶ V.X ⨿ C.toScheme) ≫ t = q.hom := coprod.inl_desc ..
  have hr : (coprod.inr : C.toScheme ⟶ V.X ⨿ C.toScheme) ≫ t = C.ι := coprod.inr_desc ..
  have fin : IsFinite t := by unfold t; infer_instance
  have et : Etale t := by
    refine IsZariskiLocalAtSource.of_openCover (P := @Etale) (coprodOpenCover.{0,0} V.X C.toScheme) ?_
    rintro (x | y)
    · change Etale ((coprod.inl : V.X ⟶ V.X ⨿ C.toScheme) ≫ t)
      rw [hl]; infer_instance
    · change Etale ((coprod.inr : C.toScheme ⟶ V.X ⨿ C.toScheme) ≫ t)
      rw [hr]; infer_instance
  have sur : Surjective t := by
    refine ⟨fun n => ?_⟩
    by_cases hn : n ∈ Set.range q.hom
    · obtain ⟨x,rfl⟩ := hn
      exact ⟨(coprod.inl : V.X ⟶ V.X ⨿ C.toScheme) x, by rw [← Scheme.Hom.comp_apply, hl]⟩
    · have hz : n ∈ Set.range C.ι := by rw [C.range_ι]; exact hn
      obtain ⟨x,rfl⟩ := hz
      exact ⟨(coprod.inr : C.toScheme ⟶ V.X ⨿ C.toScheme) x, by rw [← Scheme.Hom.comp_apply, hr]⟩
  have : IsSFT t := by constructor
  let V' : SchFT ℂ := ⟨_, t ≫ N.π⟩
  let q' : V' ⟶ N := ⟨t,rfl⟩
  let k : V ⟶ V' := ⟨coprod.inl,by
    change (coprod.inl : V.X ⟶ V.X ⨿ C.toScheme) ≫ t ≫ N.π = V.π
    rw [← Category.assoc,hl,q.over]⟩
  refine ⟨V',k,q',inferInstanceAs (IsOpenImmersion (coprod.inl : V.X ⟶ V.X ⨿ C.toScheme)),
    fin,et,sur,SFT.Hom.ext hl,?_⟩
  change ∀ z : ↑(V.X ⨿ C.toScheme), t z ∈ Set.range q.hom →
    z ∈ Set.range (coprod.inl : V.X ⟶ V.X ⨿ C.toScheme)
  intro z
  obtain ⟨x|y,rfl⟩ := (coprodMk V.X C.toScheme).surjective z
  · rw [coprodMk_inl]
    exact fun _ => ⟨x,rfl⟩
  · rw [coprodMk_inr,← Scheme.Hom.comp_apply,hr]
    exact fun hy => False.elim (y.property hy)

/-- The old pullback is still the *whole* restriction, not just a summand,
if it already covers the test scheme. -/
theorem pullback_after_completion {V' : SchFT ℂ} {i : B ⟶ V} {r : B ⟶ T}
    {q : V ⟶ N} {k : V ⟶ V'} {q' : V' ⟶ N}
    [IsOpenImmersion k.hom] [Surjective r.hom]
    (sq : IsPullback i.hom r.hom q.hom u.hom) (eq : k ≫ q' = q)
    (image : ∀ z : V'.X, q'.hom z ∈ Set.range q.hom → z ∈ Set.range k.hom) :
    IsPullback (i ≫ k).hom r.hom q'.hom u.hom := by
  have e : k.hom ≫ q'.hom = q.hom := congrArg SFT.Hom.hom eq
  refine IsPullback.mk' (by rw [SFT.comp_hom,Category.assoc,e,sq.w]) ?_ ?_
  · intro P s t hi hr
    apply sq.hom_ext _ hr
    apply (cancel_mono k.hom).mp
    simpa only [SFT.comp_hom,Category.assoc] using hi
  · intro P x y hx
    have sub : Set.range x ⊆ Set.range k.hom := by
      rintro _ ⟨z,rfl⟩
      apply image
      obtain ⟨b,hb⟩ := r.hom.surjective (y z)
      exact ⟨i.hom b,by rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply,hb,
        ← Scheme.Hom.comp_apply,← hx,Scheme.Hom.comp_apply]⟩
    let l := IsOpenImmersion.lift k.hom x sub
    have hl : l ≫ k.hom = x := IsOpenImmersion.lift_fac ..
    have hu : l ≫ q.hom = y ≫ u.hom := by rw [← e,← Category.assoc,hl,hx]
    exact ⟨sq.lift l y hu,by rw [SFT.comp_hom,← Category.assoc,IsPullback.lift_fst,hl],
      sq.lift_snd ..⟩

/-- In a realization `π` is surjective. The two original cartesian squares
and the very same `HasAction` on their open coexist with surjectivity of `q`
over all of `N`. This keeps the existing open-level action data; it does not
assert a groupoid cocycle on the added complement, which `Whole`/`Spreads`
do not provide. -/
theorem Spreads.surjective_whole [IsOpenImmersion u.hom] [Surjective g.hom]
    [Surjective π.hom] (h : Spreads u g π)
    (hu : Set.range (u ≫ p).hom ⊆ Set.range U.ι)
    (ha : HasAction D ((u ≫ p).hom ≫ a) g.hom) :
    ∃ d : Whole D p a U A, Surjective d.q.hom ∧ ∃ r : d.B ⟶ T,
      IsPullback d.i.hom r.hom d.q.hom u.hom ∧ IsPullback r.hom d.f.hom g.hom π.hom := by
  obtain ⟨V,B,q,i,r,f,hfin,het,h1,h2⟩ := h
  obtain ⟨V',k,q',hk,hfin',het',hs,eq,image⟩ := complete_finite_etale q
  have sr : Surjective r.hom := MorphismProperty.of_isPullback (P := @Surjective) h2.flip inferInstance
  have sq := pullback_after_completion h1 eq image
  have oi : IsOpenImmersion (i ≫ k).hom := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) sq.flip inferInstance
  have sf : Surjective f.hom := MorphismProperty.of_isPullback (P := @Surjective) h2 inferInstance
  have e : (i ≫ k) ≫ q' = r ≫ u := SFT.Hom.ext sq.w
  refine ⟨⟨V',B,q',i ≫ k,f,hfin',het',oi,?_,sf,?_⟩,hs,r,sq,h2⟩
  · rw [← Category.assoc,e,Category.assoc]
    rintro _ ⟨z,rfl⟩
    exact hu ⟨r.hom z,rfl⟩
  · rw [← Category.assoc,e,Category.assoc,SFT.comp_hom,Category.assoc]
    obtain ⟨l,lg,lb⟩ := ha
    obtain ⟨l',lb',lg'⟩ := action_restrict (D := D) h2 _ l lb lg
    exact ⟨l',lg',lb'⟩

/-- The full `CoverOnNormal` conclusion, with positive rank on every
component and a witness that the open carrying the dominant map is nonempty. -/
def SurjectiveCoverOnNormal (W N : SchFT ℂ) (p : N ⟶ W) (a : W.X ⟶ D.U)
    (U : W.X.Opens) : Prop :=
  ∃ (X V Y : SchFT ℂ) (j : X ⟶ V) (q : V ⟶ N) (g : X ⟶ Y)
    (_ : Smooth Y.π) (_ : IsIntegral Y.X) (_ : IsDominant g.hom),
    IsOpenImmersion j.hom ∧ IsFinite q.hom ∧ Etale q.hom ∧ Surjective q.hom ∧
    Nonempty X.X ∧ Set.range (j ≫ q ≫ p).hom ⊆ Set.range U.ι ∧
    IsProjective Y.π ∧ 0 < topologicalKrullDim Y.X ∧ Big (canonical Y.π) ∧
    HasAction D ((j ≫ q ≫ p).hom ≫ a) g.hom

/-- Keep `X`, `Y`, the dominant map, and the very same action on the open.
Only its embedding in the completed cover changes. The conclusion retains
exactly the action field of `CoverOnNormal`, not a new global descent cocycle. -/
theorem surjective_cover_iff : SurjectiveCoverOnNormal (D := D) W N p a U ↔
    CoverOnNormal (D := D) W N p a U := by
  constructor
  · rintro ⟨X,V,Y,j,q,f,hs,hi,hg,hj,hq,he,_,_,hr,hp,hd,hb,ha⟩
    exact ⟨X,V,Y,j,q,f,hs,hi,hg,hj,hq,he,hr,hp,hd,hb,ha⟩
  · rintro ⟨X,V,Y,j,q,f,hs,hi,hg,hj,hq,he,hr,hp,hd,hb,ha⟩
    obtain ⟨V',k,q',hk,hf,het,hsur,hkq,_⟩ := complete_finite_etale q
    have hj' : IsOpenImmersion (j ≫ k).hom := inferInstanceAs (IsOpenImmersion (j.hom ≫ k.hom))
    have eq : (j ≫ k) ≫ q' ≫ p = j ≫ q ≫ p := by
      rw [Category.assoc,← Category.assoc k q' p,hkq]
    exact ⟨X,V',Y,j ≫ k,q',f,hs,hi,hg,hj',hf,het,hsur,f.hom.denseRange.nonempty,
      by rw [eq]; exact hr,hp,hd,hb,by rw [eq]; exact ha⟩

/-- Apply directly to the general-type sheet of the regular quotient. -/
theorem Whole.surjective_cover_of_sheet [Smooth O.π] [IrreducibleSpace O.X]
    (π : A ⟶ O) [Etale π.hom] (hO : 0 < topologicalKrullDim O.X)
    (d : Whole D p a U A) (h : GeneralTypeSheet A) :
    SurjectiveCoverOnNormal (D := D) W N p a U :=
  surjective_cover_iff.mpr (d.cover_of_sheet π hO h)

/-- No change of hypotheses at the chosen place or of the normalization. -/
theorem surjective_step_at {σ : Sp ℂ ⟶ S} (h : PlaceFiber.NormalStepAt D σ) :
    PlaceFiber.StepAt D σ (SurjectiveCoverOnNormal (D := D)) :=
  PlaceFiber.StepAt.map h (fun _ _ _ _ _ _ hc => surjective_cover_iff.mpr hc)

#print axioms complete_finite_etale
#print axioms pullback_after_completion
#print axioms Spreads.surjective_whole
#print axioms surjective_cover_iff
#print axioms Whole.surjective_cover_of_sheet
#print axioms surjective_step_at
end
end Positive.Active

/-! ## Surjective finite étale covers for `Positive.Whole.Certificate`

Here the certificate uses only the composite on the chosen open `X`. We may therefore
add all of `N` as a summand: unlike the construction above, this need not preserve a
cartesian square over the image of `q`.
-/
namespace Positive.Whole

universe u
variable {X V N Z : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The right inclusion is a section; the left inclusion realizes the original cover. -/
theorem finite_etale_coprod_id (q : V ⟶ N) [IsFinite q] [Etale q] :
    IsFinite (coprod.desc q (𝟙 N)) ∧ Etale (coprod.desc q (𝟙 N)) ∧
    Surjective (coprod.desc q (𝟙 N)) ∧ IsOpenImmersion (coprod.inl : V ⟶ V ⨿ N) ∧
    coprod.inl ≫ coprod.desc q (𝟙 N) = q := by
  refine ⟨inferInstance, ?_, ?_, inferInstance, coprod.inl_desc ..⟩
  · refine IsZariskiLocalAtSource.of_openCover (P := @Etale.{u})
      (coprodOpenCover.{u, 0} V N) ?_
    rintro (_ | _)
    · change Etale (coprod.inl ≫ coprod.desc q (𝟙 N))
      rw [coprod.inl_desc]
      infer_instance
    · change Etale (coprod.inr ≫ coprod.desc q (𝟙 N))
      rw [coprod.inr_desc]
      infer_instance
  · have : Surjective (coprod.inr ≫ coprod.desc q (𝟙 N)) := by
      rw [coprod.inr_desc]
      infer_instance
    exact Surjective.of_comp coprod.inr _

/-- The chosen open still maps to `N` by exactly the original morphism. -/
theorem coprod_id_open (j : X ⟶ V) [IsOpenImmersion j] (q : V ⟶ N) :
    IsOpenImmersion (j ≫ (coprod.inl : V ⟶ V ⨿ N)) ∧
    (j ≫ coprod.inl) ≫ coprod.desc q (𝟙 N) = j ≫ q := by
  exact ⟨inferInstance, by rw [Category.assoc, coprod.inl_desc]⟩

/-- Witnesses in certificate order. Rewriting by the last equality transports the range,
base, chart and equivariance conditions without changing `X` or its maps to the target. -/
theorem surjective_completion (j : X ⟶ V) [IsOpenImmersion j] (q : V ⟶ N)
    [IsFinite q] [Etale q] (p : N ⟶ Z) :
    ∃ (V' : Scheme.{u}) (q' : V' ⟶ N) (_ : IsFinite q') (_ : Etale q')
      (_ : Surjective q') (j' : X ⟶ V'), IsOpenImmersion j' ∧ j' ≫ q' ≫ p = j ≫ q ≫ p := by
  obtain ⟨hf, he, hs, _, _⟩ := finite_etale_coprod_id q
  obtain ⟨hj, hjq⟩ := coprod_id_open j q
  refine ⟨V ⨿ N, coprod.desc q (𝟙 N), hf, he, hs, j ≫ coprod.inl, hj, ?_⟩
  rw [← Category.assoc, hjq, Category.assoc]

#print axioms finite_etale_coprod_id
#print axioms coprod_id_open
#print axioms surjective_completion

end Positive.Whole
