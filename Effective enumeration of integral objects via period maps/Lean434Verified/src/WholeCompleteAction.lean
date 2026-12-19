import WholeCoprodAction
import WholeOpenImage
import WholeOpenAction

/-! # Proposition 4.2: fill exactly the missing components with the identity

An equivariant finite étale map already has clopen saturated image. No
chosen decomposition or hypothesis on the connected components is needed.
The old patch, not an extra copy of it, is used for the dominant map.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech OAI.NumberTheory.Vojta.Geometry
namespace Positive.Whole.AtlasAction
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {S B V N P W : Scheme.{0}} {D : Atlas S} {a : N ⟶ D.U} {π : N ⟶ B}
  {b : V ⟶ D.U} {ρ : V ⟶ B} {A : AtlasAction D a π} {C : AtlasAction D b ρ} {q : V ⟶ N}

theorem Equivariant.preimage_range (hq : C.Equivariant A q) {r : P ⟶ D.R} {x y : P ⟶ N}
    (h : Carries A.act r x y) : x ⁻¹' Set.range q ⊆ y ⁻¹' Set.range q := by
  let u := pullback.fst x q
  let v := pullback.snd x q
  have k := A.pre h u
  rw [show u ≫ x = v ≫ q from pullback.condition] at k
  obtain ⟨w,_,hw⟩ := hq.lift_carries k
  rw [← range_fst_of_isPullback (IsPullback.of_hasPullback x q)]
  rintro _ ⟨t,rfl⟩
  exact ⟨w t,congrArg (fun f : pullback x q ⟶ N => f t) hw⟩

variable [GroupoidLaws D] [IsFinite q] [Etale q]

theorem Equivariant.range_data (hq : C.Equivariant A q) :
    ∃ H : N.Opens, (H : Set N) = Set.range q ∧ IsClopen (H : Set N) ∧ A.Saturated H := by
  have h : Carries A.act (pullback.fst D.t a) (pullback.snd D.t a) A.act :=
    ⟨pullback.condition, by rw [pullback.lift_fst_snd,Category.id_comp]⟩
  refine ⟨⟨Set.range q,q.isOpenMap.isOpen_range⟩,rfl,
    ⟨q.isClosedMap.isClosed_range,q.isOpenMap.isOpen_range⟩,?_⟩
  exact le_antisymm (hq.preimage_range (A.reverse h)) (hq.preimage_range h)

/-- In addition to surjectivity, the new cover agrees with the old cover on
its entire image. The complement maps isomorphically onto the omitted open. -/
theorem Equivariant.complete (hq : C.Equivariant A q) (hπ : q ≫ π = ρ) :
    ∃ (K : N.Opens) (_ : (K : Set N) = (Set.range q)ᶜ) (_ : A.Saturated K)
      (_ : IsFinite (coprod.desc q K.ι)) (_ : Etale (coprod.desc q K.ι))
      (_ : Surjective (coprod.desc q K.ι))
      (E : AtlasAction D (coprod.desc q K.ι ≫ a) (coprod.desc q K.ι ≫ π)),
      E.Equivariant A (coprod.desc q K.ι) ∧ C.Equivariant E coprod.inl ∧
      IsPullback (coprod.inr : K.toScheme ⟶ V ⨿ K.toScheme) (𝟙 K.toScheme)
        (coprod.desc q K.ι) K.ι := by
  obtain ⟨H,e,hc,hs⟩ := hq.range_data
  obtain ⟨K,hK,hKs,hf,he,G,hG⟩ := A.complement_data hs hc
  rw [e] at hK
  obtain ⟨E,hE,hi,_⟩ := coprod_over hq hG hπ rfl
  let t := coprod.desc q K.ι
  have het : Etale t := by
    refine IsZariskiLocalAtSource.of_openCover (P := @Etale.{0})
      (coprodOpenCover.{0,0} V K.toScheme) ?_
    rintro (_ | _)
    · change Etale (coprod.inl ≫ coprod.desc q K.ι)
      rw [coprod.inl_desc]; infer_instance
    · change Etale (coprod.inr ≫ coprod.desc q K.ι)
      rw [coprod.inr_desc]; infer_instance
  have sur : Surjective t := by
    rw [surjective_iff]
    intro n
    by_cases hn : n ∈ Set.range q
    · obtain ⟨v,rfl⟩ := hn
      exact ⟨(coprod.inl : V ⟶ V ⨿ K.toScheme) v,congrArg (fun f : V ⟶ N => f v) (coprod.inl_desc q K.ι)⟩
    · have hn' : n ∈ (K : Set N) := hK.symm ▸ (show n ∈ (Set.range q)ᶜ from hn)
      obtain ⟨v,hv⟩ := (show n ∈ Set.range K.ι by rwa [K.range_ι])
      exact ⟨(coprod.inr : K.toScheme ⟶ V ⨿ K.toScheme) v,(congrArg (fun f : K.toScheme ⟶ N => f v) (coprod.inr_desc q K.ι)).trans hv⟩
  refine ⟨K,hK,hKs,inferInstance,het,sur,E,hE,hi,?_⟩
  refine (IsOpenImmersion.isPullback _ _ _ _ (by rw [coprod.inr_desc,Category.id_comp]) ?_).flip
  rw [K.opensRange_ι]
  apply SetLike.coe_injective
  rw [Scheme.Hom.coe_preimage,hK,Scheme.Hom.coe_opensRange]
  have hcomp := isCompl_range_inl_inr V K.toScheme
  ext z
  by_cases hz : z ∈ Set.range (coprod.inr : K.toScheme ⟶ V ⨿ K.toScheme)
  · refine iff_of_true ?_ hz
    obtain ⟨v,rfl⟩ := hz
    change ((coprod.inr ≫ coprod.desc q K.ι) : K.toScheme ⟶ N) v ∈ (Set.range q)ᶜ
    rw [coprod.inr_desc,← hK]
    exact v.property
  · refine iff_of_false ?_ hz
    have hz' : z ∈ Set.range (coprod.inl : V ⟶ V ⨿ K.toScheme) := by
      rw [← hcomp.symm.compl_eq]; exact hz
    obtain ⟨v,rfl⟩ := hz'
    change ¬ ((coprod.inl ≫ coprod.desc q K.ι) : V ⟶ N) v ∈ (Set.range q)ᶜ
    rw [coprod.inl_desc]
    exact fun h => h ⟨v,rfl⟩

/-- Extend the cover and transport the patch without adding points to the patch. -/
theorem Equivariant.complete_patch (hq : C.Equivariant A q) (hπ : q ≫ π = ρ)
    {H : V.Opens} (hH : C.Saturated H) {g : H.toScheme ⟶ W} [IsDominant g]
    (hg : C.Invariant H g) {τ : W ⟶ B} (eg : g ≫ τ = H.ι ≫ ρ) :
    ∃ (V' : Scheme.{0}) (q' : V' ⟶ N) (_ : IsFinite q') (_ : Etale q') (_ : Surjective q')
      (E : AtlasAction D (q' ≫ a) (q' ≫ π)) (_ : E.Equivariant A q')
      (L : V'.Opens) (_ : E.Saturated L) (f : L.toScheme ⟶ W) (_ : IsDominant f),
      E.Invariant L f ∧ f ≫ τ = L.ι ≫ q' ≫ π := by
  obtain ⟨K,_,_,hf,he,hs,E,hE,hi,_⟩ := hq.complete hπ
  obtain ⟨hsat,hd,hinv,ho⟩ := hi.open_image (by rw [coprod.inl_desc_assoc,hπ]) hH hg eg
  exact ⟨_,_,hf,he,hs,E,hE,_,hsat,_,hd,hinv,ho⟩

#print axioms Equivariant.range_data
#print axioms Equivariant.complete
#print axioms Equivariant.complete_patch
end
end Positive.Whole.AtlasAction
