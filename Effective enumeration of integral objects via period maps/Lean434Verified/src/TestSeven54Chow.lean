import TestSeven54Analytic

/-! # A projective SNC resolution dominating the given proper modification
The glued threefold blowdown is known to be proper. Chow's lemma and resolution
of the closure of the common open avoid assuming that blowdown projective. -/
noncomputable section
namespace Q478.TheoremSeven.Seven54
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence Q478.Res.Glue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500

variable {X Y Z B : Scheme.{0}}

/-- An equality over the isomorphism open determines the point upstairs. -/
private theorem unique_over (p : Y ⟶ X) (W : X.Opens) [IsIso (p ∣_ W)]
    {y t : Y} (e : p t = p y) (ht : p t ∈ W) : t = y := by
  let D := p ⁻¹ᵁ W
  have hi : IsOpenImmersion (D.ι ≫ p) := by
    unfold D
    rw [← morphismRestrict_ι]
    infer_instance
  have hy : p y ∈ W := e ▸ ht
  have he : (D.ι ≫ p) ⟨t, ht⟩ = (D.ι ≫ p) ⟨y, hy⟩ := e
  exact congrArg (fun x : D ↦ x.val) ((D.ι ≫ p).isOpenEmbedding.injective he)

private theorem common_open (p : Y ⟶ X) (W : X.Opens) [IsIso (p ∣_ W)]
    (z : Z ⟶ Y) (V : Y.Opens) (g : V.toScheme ⟶ Z)
    (sq : IsPullback g (𝟙 _) z V.ι)
    (T : Y.Opens) (hV : T ≤ V) (hW : T ≤ p ⁻¹ᵁ W) :
    IsOpenImmersion (T.ι ≫ p) ∧
    (Y.homOfLE hV ≫ g) ≫ z = T.ι ∧
    (z ≫ p) ⁻¹' Set.range (T.ι ≫ p) ⊆ Set.range (Y.homOfLE hV ≫ g) := by
  have hg : g ≫ z = V.ι := sq.w.trans (Category.id_comp _)
  have ht : (Y.homOfLE hV ≫ g) ≫ z = T.ι := by
    rw [Category.assoc, hg, Scheme.homOfLE_ι]
  refine ⟨?_, ht, ?_⟩
  · rw [← Y.homOfLE_ι hW, Category.assoc, ← morphismRestrict_ι]
    infer_instance
  · have rg : Set.range g = z ⁻¹' Set.range V.ι := by
      simpa only [Set.preimage_univ, Set.image_univ] using
        Scheme.image_preimage_eq_of_isPullback sq.flip Set.univ
    rintro a ⟨t, he⟩
    have eq : T.ι t = z a := unique_over p W he (hW t.property)
    have ha : a ∈ Set.range g := by
      rw [rg, V.range_ι]
      change z a ∈ V
      rw [← eq]
      exact hV t.property
    obtain ⟨b, rfl⟩ := ha
    refine ⟨t, ?_⟩
    rw [Scheme.Hom.comp_apply]
    apply congrArg (⇑g)
    apply V.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, ← hg, Scheme.Hom.comp_apply]
    exact eq

/-- The refinement is over the actual (possibly reidentified) target `B`.
The returned arrow `a` is a scheme map all the way to the old smooth source. -/
theorem dominating_resolution (p : Y ⟶ X) [IsProper p] [Surjective p]
    [IsAffine X] [IrreducibleSpace Y] (W : X.Opens) [IsIso (p ∣_ W)]
    (hd : Dense (p ⁻¹' (W : Set X))) (d : X ⟶ B) [IsIso d]
    (f : B ⟶ Sp ℂ) [IsQuasiProjective f] (hs : Smooth (p ≫ d ≫ f)) :
    ∃ (U : Scheme.{0}) (i : U ⟶ B), IsOpenImmersion i ∧ DenseRange i ∧
      ∃ (M : Resolution.Model (i ≫ f)) (a : M.Y ⟶ Y), M.Resolves i f (a ≫ p ≫ d) := by
  obtain ⟨Z,z,V,g,_,hv,sq,_,_,_,_,hz⟩ := BoxProjective.chow p
  let T := V ⊓ (p ⁻¹ᵁ W)
  have hV : T ≤ V := inf_le_left
  have hW : T ≤ p ⁻¹ᵁ W := inf_le_right
  obtain ⟨hop, hcomm, hpre⟩ := common_open p W z V g sq T hV hW
  have hdT : DenseRange T.ι := by
    rw [DenseRange, T.range_ι]
    exact T.isOpen.dense (hd.inter_open_nonempty _ V.isOpen hv.nonempty)
  let i := (T.ι ≫ p) ≫ d
  let q := (z ≫ p) ≫ d
  let j := Y.homOfLE hV ≫ g
  have hi : IsOpenImmersion i := by unfold i; infer_instance
  have hdi : DenseRange i := d.denseRange.comp (p.denseRange.comp hdT p.continuous) d.continuous
  have hj : IsOpenImmersion g := MorphismProperty.of_isPullback sq.flip inferInstance
  have hj' : IsOpenImmersion j := by unfold j; infer_instance
  have hq : IsProjective q := by
    have := hz.isProjective
    have := IsProjective.of_isClosedImmersion d
    exact IsProjective.comp _ _
  have := IsProjective.isQuasiProjective q
  have comm : j ≫ q = i := by
    unfold q i j
    rw [← Category.assoc, ← Category.assoc, hcomm]
  have hu : Smooth (i ≫ f) := by
    unfold i
    rw [Category.assoc, Category.assoc]
    infer_instance
  obtain ⟨_,_,M,c,_,_,hr⟩ := resolve_reduced_closure j (q ≫ f)
    (u := i ≫ f) (by rw [← Category.assoc, comm]) hu
  let b := c ≫ j.imageι
  have hb : IsProjective b := hr.projective
  have res : M.Resolves i f (b ≫ q) := by
    refine M.resolves_of ((Category.assoc b q f).trans hr.over)
      ((Category.assoc M.j b q).symm.trans ((congrArg (· ≫ q) hr.comm).trans comm)) ?_
    rw [← hr.preimage]
    rintro y ⟨t, he⟩
    apply hpre
    exact ⟨t, d.isOpenEmbedding.injective he⟩
  refine ⟨_,i,hi,hdi,M,b ≫ z,?_⟩
  simpa only [q, Category.assoc] using res

end Q478.TheoremSeven.Seven54
end
