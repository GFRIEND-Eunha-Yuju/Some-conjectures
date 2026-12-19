import TestPower60RamifyRootLocal

/-! Actual adapted charts at every point of the projective cover. -/
noncomputable section
namespace Q478.Power60.Ramify
open AlgebraicGeometry CategoryTheory Limits Scheme AffineSpace Scheme.IdealSheafData
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X Y : Scheme.{0}} {α : Type} {m : ℕ} {p : Y ⟶ X} {f : X ⟶ base} {y : Y}

/-- Both systems are full smooth charts. `H` is the reduced product at `y`. -/
def Adapted (f : X ⟶ base) (p : Y ⟶ X) (y : Y) (m : ℕ) (H : Ideal (Y.Os y)) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (k : ℕ) (z : β → X.Os (p y)) (u : β → Y.Os y)
      (r : Fin k → X.Os (p y)),
    f.Chart (p y) (Sum.elim z r) ∧ (p ≫ f).Chart y (Sum.elim u (p.mapOs y ∘ r)) ∧
      (∀ i, p.mapOs y (z i) = u i ^ m) ∧ H = Ideal.span {∏ i, u i}

lemma product_on [Fintype α] (P : α → Prop) [ft : Fintype (Subtype P)]
    (E : α → Y.IdealSheafData) (hy : ∀ i, ¬ P i → y ∉ (E i).support) :
    (∏ i, E i).stalk y = ∏ i : Subtype P, (E i).stalk y := by
  classical
  rw [stalk_prod]
  have he : ∏ i ∈ Finset.univ.filter P, (E i).stalk y = ∏ i, (E i).stalk y := by
    refine Finset.prod_subset (Finset.filter_subset ..) ?_
    intro i hi hn
    rw [Ideal.one_eq_top, ← not_ne_iff, ← mem_support_iff_stalk_ne_top]
    exact hy i fun h ↦ hn (Finset.mem_filter.mpr ⟨hi,h⟩)
  exact he.symm.trans (Finset.prod_subtype (p := P) (F := ft) (Finset.univ.filter P)
    (fun i ↦ by simp) (fun i ↦ (E i).stalk y))

theorem adapted_vec [Fintype α] {t : α → Γ(X, ⊤)} {I : α → X.IdealSheafData} {q : Y ⟶ vec α}
    (hm : 0 < m) (ht : ∀ i, (I i).HasGenerator (t i)) (h : f.SNC I)
    (sq : IsPullback p q (homOfVector f t) (diagonal (fun _ ↦ m))) (y : Y) :
    Adapted f p y m ((∏ i, divisors q i).stalk y) := by
  classical
  let P := fun i ↦ p y ∈ (I i).support
  let z := fun i : Subtype P ↦ (homOfVector f t).rawMap (raw base i.val) (p y)
  let u := fun i : Subtype P ↦ q.rawMap (raw base i.val) y
  have hz (i : Subtype P) : (I i).stalk (p y) = Ideal.span {z i} := by
    rw [← ideal_of_section f t _ (ht i), stalk_comap_coordIdeal]
  obtain ⟨r, hr⟩ := ((h.sncAt _).coord_of_gens hz).exists_chart
  have hn (i) (hi : ¬ P i) : y ∉ (divisors q i).support := by
    rw [← support_pow (divisors q i) m hm.ne', ← multiplicity ht sq i, support_comap]
    exact hi
  have hu (i) (hi : ¬ P i) : IsUnit (raw base i (q y)) := by
    have hq : q y ∉ (coordIdeal base i).support := by
      have h₁ := hn i hi
      rw [divisors, support_comap] at h₁
      exact h₁
    rwa [mem_support_iff_stalk_ne_top, not_ne_iff, stalk_coordIdeal,
      Ideal.span_singleton_eq_top] at hq
  have hc := masked_chart P hm (homOfVector_over f t) sq hu hr
  refine ⟨Subtype P, inferInstance, _, z, u, r, hr, hc, ?_, ?_⟩
  · intro i
    unfold z u
    rw [← Scheme.Hom.rawMap_apply, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, sq.w,
      AffineSpace.rawMap_apply, Scheme.Hom.comp_appTop_apply, diagonal_coord, map_pow,
      map_pow, AffineSpace.rawMap_apply]
  · rw [product_on P _ hn, ← Ideal.prod_span_singleton]
    exact Finset.prod_congr rfl fun i _ ↦ stalk_comap_coordIdeal base i.val q y

lemma Adapted.of_open {U : X.Opens} (hy : p y ∈ U) {H : Y.IdealSheafData}
    (h : Adapted (U.ι ≫ f) (p ∣_ U) ⟨y,hy⟩ m ((H.comap (p ⁻¹ᵁ U).ι).stalk ⟨y,hy⟩)) :
    Adapted f p y m (H.stalk y) := by
  let V := p ⁻¹ᵁ U
  let v : V := ⟨y,hy⟩
  let x := (p ∣_ U) v
  have hb : Function.Bijective (U.ι.mapOs x) := ConcreteCategory.bijective_of_isIso (U.ι.stalkMap x)
  have hc : Function.Bijective (V.ι.mapOs v) := ConcreteCategory.bijective_of_isIso (V.ι.stalkMap v)
  have hw := (isPullback_morphismRestrict p U).w
  have ex : U.ι x = p y := congrArg (fun g : V.toScheme ⟶ X ↦ g v) hw
  have he (a : X.Raw) : V.ι.mapOs v (p.mapOs y (a (p y))) =
      (p ∣_ U).mapOs v (U.ι.mapOs x (a (U.ι x))) := by
    have hb' := congrArg (fun g : V.toScheme ⟶ X ↦ g.rawMap a v) hw.symm
    simp only [Scheme.Hom.comp_rawMap, RingHom.comp_apply] at hb'
    exact hb'
  obtain ⟨β, ft, k, z, u, r, h₁, h₂, h₃, h₄⟩ := h
  choose z' hz using fun i ↦ hb.surjective (z i)
  choose u' hu using fun i ↦ hc.surjective (u i)
  choose r' hr using fun i ↦ hb.surjective (r i)
  choose Z _ hZ using fun i ↦ X.exists_regAt (z' i)
  choose R _ hR using fun i ↦ X.exists_regAt (r' i)
  refine ⟨β, ft, k, fun i ↦ Z i (p y), u', fun i ↦ R i (p y), ?_, ?_, ?_, ?_⟩
  · rw [← ex]
    apply (Scheme.Hom.chart_iff_open U.ι x _).mpr
    convert h₁ using 1
    funext j; cases j with
    | inl i => exact (congrArg (U.ι.mapOs x) (hZ i)).trans (hz i)
    | inr i => exact (congrArg (U.ι.mapOs x) (hR i)).trans (hr i)
  · apply (Scheme.Hom.chart_iff_open V.ι v _).mpr
    rw [← Category.assoc, ← hw, Category.assoc]
    convert h₂ using 1
    funext j; cases j with
    | inl i => exact hu i
    | inr i => exact (he (R i)).trans (congrArg ((p ∣_ U).mapOs v)
        ((congrArg (U.ι.mapOs x) (hR i)).trans (hr i)))
  · intro i
    apply hc.injective
    rw [he, hZ, hz, map_pow, hu]; exact h₃ i
  · have hi : Ideal.map (V.ι.mapOs v) (H.stalk y) =
        Ideal.map (V.ι.mapOs v) (Ideal.span {∏ i, u' i}) := by
      rw [Ideal.map_span, Set.image_singleton, map_prod]
      simp_rw [hu]
      rw [stalk_comap] at h₄
      exact h₄
    simpa only [Ideal.comap_map_of_bijective _ hc] using! congrArg (Ideal.comap (V.ι.mapOs v)) hi

variable {a : X ⟶ PSpace α} {q : Y ⟶ PSpace α}

theorem adapted_standard [Fintype α] {i : α} (hm : 0 < m) (ha : ⊤ ≤ a ⁻¹ᵁ PSpace.chart i)
    (sq : IsPullback p q a (Fermat.power α m)) (h : f.SNC (hyperplane a)) (y : Y) :
    Adapted f p y m ((∏ j, hyperplane q j).stalk y) := by
  classical
  have hq := chart_preimage hm ha sq
  have he : divisors (homOfVector (p ≫ f) (ratios hq)) =
      fun j : {j : α // j ≠ i} ↦ hyperplane q j :=
    funext fun j ↦ ideal_of_section (p ≫ f) (ratios hq) j (ratio_generator hq j)
  have hc := adapted_vec hm (I := fun j : {j : α // j ≠ i} ↦ hyperplane a j.val) (ratio_generator ha)
      (h.restrict Subtype.val_injective) (chart_square f hm ha sq) y
  rw [he, stalk_prod] at hc
  rw [product_on (fun j ↦ j ≠ i) _ (y := y) (by
    intro j hj
    have e : j = i := not_not.mp hj
    subst j
    rw [mem_support_iff_stalk_ne_top, not_ne_iff, stalk_hyperplane, Ideal.span_singleton_eq_top]
    exact ((PSpace.hasCoords_pull_X q).mem_chart i y).mp (hq trivial))]
  exact hc

/-- The index `β` of `Adapted` only counts actual branches through the point.
Neither the existence of compatible charts nor a dimension formula is assumed. -/
theorem adapted_projective [Fintype α] (hm : 0 < m)
    (sq : IsPullback p q a (Fermat.power α m)) (h : f.SNC (hyperplane a)) (y : Y) :
    Adapted f p y m ((∏ j, hyperplane q j).stalk y) := by
  obtain ⟨i, hi⟩ := PSpace.exists_mem_chart (a (p y))
  let U := a ⁻¹ᵁ PSpace.chart i
  have sq' := isPullback_morphismRestrict p U
  have ha : ⊤ ≤ (U.ι ≫ a) ⁻¹ᵁ PSpace.chart i := fun z _ ↦ z.property
  have h₁ := h.precomp U.ι
  simp only [comap_hyperplane] at h₁
  apply Adapted.of_open (U := U) hi
  rw [comap_prod]
  simp only [comap_hyperplane]
  exact adapted_standard hm ha (sq'.paste_vert sq) h₁ _

#print axioms adapted_vec
#print axioms adapted_projective
end Q478.Power60.Ramify
