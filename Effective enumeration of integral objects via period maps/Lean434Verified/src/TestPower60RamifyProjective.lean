import TestPower60RamifyChart
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-! Projective-coordinate version. On each standard chart we omit precisely
its invertible label, apply the affine theorem, restore the omitted label and
descend through the open immersion. No chosen trivialization is needed globally. -/
noncomputable section
namespace Q478.Power60.Ramify
open AlgebraicGeometry CategoryTheory Limits Scheme AffineSpace Scheme.IdealSheafData
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X Y : Scheme.{0}} {α : Type} {ι : Type*} {m : ℕ} {i : α}
    {a : X ⟶ PSpace α} {p : Y ⟶ X} {q : Y ⟶ PSpace α}
    {f : X ⟶ base} {D : ι → X.IdealSheafData}

/-- The ideal of the pulled-back homogeneous coordinate, not its `m`th power. -/
def hyperplane (a : X ⟶ PSpace α) (i : α) : X.IdealSheafData :=
  (exists_ideal_line ((PSpace.generates_pull_X a).reg i)).choose

lemma stalk_hyperplane (a : X ⟶ PSpace α) (i : α) (x : X) :
    (hyperplane a i).stalk x = Ideal.span {a.rawMap (PSpace.X i) x} :=
  (exists_ideal_line ((PSpace.generates_pull_X a).reg i)).choose_spec x

lemma stalk_coords {s : α → X.Raw} (hs : PSpace.HasCoords a s) (i : α) (x : X) :
    (hyperplane a i).stalk x = Ideal.span {s i x} := by
  rw [stalk_hyperplane, ← hs.unit_mul i, Pi.mul_apply,
    Ideal.span_singleton_mul_left_unit (Pi.isUnit_iff.mp hs.unit.isUnit x)]

lemma comap_hyperplane (a : X ⟶ PSpace α) (p : Y ⟶ X) (i : α) :
    (hyperplane a i).comap p = hyperplane (p ≫ a) i := by
  apply ext_stalk
  intro y
  rw [stalk_comap, stalk_hyperplane, Ideal.map_span, Set.image_singleton,
    stalk_hyperplane, Scheme.Hom.comp_rawMap, RingHom.comp_apply, p.rawMap_apply]

lemma projective_mult (sq : IsPullback p q a (Fermat.power α m)) (i : α) :
    (hyperplane a i).comap p = (hyperplane q i) ^ m := by
  rw [comap_hyperplane, sq.w]
  apply ext_stalk
  intro y
  rw [stalk_coords ((Fermat.coords α m).comp q), map_pow, Pi.pow_apply, stalk_pow,
    stalk_hyperplane, Ideal.span_singleton_pow]

lemma ratio_generator (ha : ⊤ ≤ a ⁻¹ᵁ PSpace.chart i) (j : {j : α // j ≠ i}) :
    (hyperplane a j).HasGenerator (ratios ha j) := by
  intro x
  have h := PSpace.hasCoords_pull_X a
  have hu := (h.mem_chart i x).mp (ha (show x ∈ (⊤ : X.Opens) from trivial))
  rw [stalk_hyperplane, ← h.mul_appLE_ratio i j ha x trivial,
    Ideal.span_singleton_mul_left_unit hu]
  rfl

private lemma restore [Finite (α ⊕ ι)] (ha : ⊤ ≤ a ⁻¹ᵁ PSpace.chart i)
    (h : f.SNC (Sum.elim (fun j : {j : α // j ≠ i} ↦ hyperplane a j) D)) :
    f.SNC (Sum.elim (hyperplane a) D) := by
  apply Scheme.Hom.snc_iff.mpr
  intro x
  let E := Sum.elim (hyperplane a) D
  let r : {j : α // j ≠ i} ⊕ ι → α ⊕ ι := Sum.map Subtype.val id
  have hw (j : Scheme.Hom.active x E) : ∃ k, r k = j.val := by
    rcases j with ⟨j|k, hj⟩
    · by_cases hij : j = i
      · subst j
        change x ∈ (hyperplane a i).support at hj
        rw [mem_support_iff_stalk_ne_top, stalk_hyperplane, Ne, Ideal.span_singleton_eq_top] at hj
        exact (hj (((PSpace.hasCoords_pull_X a).mem_chart i x).mp (ha trivial))).elim
      · exact ⟨Sum.inl ⟨j,hij⟩, rfl⟩
    · exact ⟨Sum.inr k, rfl⟩
  choose e he using hw
  have hi : Function.Injective e := fun j k hjk ↦ Subtype.ext
    ((he j).symm.trans ((congrArg r hjk).trans (he k)))
  apply (h.sncAt x).of_eventually_eq hi
  intro j
  apply Filter.Eventually.of_forall
  intro y
  rw [← he j]
  cases e j <;> rfl

theorem projective_chart [Finite α] (hm : 0 < m) (ha : ⊤ ≤ a ⁻¹ᵁ PSpace.chart i)
    (sq : IsPullback p q a (Fermat.power α m)) (h : f.SNC (Sum.elim (hyperplane a) D)) :
    (p ≫ f).SNC (Sum.elim (hyperplane q) (fun k ↦ (D k).comap p)) := by
  have := h.finite
  let r : {j : α // j ≠ i} ⊕ ι → α ⊕ ι := Sum.map Subtype.val id
  have hr : Function.Injective r := Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
  have h₁ := h.restrict hr
  have eq : Sum.elim (hyperplane a) D ∘ r =
      Sum.elim (fun j : {j : α // j ≠ i} ↦ hyperplane a j) D := by
    funext j; cases j <;> rfl
  rw [eq] at h₁
  have h₂ := (on_chart hm ha sq (I := fun j ↦ hyperplane a j) (ratio_generator ha) h₁).snc
  have hq := chart_preimage hm ha sq
  have eu : divisors (homOfVector (p ≫ f) (ratios hq)) =
      fun j : {j : α // j ≠ i} ↦ hyperplane q j :=
    funext fun j ↦ ideal_of_section (p ≫ f) (ratios hq) j (ratio_generator hq j)
  rw [eu] at h₂
  exact restore hq h₂

private lemma comap_family (p : Y ⟶ X) (a : X ⟶ PSpace α) (D : ι → X.IdealSheafData) :
    (fun k ↦ (Sum.elim (hyperplane a) D k).comap p) =
      Sum.elim (hyperplane (p ≫ a)) (fun k ↦ (D k).comap p) := by
  funext k
  cases k with
  | inl i => exact comap_hyperplane a p i
  | inr => rfl

/-- Projective power base change, with the entire homogeneous family and
arbitrary additional labels. The chosen standard open may depend on the point. -/
theorem projective_snc [Finite α] (hm : 0 < m) (sq : IsPullback p q a (Fermat.power α m))
    (h : f.SNC (Sum.elim (hyperplane a) D)) :
    (p ≫ f).SNC (Sum.elim (hyperplane q) (fun k ↦ (D k).comap p)) := by
  have := h.finite
  apply Scheme.Hom.snc_iff.mpr
  intro y
  obtain ⟨i, hi⟩ := PSpace.exists_mem_chart (a (p y))
  let U := a ⁻¹ᵁ PSpace.chart i
  have sq' := isPullback_morphismRestrict p U
  have h₁ := h.precomp U.ι
  rw [comap_family] at h₁
  have ha : ⊤ ≤ (U.ι ≫ a) ⁻¹ᵁ PSpace.chart i := fun z _ ↦ z.property
  have h₂ := projective_chart hm ha (sq'.paste_vert sq) h₁
  refine (Scheme.Hom.snc_iff_on (p ⁻¹ᵁ U)).mp ?_ y hi
  rw [comap_family, ← Category.assoc, ← sq'.w, Category.assoc]
  simpa only [← comap_comp, sq'.w] using h₂

/-- Direct interface for coordinates `s` with given zero ideals `I`. -/
theorem projective [Finite α] {s : α → X.Raw} {I : α → X.IdealSheafData}
    (hm : 0 < m) (hs : PSpace.HasCoords a s) (ht : ∀ i x, (I i).stalk x = Ideal.span {s i x})
    (h : f.SNC (Sum.elim I D)) (sq : IsPullback p q a (Fermat.power α m)) :
    (∀ i, (I i).comap p = (hyperplane q i) ^ m) ∧ Smooth (p ≫ f) ∧
    (p ≫ f).SNC (Sum.elim (hyperplane q) (fun k ↦ (D k).comap p)) := by
  have e : I = hyperplane a := funext fun i ↦ ext_stalk fun x ↦
    (ht i x).trans (stalk_coords hs i x).symm
  subst I
  have hq := projective_snc hm sq h
  exact ⟨projective_mult sq, hq.smooth, hq⟩

#print axioms projective_mult
#print axioms projective_chart
#print axioms projective_snc
#print axioms projective
end Q478.Power60.Ramify
