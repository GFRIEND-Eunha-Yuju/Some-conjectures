import Q473.Division.FiniteQuotientDef
import Q473.DepthBridge.GeometricDetection

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division
open ClosedField

variable {K : Type} [Field K] {A : AbelianVariety K} {Y : Over (Spec (.of K))}
  (j : Y ⟶ A.obj) [IsClosedImmersion j.left]

/-- Over an arbitrary ground field, membership in a closed subvariety
can be checked after pulling a reduced source back to a geometric point. -/
theorem lift_on_geometric_points {T : Over (Spec (.of K))}
    [LocallyOfFiniteType T.hom] [AlgebraicGeometry.IsReduced T.left] (u : A.sections T)
    (h : ∀ t : geometricSpec K ⟶ T, ∃ z : geometricSpec K ⟶ Y,
      ambient j z = A.restrict t u) : ∃ z : T ⟶ Y, ambient j z = u := by
  let v : T ⟶ A.obj := u
  let f := pullback.fst T.hom (geometricSpec K).hom
  let g : pullback T.hom (geometricSpec K).hom ⟶ Spec (.of (AlgebraicClosure K)) :=
    pullback.snd T.hom (geometricSpec K).hom
  have : LocallyOfFiniteType g :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd T.hom (geometricSpec K).hom))
  have : JacobsonSpace ↥(pullback T.hom (geometricSpec K).hom) :=
    LocallyOfFiniteType.jacobsonSpace g
  have hr : Set.range v.left ⊆ Set.range j.left := by
    rintro _ ⟨x,rfl⟩
    by_contra hx
    have hx' : x ∈ Set.range f := by
      unfold f
      rw [Scheme.Pullback.range_fst]
      exact ⟨IsLocalRing.closedPoint (AlgebraicClosure K), Subsingleton.elim _ _⟩
    obtain ⟨y,hy⟩ := hx'
    have hne : ((f ≫ v.left) ⁻¹' (Set.range j.left)ᶜ).Nonempty :=
      ⟨y, show v.left (f y) ∉ Set.range j.left by rw [hy]; exact hx⟩
    obtain ⟨w,hw,hc⟩ := nonempty_inter_closedPoints hne
      (j.left.isClosedMap.isClosed_range.isOpen_compl.preimage (f ≫ v.left).continuous).isLocallyClosed
    let p := pointOfClosedPoint g w hc
    have hp : p ≫ g = 𝟙 _ := pointOfClosedPoint_comp g w hc
    have ha : f ≫ T.hom = g ≫ (geometricSpec K).hom := pullback.condition
    let t : geometricSpec K ⟶ T := Over.homMk (p ≫ f) (by
      erw [Category.assoc, ha, ← Category.assoc, hp, Category.id_comp])
    obtain ⟨z,hz⟩ := h t
    have e : z.left ≫ j.left = (p ≫ f) ≫ v.left :=
      congrArg (fun a : geometricSpec K ⟶ A.obj => a.left) hz
    have hz' : v.left (f (p (IsLocalRing.closedPoint (AlgebraicClosure K)))) ∈ Set.range j.left :=
      ⟨_,congrArg (fun a : (geometricSpec K).left ⟶ A.obj.left =>
        a (IsLocalRing.closedPoint (AlgebraicClosure K))) e⟩
    rw [show p (IsLocalRing.closedPoint (AlgebraicClosure K)) = w from
      pointOfClosedPoint_apply g w hc _] at hz'
    exact hw hz'
  obtain ⟨w,hw⟩ := Q473.CountBridge.lift_through_closed j.left v.left hr
  have hb : w ≫ Y.hom = T.hom := by rw [← j.w, ← Category.assoc, hw, v.w]
  refine ⟨Over.homMk w hb, ?_⟩
  change (Over.homMk w hb ≫ j) = v
  ext1
  exact hw

theorem subgroupImmersion_of_points [Etale Y.hom] (W : AddSubgroup A.Points)
    (h : ∀ x : A.Points, x ∈ W ↔ ∃ z : geometricSpec K ⟶ Y, ambient j z = x) :
    SubgroupImmersion (A := A) j := by
  intro T
  constructor
  · let v : T ⟶ CMBasePoint K := Over.homMk T.hom (Category.comp_id _)
    have : LocallyOfFiniteType (CMBasePoint K).hom := by
      change LocallyOfFiniteType (𝟙 (Spec (.of K)))
      infer_instance
    have : AlgebraicGeometry.IsReduced (CMBasePoint K).left := by
      change AlgebraicGeometry.IsReduced (Spec (.of K))
      infer_instance
    obtain ⟨z,hz⟩ := lift_on_geometric_points j (0 : A.sections (CMBasePoint K))
      (fun t => (h _).mp (by rw [map_zero]; exact W.zero_mem))
    exact ⟨v ≫ z, by rw [ambient_natural, hz, map_zero]⟩
  · intro x y
    let P := Over.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
    let p : P ⟶ Y := Over.homMk (pullback.fst _ _) rfl
    let q : P ⟶ Y := Over.homMk (pullback.snd _ _) pullback.condition.symm
    have : Smooth P.hom := by
      change Smooth (pullback.fst Y.hom Y.hom ≫ Y.hom)
      infer_instance
    have : AlgebraicGeometry.IsReduced P.left := Q473.CountBridge.reduced_smooth_over_field P.hom
    obtain ⟨z,hz⟩ := lift_on_geometric_points j (ambient j p - ambient j q) (fun t => by
      apply (h _).mp
      rw [map_sub]
      exact W.sub_mem ((h _).mpr ⟨t ≫ p, ambient_natural j t p⟩)
        ((h _).mpr ⟨t ≫ q, ambient_natural j t q⟩))
    let v : T ⟶ P := Over.homMk (pullback.lift x.left y.left (x.w.trans y.w.symm))
      (by change _ ≫ pullback.fst Y.hom Y.hom ≫ Y.hom = _; rw [pullback.lift_fst_assoc, x.w])
    have hp : v ≫ p = x := by ext1; exact pullback.lift_fst _ _ _
    have hq : v ≫ q = y := by ext1; exact pullback.lift_snd _ _ _
    exact ⟨v ≫ z, by
      rw [ambient_natural, hz, map_sub, ← ambient_natural, ← ambient_natural, hp, hq]⟩

end Q473.Division
