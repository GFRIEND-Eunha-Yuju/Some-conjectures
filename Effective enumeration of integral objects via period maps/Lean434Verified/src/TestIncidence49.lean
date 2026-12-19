import OAI.NumberTheory.Transcendence.Geo.Blowup.Projection
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
import OAI.NumberTheory.Transcendence.Geo.Point.Density

/-!
# Domination of a closed projective graph by the blowup of the coordinate ideal

Only the coordinates on the given dense open are prescribed. On the blowup use
incidence, not a false assertion that the original functions still generate the
unit ideal. Schematic density of the lifted open then gives a closed-immersion lift.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace Positive.TheoremSix.Incidence49

variable {U X Y Z : Scheme.{0}} {σ : Type}

/-- An effective Cartier complement is schematically dense, even on a nonreduced
scheme. A germ of the kernel vanishes off the divisor; cancel the local equation. -/
theorem cartier_complement {K : Z.IdealSheafData} (hK : K.IsCartier) :
    IsSchemeTheoreticallyDominant (Scheme.Opens.ι (X := Z) K.support.compl) := by
  let V : Z.Opens := K.support.compl
  let e : V.toScheme ⟶ Z := V.ι
  have he : e.ker.comap e = ⊥ := (comap_eq_bot_iff ..).mpr le_rfl
  have off (y : V.toScheme) : e.ker.stalk (e y) = ⊥ := by
    have hy := congrArg (fun J : V.toScheme.IdealSheafData ↦ J.stalk y) he
    change (e.ker.comap e).stalk y = (⊥ : V.toScheme.IdealSheafData).stalk y at hy
    rwa [stalk_comap, stalk_bot,
      Ideal.map_eq_bot_iff_of_injective (e.bijective_mapOs y).injective] at hy
  change IsSchemeTheoreticallyDominant e
  constructor
  refine ext_stalk fun x ↦ ?_
  rw [stalk_bot, ← le_bot_iff]
  intro a ha
  obtain ⟨t, ht, rfl⟩ := Z.exists_regAt a
  obtain ⟨b, hb, eq⟩ := hK.exists_stalk x
  change t x = 0
  refine IdealSheafData.eq_zero_of_eventually (I := K) hb
    (by rw [eq]; exact Ideal.mem_span_singleton_self b) ht ?_
  filter_upwards [e.ker.eventually_mem_stalk ht ha] with y hy hnot
  rw [show e.ker.stalk y = ⊥ from off ⟨y, hnot⟩] at hy
  exact hy

/-- The pullback of `U` is schematically dense in the blowup. First restrict to
`V`, the complement of the exceptional Cartier divisor. There `q` is an open
immersion into the reduced base, so ordinary density suffices inside `V`. -/
theorem blowup_dense [AlgebraicGeometry.IsReduced X] {I : X.IdealSheafData} {q : Z ⟶ X}
    (h : I.IsBlowup q) {i : U ⟶ X} [IsOpenImmersion i] (hi : DenseRange i)
    {u : U ⟶ Z} (sq : IsPullback u (𝟙 U) q i) : IsSchemeTheoreticallyDominant u := by
  let O : X.Opens := I.support.compl
  let V := q ⁻¹ᵁ O
  have hV : IsSchemeTheoreticallyDominant V.ι := by
    have hd := cartier_complement h.isCartier
    rw [support_comap] at hd
    exact hd
  have := h.isIso_restrict O (fun _ hx ↦ hx)
  let f := V.ι ≫ q
  have : IsOpenImmersion f := by
    unfold f V
    rw [← morphismRestrict_ι]
    infer_instance
  have := isReduced_of_isOpenImmersion f
  let W := f ⁻¹ᵁ i.opensRange
  have : IsDominant W.ι := by
    constructor
    rw [DenseRange, W.range_ι]
    have hw : Dense (f ⁻¹' Set.range i) := Dense.preimage hi f.isOpenMap
    exact hw
  have := IsSchemeTheoreticallyDominant.of_isDominant W.ι
  have sub : Set.range (W.ι ≫ f) ⊆ Set.range i := by
    rintro _ ⟨w, rfl⟩
    exact w.property
  let g := IsOpenImmersion.lift i (W.ι ≫ f) sub
  have comm : (W.ι ≫ V.ι) ≫ q = g ≫ i := by
    rw [Category.assoc, IsOpenImmersion.lift_fac]
  let a := sq.lift (W.ι ≫ V.ι) g comm
  have : IsSchemeTheoreticallyDominant (a ≫ u) := by
    rw [show a ≫ u = W.ι ≫ V.ι from sq.lift_fst ..]
    infer_instance
  exact IsSchemeTheoreticallyDominant.of_comp a u

/-- The inverse over the open, the comparison morphism and its two triangles.
`j` is the projective coordinate of the closed immersion `prod.lift p j`. -/
structure Domination (i : U ⟶ X) (p : Y ⟶ X) (j : Y ⟶ PSpace σ) (a : U ⟶ Y)
    (I : X.IdealSheafData) (s : σ → X.Raw) where
  map : I.blowup ⟶ Y
  over : map ≫ p = I.π
  liftU : U ⟶ I.blowup
  sq : IsPullback liftU (𝟙 U) I.π i
  dense : IsSchemeTheoreticallyDominant liftU
  comm : liftU ≫ map = a
  incidence : PSpace.Incidence (map ≫ j) (fun k ↦ I.π.rawMap (s k))

/-- Construct the morphism itself. Even a section `a` over `i` suffices: no
assumption on `Y` off this open, or on the smoothness of the blowup, is used.
`HasCoords` includes the condition that the coordinates have no common zero. -/
def dominate [AlgebraicGeometry.IsReduced X] (i : U ⟶ X) [IsOpenImmersion i]
    (hi : DenseRange i) (p : Y ⟶ X) (j : Y ⟶ PSpace σ) [IsClosedImmersion (prod.lift p j)]
    (a : U ⟶ Y) (ha : a ≫ p = i) (s : σ → X.Raw) (hs : ∀ k x, X.RegAt x (s k))
    (I : X.IdealSheafData) (hI : ∀ x, I.stalk x = Ideal.span (Set.range fun k ↦ s k x))
    (hc : PSpace.HasCoords (a ≫ j) (fun k ↦ i.rawMap (s k))) : Domination i p j a I s := by
  have ht : I.comap i = ⊤ := by
    refine ext_stalk fun x ↦ ?_
    rw [stalk_comap_span hI, stalk_top]
    obtain ⟨k, hk⟩ := hc.exists_isUnit x
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k, rfl⟩) hk
  have hci : (I.comap i).IsCartier := by rw [ht]; exact isCartier_top
  let u := I.isBlowup_π.lift i hci
  have hu : u ≫ I.π = i := I.isBlowup_π.lift_fac ..
  have sq : IsPullback u (𝟙 U) I.π i :=
    I.isBlowup_π.isPullback (IsBlowup.id hci) (by rw [Category.id_comp, hu])
  have hd := blowup_dense I.isBlowup_π hi sq
  have ex := I.isBlowup_π.exists_incidence (L := 1) (s := s) (fun k x ↦ (hs k x).line) hI
  let g := ex.exists.choose
  have hg : PSpace.Incidence g (fun k ↦ I.π.rawMap (s k)) := ex.exists.choose_spec
  have eq : u ≫ g = a ≫ j := by
    have h := hg.comp u
    simp only [← RingHom.comp_apply, ← Hom.comp_rawMap, hu] at h
    exact (h.hasCoords hc.exists_isUnit).unique hc
  let G := prod.lift I.π g
  let J := prod.lift p j
  have agree : u ≫ G = a ≫ J := by
    apply prod.hom_ext
    · simp only [G, J, Category.assoc, prod.lift_fst, hu, ha]
    · simp only [G, J, Category.assoc, prod.lift_snd, eq]
  have le : J.ker ≤ G.ker := IsSchemeTheoreticallyDominant.ker_le u G a J agree
  let r := IsClosedImmersion.lift J G le
  have fac : r ≫ J = G := IsClosedImmersion.lift_fac ..
  have over : r ≫ p = I.π := by
    simpa only [J, G, Category.assoc, prod.lift_fst] using fac =≫ prod.fst
  have proj : r ≫ j = g := by
    simpa only [J, G, Category.assoc, prod.lift_snd] using fac =≫ prod.snd
  refine ⟨r, over, u, sq, hd, ?_, ?_⟩
  · rw [← cancel_mono J, Category.assoc, fac, agree]
  · rw [proj]
    exact hg

namespace Domination

variable {i : U ⟶ X} {p : Y ⟶ X} {j : Y ⟶ PSpace σ} {a : U ⟶ Y}
  {I : X.IdealSheafData} {s : σ → X.Raw} (D : Domination i p j a I s)

/-- If `p` is an isomorphism over `U`, so is the comparison over the copy of `U` in `Y`. -/
theorem isPullback (sq : IsPullback a (𝟙 U) p i) : IsPullback D.liftU (𝟙 U) D.map a := by
  refine IsPullback.of_bot ?_ ?_ sq
  · rw [Category.id_comp, D.over]
    exact D.sq
  · rw [Category.id_comp, D.comm]

/-- For a modification the common open is dense also in the target `Y`. -/
theorem isDominant (hd : DenseRange a) : IsDominant D.map := by
  have : IsDominant (D.liftU ≫ D.map) := by rw [D.comm]; exact ⟨hd⟩
  exact IsDominant.of_comp D.liftU D.map

end Domination

/-- The comparison and its triangles, with the isomorphism over `U` given by a pullback. -/
theorem exists_over [AlgebraicGeometry.IsReduced X] (i : U ⟶ X) [IsOpenImmersion i]
    (hi : DenseRange i) (p : Y ⟶ X) (j : Y ⟶ PSpace σ) [IsClosedImmersion (prod.lift p j)]
    (a : U ⟶ Y) (sq : IsPullback a (𝟙 U) p i) (s : σ → X.Raw) (hs : ∀ k x, X.RegAt x (s k))
    (I : X.IdealSheafData) (hI : ∀ x, I.stalk x = Ideal.span (Set.range fun k ↦ s k x))
    (hc : PSpace.HasCoords (a ≫ j) (fun k ↦ i.rawMap (s k))) :
    ∃ r : I.blowup ⟶ Y, r ≫ p = I.π ∧ ∃ u : U ⟶ I.blowup,
      IsPullback u (𝟙 U) I.π i ∧ u ≫ r = a ∧ IsPullback u (𝟙 U) r a := by
  let D := dominate i hi p j a (sq.w.trans (Category.id_comp i)) s hs I hI hc
  exact ⟨D.map, D.over, D.liftU, D.sq, D.comm, D.isPullback sq⟩

#check dominate
#check exists_over
#print axioms cartier_complement
#print axioms blowup_dense
#print axioms dominate
#print axioms Domination.isPullback
#print axioms Domination.isDominant
#print axioms exists_over

end Positive.TheoremSix.Incidence49
end
