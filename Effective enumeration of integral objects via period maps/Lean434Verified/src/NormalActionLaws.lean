import ChartStep

/-! # Backwards action on the relative normalization in `ChartStep`

Separatedness gives uniqueness on a reduced test scheme once a common map
lands in the isomorphism locus on a dense open.  The relevant test schemes
for the action laws come with étale maps to the normalization.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace Positive.Active
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

section Dense
variable {X Y Z W : Scheme.{0}}

/-- Uniqueness over a separated map which is a monomorphism above `U`.
Only the inverse image of `U` on the test scheme needs to be dense. -/
theorem ext_on_dense_open (q : Y ⟶ W) [IsSeparated q] (U : W.Opens)
    [Mono (pullback.snd q U.ι)] [AlgebraicGeometry.IsReduced X] {f g : X ⟶ Y}
    (he : f ≫ q = g ≫ q) (hd : Dense ((f ≫ q) ⁻¹' (U : Set W))) : f = g := by
  let I := (f ≫ q) ⁻¹ᵁ U
  have : IsDominant I.ι := by
    constructor
    unfold DenseRange
    rw [I.range_ι]
    exact hd
  apply ext_of_isDominant_of_isSeparated q he I.ι
  let v := IsOpenImmersion.lift U.ι (I.ι ≫ f ≫ q) (by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    exact x.property)
  have hv : v ≫ U.ι = I.ι ≫ f ≫ q := IsOpenImmersion.lift_fac ..
  have hf : (I.ι ≫ f) ≫ q = v ≫ U.ι := by rw [Category.assoc, hv]
  have hg : (I.ι ≫ g) ≫ q = v ≫ U.ι := by rw [Category.assoc, hv, he]
  have eq : pullback.lift (I.ι ≫ f) v hf = pullback.lift (I.ι ≫ g) v hg := by
    apply (cancel_mono (pullback.snd q U.ι)).mp
    simp only [pullback.lift_snd]
  simpa only [pullback.lift_fst] using congrArg (fun u ↦ u ≫ pullback.fst q U.ι) eq

variable (U : W.Opens) [QuasiCompact U.ι]
local notation "N" => U.ι.normalization
local notation "q" => U.ι.fromNormalization

/-- Equality after normalization projection suffices when its common map
meets the open densely, even for a reducible test scheme. -/
theorem norm_ext_on_dense [AlgebraicGeometry.IsReduced X] {f g : X ⟶ N}
    (he : f ≫ q = g ≫ q) (hd : Dense ((f ≫ q) ⁻¹' (U : Set W))) : f = g := by
  have := norm_open U.ι
  exact ext_on_dense_open q U he hd

/-- The original open has dense inverse image in its own relative normalization. -/
theorem norm_dense : Dense (q ⁻¹' (U : Set W)) := by
  apply U.ι.toNormalization.denseRange.mono
  rintro _ ⟨x, rfl⟩
  change q (U.ι.toNormalization x) ∈ (U : Set W)
  rw [← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
  exact x.property

/-- Étale precomposition preserves the density test and reducedness. The
other map `g` need not be étale or factor through the same projection. -/
theorem norm_ext_precomp_etale [AlgebraicGeometry.IsReduced X] (t : Z ⟶ X) [Etale t]
    {f : X ⟶ N} {g : Z ⟶ N} (hd : Dense ((f ≫ q) ⁻¹' (U : Set W)))
    (he : (t ≫ f) ≫ q = g ≫ q) : t ≫ f = g := by
  have := Smooth.isReduced t
  exact norm_ext_on_dense U he (hd.preimage t.isOpenMap)

/-- In particular it suffices that one comparison map be étale. -/
theorem norm_ext_etale [AlgebraicGeometry.IsReduced N] {f g : X ⟶ N} [Etale f]
    (he : f ≫ q = g ≫ q) : f = g := by
  have := Smooth.isReduced f
  exact norm_ext_on_dense U he ((norm_dense U).preimage f.isOpenMap)

end Dense

namespace NormAction

section Maps
variable {S Y : Scheme.{0}} (D : Atlas S) (n : Y ⟶ D.U)
local notation "F" => pullback.fst D.t n
local notation "T" => pullback.snd D.t n

/-- The identity arrow over an object of `Y`. -/
def unit : Y ⟶ pullback D.t n :=
  pullback.lift (n ≫ D.unit) (𝟙 _) (by rw [Category.assoc, D.unit_t, Category.comp_id,
    Category.id_comp])

variable (h : pullback D.t n ⟶ Y)

/-- The inverse arrow has the old source as its new target. -/
def reverse (hs : h ≫ n = F ≫ D.s) : pullback D.t n ⟶ pullback D.t n :=
  pullback.lift (F ≫ D.inv) h (by rw [Category.assoc, D.inv_t, hs])

local notation "L" => pullback.fst T h
local notation "R" => pullback.snd T h

/-- The first arrow's target equals the second arrow's source.
The composite is lifted using the second arrow's target. -/
def multiply (hs : h ≫ n = F ≫ D.s) : pullback T h ⟶ pullback D.t n :=
  pullback.lift (D.join (L ≫ F) (R ≫ F) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc, hs, Category.assoc])) (R ≫ T) (by
        rw [D.join_t, Category.assoc, pullback.condition, Category.assoc])

end Maps
end NormAction

section Laws
variable {X W B A S : Scheme.{0}} (U : W.Opens) [QuasiCompact U.ι]
local notation "N" => U.ι.normalization
local notation "q" => U.ι.fromNormalization
variable [hred : AlgebraicGeometry.IsReduced U.ι.normalization] (π : W ⟶ B)
include hred

/-- Test equality on the two coordinates of a monic graph, with only the
first comparison map required to be étale. -/
theorem norm_ext_coords (a : W ⟶ A) [Mono (prod.lift π a)] {f g : X ⟶ N} [Etale f]
    (hp : f ≫ q ≫ π = g ≫ q ≫ π) (ha : f ≫ q ≫ a = g ≫ q ≫ a) : f = g := by
  apply norm_ext_etale U
  apply (cancel_mono (prod.lift π a)).mp
  apply prod.hom_ext
  · simp only [Category.assoc, prod.lift_fst, hp]
  · simp only [Category.assoc, prod.lift_snd, ha]

variable (D : Atlas S) (a : W ⟶ D.U) [Mono (prod.lift π a)]
local notation "n" => q ≫ a
local notation "F" => pullback.fst D.t n
local notation "T" => pullback.snd D.t n
variable (h : pullback D.t (U.ι.fromNormalization ≫ a) ⟶ U.ι.normalization)
    (hπ : h ≫ U.ι.fromNormalization ≫ π =
      pullback.snd D.t (U.ι.fromNormalization ≫ a) ≫ U.ι.fromNormalization ≫ π)
    (hs : h ≫ U.ι.fromNormalization ≫ a = pullback.fst D.t (U.ι.fromNormalization ≫ a) ≫ D.s)
include hπ hs

/-- Backwards transport along the unit fixes the object. -/
theorem norm_action_unit : NormAction.unit D n ≫ h = 𝟙 N := by
  symm
  apply norm_ext_coords U π a
  · simp only [NormAction.unit, Category.assoc, hπ, pullback.lift_snd_assoc]
  · simp only [NormAction.unit, Category.assoc, hs, pullback.lift_fst_assoc,
      D.unit_s, Category.comp_id, Category.id_comp]

/-- Backwards transport along the inverse recovers the previous target.
Here it is `T`, the base change of `D.t`, that supplies étaleness. -/
theorem norm_action_inverse : NormAction.reverse D n h hs ≫ h = T := by
  have := D.targetEtale
  symm
  apply norm_ext_coords U π a
  · simp only [NormAction.reverse, Category.assoc, hπ, pullback.lift_snd_assoc]
  · simp only [NormAction.reverse, Category.assoc, hs, pullback.lift_fst_assoc,
      D.inv_s, pullback.condition]

/-- The source square is Cartesian.  The inverse comparison keeps the
underlying arrow and transports along its inverse.  Both triangle identities
are tested on the étale target projections.  In particular no involutivity
law for the atlas inverse is needed. -/
theorem norm_action_isPullback : IsPullback F h D.s n := by
  have := D.sourceEtale
  let G := pullback.fst D.s n
  let V := pullback.snd D.s n
  let b := pullback.lift (G ≫ D.inv) V (show (G ≫ D.inv) ≫ D.t = V ≫ n by
    rw [Category.assoc, D.inv_t, pullback.condition])
  have hb : (b ≫ h) ≫ n = G ≫ D.t := by
    rw [Category.assoc, hs]
    simp only [b, pullback.lift_fst_assoc, Category.assoc, D.inv_s]
  let u := pullback.lift F h (show F ≫ D.s = h ≫ n from hs.symm)
  let v := pullback.lift G (b ≫ h) hb.symm
  have hu : u ≫ b = NormAction.reverse D n h hs := by
    apply pullback.hom_ext
    · simp only [u, b, G, NormAction.reverse, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
    · simp only [u, b, V, NormAction.reverse, Category.assoc, pullback.lift_snd]
  have hv : v ≫ h = V := by
    symm
    apply norm_ext_coords U π a
    · simp only [v, b, Category.assoc, hπ, pullback.lift_snd_assoc]
    · rw [Category.assoc, hs]
      simp only [v, G, V, pullback.lift_fst_assoc, pullback.condition]
  have huv : u ≫ v = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [u, v, G, Category.assoc, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hu, Category.id_comp]
      exact norm_action_inverse U π D a h hπ hs
  have hvu : v ≫ u = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [u, v, G, Category.assoc, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, hv, Category.id_comp]
  exact IsPullback.of_iso_pullback ⟨hs.symm⟩ ⟨u, v, huv, hvu⟩
    (pullback.lift_fst ..) (pullback.lift_snd ..)

/-- The étaleness requested in `ChartStep` follows from the two equations. -/
theorem norm_action_etale : Etale h :=
  MorphismProperty.of_isPullback (P := @Etale) (norm_action_isPullback U π D a h hπ hs)
    D.sourceEtale

/-- Transport along a composite agrees with the two successive transports.
The first projection of the composable-pair scheme is a base change of `h`. -/
theorem norm_action_comp :
    NormAction.multiply D n h hs ≫ h = pullback.fst T h ≫ h := by
  have := norm_action_etale U π D a h hπ hs
  symm
  apply norm_ext_coords U π a
  · simp only [NormAction.multiply, Category.assoc, hπ, pullback.lift_snd_assoc]
    rw [pullback.condition_assoc, hπ]
  · simp only [NormAction.multiply, Category.assoc, hs, pullback.lift_fst_assoc,
      D.join_s]

/-- Any two lifts of the same two coordinates agree, with no étaleness
hypothesis on either one. -/
theorem norm_action_unique (k : pullback D.t n ⟶ N)
    (kπ : k ≫ q ≫ π = T ≫ q ≫ π) (ks : k ≫ q ≫ a = F ≫ D.s) : h = k := by
  have := norm_action_etale U π D a h hπ hs
  exact norm_ext_coords U π a (hπ.trans kπ.symm) (hs.trans ks.symm)

end Laws

/-- Supply the last premise of `ChartStep` directly from `HasAction` on the
normalization. Reducedness and the monic graph follow from the earlier
premises of `ChartStep`, without a finiteness assumption on the projection. -/
theorem norm_action_of_hasAction {W B S : Scheme.{0}} (U : W.Opens) [QuasiCompact U.ι]
    [AlgebraicGeometry.IsReduced W] (π : W ⟶ B) (D : Atlas S) (a : W ⟶ D.U)
    [Mono (prod.lift π a)]
    (ha : HasAction D (U.ι.fromNormalization ≫ a) (U.ι.fromNormalization ≫ π)) :
    ∃ h : pullback D.t (U.ι.fromNormalization ≫ a) ⟶ U.ι.normalization, Etale h ∧
      h ≫ U.ι.fromNormalization ≫ π =
        pullback.snd D.t (U.ι.fromNormalization ≫ a) ≫ U.ι.fromNormalization ≫ π ∧
      h ≫ U.ι.fromNormalization ≫ a = pullback.fst D.t (U.ι.fromNormalization ≫ a) ≫ D.s := by
  obtain ⟨h, hπ, hs⟩ := ha
  exact ⟨h, norm_action_etale U π D a h hπ hs, hπ, hs⟩

#print axioms norm_ext_on_dense
#print axioms norm_ext_precomp_etale
#print axioms norm_action_unit
#print axioms norm_action_inverse
#print axioms norm_action_isPullback
#print axioms norm_action_etale
#print axioms norm_action_comp
#print axioms norm_action_unique
#print axioms norm_action_of_hasAction

end
end Positive.Active
