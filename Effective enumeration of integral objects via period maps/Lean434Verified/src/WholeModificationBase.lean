import WholeActionBase
import WholeCoverSaturation
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # Base change of the modification in `AtlasCertificate`

Both cartesian squares are supplied by the caller. The coordinates still land
in the same absolute projective space, and the open is the actual inverse
image. No choice of a new projective embedding or isomorphism locus is made.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Whole

variable {S Z ZF N NF : Scheme.{0}} {D : Atlas S} {u : ZF ⟶ Z} {v : NF ⟶ N}
  {p : N ⟶ Z} {pF : NF ⟶ ZF} {O : Z.Opens}

/-- The right factor of the product is unchanged by base change on the left. -/
theorem modification_closed_baseChange {Y : Scheme.{0}} {c : N ⟶ Y}
    (sn : IsPullback v pF p u) (hc : IsClosedImmersion (prod.lift p c)) :
    IsClosedImmersion (prod.lift pF (v ≫ c)) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_prodLift_of_isPullback sn c) hc

/-- Restricting the specified square over `O` gives a pullback of `p ∣_ O`. -/
theorem modification_isIso_baseChange (sn : IsPullback v pF p u) (hi : IsIso (p ∣_ O)) :
    IsIso (pF ∣_ (u ⁻¹ᵁ O)) := by
  have outer := (isPullback_morphismRestrict pF (u ⁻¹ᵁ O)).paste_vert sn.flip
  rw [← morphismRestrict_ι u O] at outer
  exact (outer.of_bot' (isPullback_morphismRestrict p O)).isIso_fst_of_isIso

variable {B BF : Scheme.{0}} {α : Z ⟶ D.U} {αF : ZF ⟶ D.U} {zF : ZF ⟶ BF}

namespace AtlasAction.Equivariant

variable {t : BF ⟶ B} {z : Z ⟶ B} {β : N ⟶ D.U} {βF : NF ⟶ D.U}
  {A₀ : AtlasAction D α z} {A₀F : AtlasAction D αF zF}
  {A₁ : AtlasAction D β (p ≫ z)} {A₁F : AtlasAction D βF (pF ≫ zF)}

/-- For any two compatible actions the specified `pF` is equivariant. Only
commutativity, not cartesianness, is needed for the square over `p`. -/
theorem baseChange_of_commSq (hp : A₁.Equivariant A₀ p) (sz : IsPullback u zF z t)
    (w : v ≫ p = pF ≫ u) (hu : (A₀F.compBase t).Equivariant A₀ u)
    (hv : (A₁F.compBase t).Equivariant A₁ v) : A₁F.Equivariant A₀F pF := by
  have ha := hu.anchor
  subst αF
  rw [A₀.baseChange_unique sz A₀F hu]
  intro P r x y h
  apply (A₀.carries_baseChange_iff sz).mpr
  constructor
  · simpa only [Category.assoc, w] using hp (hv h)
  · simpa only [Category.assoc] using (A₁F.ends h).2.2

/-- Construct the action with the precise anchor used in the certificate.
Equivariance already supplies both anchor equalities. -/
theorem existsUnique_baseChange_map (hp : A₁.Equivariant A₀ p) (sz : IsPullback u zF z t)
    (sn : IsPullback v pF p u) (hu : (A₀F.compBase t).Equivariant A₀ u) :
    ∃! C : AtlasAction D (pF ≫ αF) (pF ≫ zF),
      (C.compBase t).Equivariant A₁ v ∧ C.Equivariant A₀F pF := by
  have ha : v ≫ β = pF ≫ αF := by
    rw [← hp.anchor, ← Category.assoc, sn.w, Category.assoc, hu.anchor]
  have ex : ∃! C : AtlasAction D (pF ≫ αF) (pF ≫ zF), (C.compBase t).Equivariant A₁ v := by
    rw [← ha]
    exact A₁.existsUnique_baseChange (sn.paste_vert sz)
  obtain ⟨C, hv, huniq⟩ := ex
  exact ⟨C, ⟨hv, hp.baseChange_of_commSq sz sn.w hu hv⟩, fun E hE => huniq E hE.1⟩

end AtlasAction.Equivariant

variable {K : Type} [Field K] {t : BF ⟶ Sp K} {z : Z ⟶ Sp K}
  {A₀ : AtlasAction D α z} {A₀F : AtlasAction D αF zF}
  {m : ℕ} {c : N ⟶ PSpace (Fin m)} {A₁ : AtlasAction D (p ≫ α) (p ≫ z)}

/-- Every morphism to the spectrum of a field is universally open. In
particular the field extension need not be finite, nor `Z` Noetherian. -/
theorem modification_dense_baseChange (sz : IsPullback u zF z t) (hd : Dense (O : Set Z)) :
    Dense (u ⁻¹ᵁ O : Set ZF) := by
  have : UniversallyOpen u :=
    MorphismProperty.of_isPullback (P := @UniversallyOpen) sz.flip inferInstance
  exact hd.preimage u.isOpenMap

/-- The modification part of `AtlasCertificate` on the given `ZF` and `NF`.
Use `t := Sp.map i` for a field extension. The original proof of `0 < m`
can be reused verbatim since neither `m` nor the coordinate indices change. -/
theorem modification_baseChange (sz : IsPullback u zF z t) (sn : IsPullback v pF p u)
    (hc : IsClosedImmersion (prod.lift p c)) (hp : A₁.Equivariant A₀ p)
    (hO : A₀.Saturated O) (hd : Dense (O : Set Z)) (hi : IsIso (p ∣_ O))
    (hu : (A₀F.compBase t).Equivariant A₀ u) :
    IsClosedImmersion (prod.lift pF (v ≫ c)) ∧ A₀F.Saturated (u ⁻¹ᵁ O) ∧
      Dense (u ⁻¹ᵁ O : Set ZF) ∧ IsIso (pF ∣_ (u ⁻¹ᵁ O)) ∧
      ∃! A₁F : AtlasAction D (pF ≫ αF) (pF ≫ zF),
        (A₁F.compBase t).Equivariant A₁ v ∧ A₁F.Equivariant A₀F pF :=
  ⟨modification_closed_baseChange sn hc, hu.saturated_preimage hO,
    modification_dense_baseChange sz hd, modification_isIso_baseChange sn hi,
    hp.existsUnique_baseChange_map sz sn hu⟩

/-- If both actions upstairs have already been chosen, use them directly.
The anchor on `NF` need not be definitionally equal to `pF ≫ αF`. -/
theorem modification_baseChange_of_equivariant {βF : NF ⟶ D.U}
    {A₁F : AtlasAction D βF (pF ≫ zF)} (sz : IsPullback u zF z t) (sn : IsPullback v pF p u)
    (hc : IsClosedImmersion (prod.lift p c)) (hp : A₁.Equivariant A₀ p)
    (hO : A₀.Saturated O) (hd : Dense (O : Set Z)) (hi : IsIso (p ∣_ O))
    (hu : (A₀F.compBase t).Equivariant A₀ u) (hv : (A₁F.compBase t).Equivariant A₁ v) :
    IsClosedImmersion (prod.lift pF (v ≫ c)) ∧ A₁F.Equivariant A₀F pF ∧
      A₀F.Saturated (u ⁻¹ᵁ O) ∧ Dense (u ⁻¹ᵁ O : Set ZF) ∧ IsIso (pF ∣_ (u ⁻¹ᵁ O)) := by
  obtain ⟨hcF, hsF, hdF, hiF, _⟩ := modification_baseChange sz sn hc hp hO hd hi hu
  exact ⟨hcF, hp.baseChange_of_commSq sz sn.w hu hv, hsF, hdF, hiF⟩

#print axioms modification_closed_baseChange
#print axioms modification_isIso_baseChange
#print axioms AtlasAction.Equivariant.baseChange_of_commSq
#print axioms AtlasAction.Equivariant.existsUnique_baseChange_map
#print axioms modification_dense_baseChange
#print axioms modification_baseChange
#print axioms modification_baseChange_of_equivariant

end Positive.Whole
