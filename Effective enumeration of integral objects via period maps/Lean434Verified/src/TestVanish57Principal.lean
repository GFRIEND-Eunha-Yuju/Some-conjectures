import TestVanish57Wall
import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
import OAI.NumberTheory.Transcendence.Geo.Blowup.Construction

/-! Principalize on the given model and keep the *same* smooth open. The
last resolution need not be flat over the blowup. Its dense open suffices
to check the regularity of local generators of the total transform. -/
noncomputable section
namespace Q478.Vanish57
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56 Q478.TheoremSeven.Cone55
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000

variable {B U : Scheme.{0}}

/-- Resolve the lift of the original open to the blowup. Only the composite
is claimed to be surjective. No density claim on a singular intermediate
scheme and no absolute projectivity assumption are needed. -/
theorem principal (ρ : B ⟶ Sp ℂ) [IsQuasiProjective ρ]
    (i : U ⟶ B) [IsOpenImmersion i] (hi : DenseRange i) (hs : Smooth (i ≫ ρ))
    (I : B.IdealSheafData) (hu : I.comap i = ⊤) :
    ∃ (Z : Scheme.{0}) (q : Z ⟶ B) (j : U ⟶ Z),
      IsProjective q ∧ Birat q ∧ Surjective q ∧ IsOpenImmersion j ∧ DenseRange j ∧
      j ≫ q = i ∧ (I.comap q).IsCartier ∧
      ∃ (n : ℕ) (V : Fin n → Z.IdealSheafData), (q ≫ ρ).SNC V ∧
        (∀ k, IsIrreducible ((V k).support : Set Z)) ∧
        ∀ z : Z, z ∈ range j ↔ ∀ k, z ∉ (V k).support := by
  have := IsQuasiProjective.locallyOfFiniteType ρ
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have hc : (I.comap i).IsCartier := by rw [hu]; exact isCartier_top
  let k := I.isBlowup_π.lift i hc
  have ek : k ≫ I.π = i := I.isBlowup_π.lift_fac ..
  have sq : IsPullback k (𝟙 U) I.π i :=
    I.isBlowup_π.isPullback (IsBlowup.id hc) (by rw [Category.id_comp, ek])
  have : IsOpenImmersion k := MorphismProperty.of_isPullback sq.flip inferInstance
  have := I.isBlowup_π.isQuasiProjective_comp (fg I) ρ
  have := I.isBlowup_π.isProjective (fg I) ρ
  have hsk : Smooth (k ≫ I.π ≫ ρ) := by rw [← Category.assoc, ek]; exact hs
  let : Resolution := Resolution.assemblyStep
  obtain ⟨M, t, ht⟩ := Resolution.resolve k (I.π ≫ ρ) hsk
  have := ht.projective
  let q := t ≫ I.π
  have pr : IsProjective q := IsProjective.comp _ _
  have eq : M.j ≫ q = i := by rw [show q = t ≫ I.π from rfl, ← Category.assoc, ht.comm, ek]
  have : IsDominant M.j := ⟨M.dense⟩
  have bq : Birat q := ⟨_, M.j, inferInstance, inferInstance, by rw [eq]; infer_instance,
    by rw [eq]; exact ⟨hi⟩⟩
  have := IsProjective.isProper q
  refine ⟨M.Y, q, M.j, pr, bq, bq.surjective, M.openImm, M.dense, eq, ?_,
    M.n, M.V, ?_, M.irreducible, M.range⟩
  · have := Smooth.isReduced M.π
    have := LocallyOfFiniteType.isLocallyNoetherian M.π
    have := IsSchemeTheoreticallyDominant.of_isDominant M.j
    apply isCartier_of_comap M.j M.j.ker_eq_bot _ (fg _) _
    · rw [← Scheme.IdealSheafData.comap_comp, eq, hu]
      exact isCartier_top
    · intro z
      obtain ⟨b, _, e⟩ := I.isBlowup_π.isCartier.exists_stalk (t z)
      rw [show q = t ≫ I.π from rfl, Scheme.IdealSheafData.comap_comp, stalk_comap, e,
        Ideal.map_span, image_singleton]
      exact ⟨_, rfl⟩
  · rw [show q = t ≫ I.π from rfl, Category.assoc, ht.over]
    exact M.snc

/-- The ideal is the reduced closed point downstairs, not the radical of
its pullback upstairs. -/
abbrev pointIdeal {X : Scheme.{0}} (x : X) (hx : IsClosed ({x} : Set X)) :=
  Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨{x}, hx⟩

lemma away_point {X : Scheme.{0}} (x : X) (hx : IsClosed ({x} : Set X))
    (i : U ⟶ X) (hi : x ∉ range i) : (pointIdeal x hx).comap i = ⊤ := by
  refine ext_stalk fun u ↦ ?_
  have h : (pointIdeal x hx).stalk (i u) = ⊤ := by
    by_contra hn
    have hm := (mem_support_iff_stalk_ne_top _).mpr hn
    change i u ∈ ((pointIdeal x hx).support : Set X) at hm
    rw [pointIdeal, coe_support_vanishingIdeal] at hm
    exact hi ⟨u, hm⟩
  rw [stalk_comap, h, Ideal.map_top, stalk_top]

lemma over_point {X : Scheme.{0}} (x : X) (hx : IsClosed ({x} : Set X))
    (f : B ⟶ X) (z : B) : z ∈ ((pointIdeal x hx).comap f).support ↔ f z = x := by
  rw [support_comap]
  change f z ∈ ((pointIdeal x hx).support : Set X) ↔ _
  rw [pointIdeal, coe_support_vanishingIdeal]; rfl

#print axioms principal
#print axioms away_point
#print axioms over_point
end Q478.Vanish57
