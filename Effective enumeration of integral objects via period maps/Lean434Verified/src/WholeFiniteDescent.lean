import PositiveSpreadFinite
import PositiveSpreadTarget
import GaloisMatchCover
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Descent of a whole finite étale surjection

First reflect the three properties on a *given* cartesian model. Then spread
out the cover itself over a number field extending the prescribed field of
definition of its base. Neither step restricts to an open or adds sheets. -/

open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Spread

namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 3500
set_option backward.isDefEq.respectTransparency false

universe u

/-- Finiteness alone descends: descend universal closedness of the map and
its diagonal, then use that every fibre is an image of a finite fibre. -/
theorem isFinite_descends_fpqc :
    MorphismProperty.DescendsAlong (@IsFinite.{u}) (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  constructor
  intro V' N' V N q' b a q sq ha hq'
  have hs : Surjective a := ha.1.1
  have ht : LocallyOfFiniteType q := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @LocallyOfFiniteType) sq ha inferInstance
  have hc : UniversallyClosed q := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @UniversallyClosed) sq ha inferInstance
  have hd : UniversallyClosed (pullback.diagonal q) := by
    apply (MorphismProperty.diagonal_iff (P := @UniversallyClosed)).mp
    refine MorphismProperty.of_isPullback_of_descendsAlong sq ha ?_
    exact MorphismProperty.diagonal_iff.mpr
      (inferInstanceAs (UniversallyClosed (pullback.diagonal q')))
  have hsep : IsSeparated q := ⟨IsClosedImmersion.of_isPreimmersion _
    (pullback.diagonal q).isClosedMap.isClosed_range⟩
  have hp : IsProper q := .mk
  have hf : LocallyQuasiFinite q := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro y
    obtain ⟨x, rfl⟩ := a.surjective y
    rw [← Set.image_singleton, ← Scheme.image_preimage_eq_of_isPullback sq]
    exact (q'.finite_preimage_singleton x).image b
  exact IsFinite.of_isProper_of_locallyQuasiFinite q

/-- For a model over `K` compared over any extension `L`, no separate
finiteness, étaleness or surjectivity assumption on the model is needed. -/
theorem finite_etale_surjective_iff_of_field {K L : Type u} [Field K] [Field L]
    {i : K →+* L} {V' N' V N : Scheme.{u}} {π : N ⟶ Sp K} {π' : N' ⟶ Sp L}
    {a : N' ⟶ N} {b : V' ⟶ V} {q : V ⟶ N} {q' : V' ⟶ N'}
    (sn : IsPullback a π' π (Sp.map i)) (sq : IsPullback b q' q a) :
    (IsFinite q' ∧ Etale q' ∧ Surjective q') ↔ (IsFinite q ∧ Etale q ∧ Surjective q) := by
  obtain ⟨hc, hs, hf⟩ := Bridge434.Cech.field_fpqc i
  have ha : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) a :=
    MorphismProperty.of_isPullback sn.flip ⟨⟨hs, hf⟩, hc⟩
  let := isFinite_descends_fpqc.{u}
  exact MorphismProperty.iff_of_isPullback (P := @IsFinite ⊓ (@Etale ⊓ @Surjective)) sq.flip ha

/-- Spread all three properties simultaneously, retaining the actual cartesian
comparison with the given cover (not just an abstract model of the source). -/
theorem spread_finite_etale_surjective {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (T : Tower (WithTop I)) [T.Good] {V : Scheme.{0}} (q : V ⟶ T.obj ⊤)
    [IsFinite q] [Etale q] [Surjective q] :
    ∀ᶠ i : I in atTop, ∃ (Vi : Scheme.{0}) (qi : Vi ⟶ T.obj ↑i) (b : V ⟶ Vi),
      IsPullback b q qi (T.map le_top) ∧ IsFinite qi ∧ Etale qi ∧ Surjective qi := by
  let W := @SFT.mk (T.obj ⊤) V q .mk
  have hfp : IsFP q := .mk
  filter_upwards [sft_descends T W hfp (@IsFinite ⊓ (@Etale ⊓ @Surjective))
    ⟨inferInstanceAs (IsFinite q), inferInstanceAs (Etale q), inferInstanceAs (Surjective q)⟩]
    with i hi
  obtain ⟨Y, hY, ⟨e⟩⟩ := hi
  let u := T.map (le_top (a := (i : WithTop I)))
  refine ⟨Y.X, Y.π, (SFT.Cart.ofIso e).hom ≫ (Y.cart u).hom, ?_, hY⟩
  simpa only [Category.id_comp] using (SFT.Cart.ofIso e).pb.paste_horiz (Y.cart u).pb

/-- Pull the base tower back to the whole of `N₀`; keep the specified
geometric fibre and its map `t` rather than replacing them up to isomorphism. -/
theorem spread_over_base {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {S : Tower (WithTop I)} [S.Good] {B : Scheme.{0}} {g : ∀ i, S.obj i ⟶ B}
    (hg : S.Natural (Tower.const (WithTop I) B) g)
    {N₀ N V : Scheme.{0}} {π : N₀ ⟶ B} [QuasiCompact π] [QuasiSeparated π]
    {t : N ⟶ N₀} {ρ : N ⟶ S.obj ⊤} (sn : IsPullback t ρ π (g ⊤))
    (q : V ⟶ N) [IsFinite q] [Etale q] [Surjective q] :
    ∀ᶠ i : I in atTop, ∃ (Ni : Scheme.{0}) (u : Ni ⟶ N₀) (ρi : Ni ⟶ S.obj ↑i) (a : N ⟶ Ni)
      (Vi : Scheme.{0}) (qi : Vi ⟶ Ni) (b : V ⟶ Vi),
      IsPullback u ρi π (g ↑i) ∧ IsPullback a ρ ρi (S.map le_top) ∧ a ≫ u = t ∧
      IsPullback b q qi a ∧ IsFinite qi ∧ Etale qi ∧ Surjective qi := by
  let hc := Tower.cartesian_const (I := WithTop I) π
  let T := Tower.pb hc.natural hg
  have hs := hc.pb_snd hg
  have : T.Good := hs.good_of_qcqs (fun _ => inferInstance) (fun _ => inferInstance)
  let e : N ≅ T.obj ⊤ := sn.isoPullback
  have hn : IsPullback e.hom ρ (pullback.snd π (g ⊤)) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [Category.comp_id]; exact sn.isoPullback_hom_snd⟩
  have hv : IsPullback (𝟙 V) q (q ≫ e.hom) e.hom := .of_horiz_isIso ⟨Category.id_comp _⟩
  filter_upwards [spread_finite_etale_surjective T (q ≫ e.hom)] with i hi
  obtain ⟨Vi, qi, b, sq, hqi⟩ := hi
  have h : (i : WithTop I) ≤ ⊤ := le_top
  refine ⟨_, pullback.fst π (g ↑i), pullback.snd π (g ↑i), e.hom ≫ T.map h, Vi, qi, b,
    .of_hasPullback _ _, ?_, ?_, ?_, hqi⟩
  · simpa only [Category.id_comp] using hn.paste_horiz (hs h)
  · have hf : T.map h ≫ pullback.fst π (g ↑i) = pullback.fst π (g ⊤) ≫ 𝟙 _ :=
      Tower.natural_pb_fst hc.natural hg h
    rw [Category.assoc, hf, Category.comp_id]
    exact sn.isoPullback_hom_fst
  · simpa only [Category.id_comp] using hv.paste_horiz sq

/- Index by *all* number fields above K, so that the result may later be
combined with other descent data by passing to a compositum. -/
structure FieldStage (K : IntermediateField ℚ ℂ) where
  field : IntermediateField ℚ ℂ
  nf : NumberField field
  le : K ≤ field

namespace FieldStage

attribute [local instance] nf

variable (K : IntermediateField ℚ ℂ)

instance : Preorder (FieldStage K) := Preorder.lift field

instance [NumberField K] : Nonempty (FieldStage K) := ⟨⟨K, inferInstance, le_rfl⟩⟩

instance : IsDirectedOrder (FieldStage K) where
  directed i j := by
    refine ⟨⟨i.field ⊔ j.field, inferInstance, i.le.trans le_sup_left⟩, ?_, ?_⟩
    · exact le_sup_left (a := i.field) (b := j.field)
    · exact le_sup_right (a := i.field) (b := j.field)

@[implicit_reducible] def rings : RingTower (WithTop (FieldStage K)) :=
  (RingTower.intermediateFieldsStages (field (K := K)) (fun _ _ h => h)).withTop
    (A := CommRingCat.of qbar)
    (fun i => CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar i.field)).toRingHom)
    (fun _ _ _ => by ext; rfl)

variable [NumberField K]

instance : (rings K).Good := by
  apply RingTower.good_withTop
  · intro (x : qbar)
    let i : FieldStage K := ⟨K ⊔ genField [x], inferInstance, le_sup_left⟩
    have hx : x.val ∈ i.field :=
      (show genField [x] ≤ i.field from le_sup_right) (mem_genField [x] (x := x) (by simp))
    exact ⟨i, (⟨x.val, hx⟩ : i.field), Subtype.ext rfl⟩
  · intro i a b e
    have eq : a = b := Subtype.ext (congrArg (fun x : qbar => x.val) e)
    exact ⟨i, le_rfl, by rw [eq]⟩

def base (i : WithTop (FieldStage K)) : (rings K).spec.obj i ⟶ Sp K :=
  WithTop.recTopCoe (Sp.map (IntermediateField.inclusion (nf_le_qbar K)).toRingHom)
    (fun j => Sp.map (IntermediateField.inclusion j.le).toRingHom) i

theorem natural : (rings K).spec.Natural (Tower.const _ (Sp K)) (base K) := by
  intro i j h
  change (rings K).spec.map h ≫ base K i = base K j ≫ 𝟙 _
  rw [Category.comp_id]
  induction i using WithTop.recTopCoe with
  | top => obtain rfl := WithTop.top_le_iff.mp h; rw [Tower.map_refl, Category.id_comp]
  | coe i =>
    induction j using WithTop.recTopCoe <;> exact (Sp.map_comp ..).symm

end FieldStage

/-- The whole geometric cover descends over a number field `L` containing `K`,
and over every further number field `F` (in particular, take `F = L`). Only
the base `N₀` needs to be given over `K`, and its structure map need only be
qcqs. The three cartesian squares retain the prescribed projection `t`.
No descent datum for the cover, open patch or action is assumed. -/
theorem descend_finite_etale_surjective {K : IntermediateField ℚ ℂ} [NumberField K]
    {N₀ N V : Scheme.{0}} {π : N₀ ⟶ Sp K} [QuasiCompact π] [QuasiSeparated π]
    {t : N ⟶ N₀} {ρ : N ⟶ Sp qbar}
    (sn : IsPullback t ρ π (Sp.map (IntermediateField.inclusion (nf_le_qbar K)).toRingHom))
    (q : V ⟶ N) [IsFinite q] [Etale q] [Surjective q] :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hLF : L ≤ F),
        ∃ (NF : Scheme.{0}) (u : NF ⟶ N₀) (ρF : NF ⟶ Sp F) (a : N ⟶ NF)
          (VF : Scheme.{0}) (qF : VF ⟶ NF) (b : V ⟶ VF),
          IsPullback u ρF π (Sp.map (IntermediateField.inclusion (h.trans hLF)).toRingHom) ∧
          IsPullback a ρ ρF (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) ∧
          a ≫ u = t ∧ IsPullback b q qF a ∧ IsFinite qF ∧ Etale qF ∧ Surjective qF := by
  obtain ⟨i, hi⟩ := eventually_atTop.mp (spread_over_base (FieldStage.natural K) sn q)
  refine ⟨i.field, i.nf, i.le, ?_⟩
  intro F hF hLF
  exact hi ⟨F, hF, i.le.trans hLF⟩ hLF

#print axioms isFinite_descends_fpqc
#print axioms finite_etale_surjective_iff_of_field
#print axioms spread_finite_etale_surjective
#print axioms spread_over_base
#print axioms FieldStage.natural
#print axioms descend_finite_etale_surjective
end
end Positive.Whole
