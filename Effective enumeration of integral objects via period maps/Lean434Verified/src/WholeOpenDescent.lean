import WholeFiniteDescent

/-! # Descending a quasi-compact open of a specified geometric fibre

The open is spread on the pullback tower, then transported to the given
comparison squares. The equality is in the lattice of opens of the original
scheme, not just an isomorphism of the corresponding open subschemes. -/

open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Spread

namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 3500
set_option backward.isDefEq.respectTransparency false

universe u

/-- The stage works for every presentation of the base change. For the map
from the apex only compatibility with the two projections is needed. -/
theorem spread_open_over_base {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {S : Tower (WithTop I)} [S.Good] {B : Scheme.{u}} {g : ∀ i, S.obj i ⟶ B}
    (hg : S.Natural (Tower.const (WithTop I) B) g)
    {X₀ X : Scheme.{u}} {π : X₀ ⟶ B} [QuasiCompact π] [QuasiSeparated π]
    {t : X ⟶ X₀} {ρ : X ⟶ S.obj ⊤} (sn : IsPullback t ρ π (g ⊤))
    (U : X.Opens) (hU : IsCompact (U : Set X)) :
    ∀ᶠ i : I in atTop, ∀ {Xi : Scheme.{u}} {u : Xi ⟶ X₀} {ρi : Xi ⟶ S.obj ↑i} {a : X ⟶ Xi},
      IsPullback u ρi π (g ↑i) → a ≫ ρi = ρ ≫ S.map le_top → a ≫ u = t →
      ∃ Ui : Xi.Opens, IsCompact (Ui : Set Xi) ∧ a ⁻¹ᵁ Ui = U := by
  let hc := Tower.cartesian_const (I := WithTop I) π
  let T := Tower.pb hc.natural hg
  have hs := hc.pb_snd hg
  have : T.Good := hs.good_of_qcqs (fun _ => inferInstance) (fun _ => inferInstance)
  filter_upwards [tendsto_coe_stages.eventually (T.descends_open (sn.isoPullback.inv ⁻¹ᵁ U)
    (sn.isoPullback.inv.isCompact_preimage hU))] with i hi
  obtain ⟨V, hV, eV⟩ := hi
  intro Xi u ρi a si ha hu
  have h : (i : WithTop I) ≤ ⊤ := le_top
  have he : a ≫ si.isoPullback.hom = sn.isoPullback.hom ≫ T.map h := by
    apply pullback.hom_ext
    · have hf : T.map h ≫ pullback.fst π (g ↑i) = pullback.fst π (g ⊤) ≫ 𝟙 _ :=
        Tower.natural_pb_fst hc.natural hg h
      rw [Category.assoc, si.isoPullback_hom_fst, hu, Category.assoc, hf,
        Category.comp_id, sn.isoPullback_hom_fst]
    · have hr : T.map h ≫ pullback.snd π (g ↑i) = pullback.snd π (g ⊤) ≫ S.map h := (hs h).w
      rw [Category.assoc, si.isoPullback_hom_snd, ha, Category.assoc, hr,
        ← Category.assoc, sn.isoPullback_hom_snd]
  refine ⟨si.isoPullback.hom ⁻¹ᵁ V, si.isoPullback.hom.isCompact_preimage hV, ?_⟩
  rw [← Scheme.Hom.comp_preimage, he, Scheme.Hom.comp_preimage, eV,
    ← Scheme.Hom.comp_preimage, sn.isoPullback.hom_inv_id, Scheme.Hom.id_preimage]

variable {K : IntermediateField ℚ ℂ} [NumberField K]
    {X₀ X : Scheme.{0}} {π : X₀ ⟶ Sp K} [QuasiCompact π] [QuasiSeparated π]
    {t : X ⟶ X₀} {ρ : X ⟶ Sp qbar}

/-- Over every sufficiently large number field, descend `U` along any given
cartesian comparison compatible with the prescribed projection `t`. -/
theorem descend_qc_open
    (sn : IsPullback t ρ π (Sp.map (IntermediateField.inclusion (nf_le_qbar K)).toRingHom))
    (U : X.Opens) (hU : IsCompact (U : Set X)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hLF : L ≤ F)
        {XF : Scheme.{0}} {u : XF ⟶ X₀} {ρF : XF ⟶ Sp F} {a : X ⟶ XF},
        IsPullback u ρF π (Sp.map (IntermediateField.inclusion (h.trans hLF)).toRingHom) →
        IsPullback a ρ ρF (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) →
        a ≫ u = t → ∃ UF : XF.Opens, IsCompact (UF : Set XF) ∧ a ⁻¹ᵁ UF = U := by
  obtain ⟨i, hi⟩ := eventually_atTop.mp (spread_open_over_base (FieldStage.natural K) sn U hU)
  refine ⟨i.field, i.nf, i.le, ?_⟩
  intro F hF hLF XF u ρF a sf sa ha
  exact hi ⟨F, hF, i.le.trans hLF⟩ hLF sf sa.w ha

/-- If no intermediate model is fixed, produce the comparison squares too,
including the cartesian comparison of the open immersions. -/
theorem descend_qc_open_model
    (sn : IsPullback t ρ π (Sp.map (IntermediateField.inclusion (nf_le_qbar K)).toRingHom))
    (U : X.Opens) (hU : IsCompact (U : Set X)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hLF : L ≤ F),
        ∃ (XF : Scheme.{0}) (u : XF ⟶ X₀) (ρF : XF ⟶ Sp F) (a : X ⟶ XF) (UF : XF.Opens),
          IsPullback u ρF π (Sp.map (IntermediateField.inclusion (h.trans hLF)).toRingHom) ∧
          IsPullback a ρ ρF (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) ∧
          a ≫ u = t ∧ IsCompact (UF : Set XF) ∧ a ⁻¹ᵁ UF = U ∧
          ∃ b : (U : Scheme) ⟶ (UF : Scheme), IsPullback b U.ι UF.ι a := by
  obtain ⟨L, hL, h, hd⟩ := descend_qc_open sn U hU
  refine ⟨L, hL, h, ?_⟩
  intro F hF hLF
  let r := (IntermediateField.inclusion (h.trans hLF)).toRingHom
  let s := (IntermediateField.inclusion (nf_le_qbar F)).toRingHom
  have sf := IsPullback.of_hasPullback π (Sp.map r)
  have st : IsPullback t ρ π (Sp.map s ≫ Sp.map r) := by
    rw [← Sp.map_comp]
    exact sn
  have sa := st.of_right' sf
  have ha := sf.lift_fst t (ρ ≫ Sp.map s) (by rw [Category.assoc, st.w])
  obtain ⟨UF, hUF, e⟩ := hd F hLF sf sa ha
  refine ⟨_, _, _, _, UF, sf, sa, ha, hUF, e, ?_⟩
  rw [← e]
  exact ⟨_, isPullback_morphismRestrict _ _⟩

#print axioms spread_open_over_base
#print axioms descend_qc_open
#print axioms descend_qc_open_model
end
end Positive.Whole
