import WholeSpreadFixed
import WholeSpreadRange
import WholeSpreadDiagram
import WholeSpreadMaps
import PositiveSpreadProperties

/-! # Proposition 4.2: a parameter model for the entire patch

The node is the fixed algebraic model. Only the cover, open domain and
target are spread. In particular the specialized node will agree with
the original one, not just an independently chosen model of it. -/
open AlgebraicGeometry CategoryTheory Limits Filter Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Spread
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 9500000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S} {Z : SchFT qbar} {a : Z.X ⟶ D.U}

/-- The open is presented by `j`, rather than identified definitionally with
an actual open in each of a family of unrelated presentations. -/
def ParameterPatch (C : AtlasAction D a Z.π) (R : Z.X.Opens)
    {B : Scheme.{0}} (d : B ⟶ Sp qbar) {V X Y : SFT B}
    (q : V ⟶ Z.baseChange d) (j : X ⟶ V) (g : X ⟶ Y) : Prop :=
  ∃ E : AtlasAction D (q.hom ≫ (Z.cart d).hom ≫ a) (q.hom ≫ (Z.baseChange d).π),
    E.Equivariant (C.baseChange (Z.cart d).pb) q.hom ∧ WindowOperator E.act j.hom g.hom ∧
    (j.hom ≫ q.hom ≫ (Z.cart d).hom) ⁻¹ᵁ R = ⊤

variable [QuasiCompact D.t] [QuasiSeparated D.t] [LocallyOfFiniteType D.p]
  {b : Sp qbar ⟶ S} (ea : a ≫ D.p = Z.π ≫ b)
  (C : AtlasAction D a Z.π) (R : Z.X.Opens)

include ea in
/-- The full action and all three comparison conditions spread on one tail. -/
theorem eventually_parameter_patch {c : Finset ℂ}
    {X V Y : ∀ i : Scope c, SFT (parameterTower.obj i.idx)}
    {UX : Unif parameterTower X} {UV : Unif parameterTower V} {UY : Unif parameterTower Y}
    {q : ∀ i, V i ⟶ Z.baseChange (parameterMap i.idx)}
    {j : ∀ i, X i ⟶ V i} {g : ∀ i, X i ⟶ Y i}
    (hq : UV.Hom (parameterNode Z c) q) (hj : UX.Hom UV j) (hg : UX.Hom UY g)
    (h : ParameterPatch C R (parameterMap ⊤) (q ⊤) (j ⊤) (g ⊤)) :
    ∀ᶠ i in stages (Scope c), ParameterPatch C R (parameterMap i.idx) (q i) (j i) (g i) := by
  obtain ⟨E,he,ho,hr⟩ := h
  have ht : (parameterNode Z c).tower.Natural (Tower.const (Scope c) Z.X)
      (fun i ↦ (Z.cart (parameterMap i.idx)).hom) := by
    intro i k hik
    exact (parameter_projection Z hik).trans (Category.comp_id _).symm
  have hw := hj.cartesian.natural.comp (hq.cartesian.natural.comp ht)
  have hs (i : Scope c) : ((Z.cart (parameterMap i.idx)).hom ≫ a) ≫ D.p =
      (Z.baseChange (parameterMap i.idx)).π ≫ parameterMap i.idx ≫ b := by
    rw [Category.assoc,ea,← Category.assoc,(Z.cart _).pb.w,Category.assoc]
  have hp (i : Scope c) : LocallyOfFinitePresentation ((q i).hom ≫
      (Z.baseChange (parameterMap i.idx)).π) := by rw [(q i).over]; exact UV.lfp i
  have hjp (i : Scope c) : LocallyOfFinitePresentation (j i).hom :=
    (Unif.hom_fp i (j i) UX).toLocallyOfFinitePresentation
  have hπ (i : Scope c) : (g i).hom ≫ (Y i).π =
      (j i).hom ≫ (q i).hom ≫ (Z.baseChange (parameterMap i.idx)).π := by
    rw [(g i).over,(q i).over,(j i).over]
  have hspr := ActionSpread.eventually_diagram (node_natural (c := c) Z a)
    (parameterNode Z c).cartesian (fun i ↦ (Z.baseChange _).sft.toLocallyOfFiniteType)
    (s := fun i ↦ parameterMap i.idx ≫ b) hs
    (fun i ↦ C.baseChange (Z.cart (parameterMap i.idx)).pb)
    (ActionSpread.fixed_parameter_natural Z c C) hq.cartesian hp hj.cartesian hjp
    hg.cartesian.natural UY.cartesian (fun i ↦ (Y i).sft.toLocallyOfFiniteType) hπ E he ho
  filter_upwards [hspr,OpenSpread.eventually_preimage_eq_top hw R hr] with i hi hR
  obtain ⟨F,_,hF,hU⟩ := hi
  exact ⟨F,hF,hU,hR⟩

include ea in
/-- A single finitely generated integral parameter algebra. The comparison
for the third map is retained to detect dominance by constructibility. -/
theorem parameter_model {X V T : SchFT ℂ}
    (q : V ⟶ Z.baseChange (parameterMap ⊤)) (j : X ⟶ V) (g : X ⟶ T)
    [IsFinite q.hom] [Etale q.hom] [Surjective q.hom] [IsOpenImmersion j.hom]
    [Smooth T.π] [IsProjective T.π]
    (h : ParameterPatch C R (parameterMap ⊤) q j g) :
    ∃ (A : Subalgebra qbar ℂ) (_ : Algebra.FiniteType qbar A)
      (X' V' Y : SFT (Sp A)) (q' : V' ⟶ Z.baseChange (Sp.map (algebraMap qbar A)))
      (j' : X' ⟶ V') (g' : X' ⟶ Y)
      (x : SFT.Cart (Sp.map A.val.toRingHom) X X')
      (y : SFT.Cart (Sp.map A.val.toRingHom) T Y),
      x.Comm y g g' ∧ IsFinite q'.hom ∧ Etale q'.hom ∧ Surjective q'.hom ∧
      IsOpenImmersion j'.hom ∧ Smooth Y.π ∧ IsProjective Y.π ∧
      ParameterPatch C R (Sp.map (algebraMap qbar A)) q' j' g' := by
  obtain ⟨c,_,⟨X₀,⟨ux⟩⟩,⟨V₀,⟨uv⟩⟩,⟨Y₀,⟨uy⟩⟩⟩ :=
    ((spread_obj_from parameterTower X (sft_fp X) ⊥).and
      ((spread_obj_from parameterTower V (sft_fp V) ⊥).and
        (spread_obj_from parameterTower T (sft_fp T) ⊥))).exists
  obtain ⟨d,hd,Q,J,G,hq,hj,hg,eQ,eJ,eG,prop⟩ :=
    (spread_maps ux uv (parameterNode Z c) uy q j g).exists
  have htop : ParameterPatch C R (parameterMap ⊤) (Q ⊤) (J ⊤) (G ⊤) := by
    rw [eQ,eJ,eG]; exact h
  have hall := eventually_parameter_patch (c := d) ea C R hq hj hg htop
  have hst := ((uy.res hd).spread @Smooth (by exact inferInstanceAs (Smooth T.π))).and
    ((uy.res hd).spread @IsProjective (by exact inferInstanceAs (IsProjective T.π)))
  obtain ⟨e,he,hh⟩ := (hall.and hst).from_scope.exists
  let i : Scope d := Scope.of e he
  obtain ⟨hf,het,hs,hi⟩ := prop i
  obtain ⟨hP,hsY,hpY⟩ := hh ⊥
  have eg := hg.comm (le_top : i ≤ _)
  rw [eG] at eg
  exact ⟨Algebra.adjoin qbar (e : Set ℂ),RingTower.finiteType_fg qbar ℂ e,
    _,_,_,Q i,J i,G i,(ux.res hd).cart (le_top : i ≤ _),
    (uy.res hd).cart (le_top : i ≤ _),eg,hf,het,hs,hi,hsY,hpY,hP⟩

#print axioms parameter_model
#print axioms eventually_parameter_patch
end
end Positive.Whole
