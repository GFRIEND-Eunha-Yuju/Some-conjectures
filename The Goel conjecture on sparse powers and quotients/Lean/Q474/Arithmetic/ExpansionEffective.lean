import Q474.Arithmetic.ExpansionBound
import Q474.Arithmetic.GuardSingle
import Q474.Arithmetic.LaurentRows

namespace Q474.Arithmetic
open Q474.Geometry Q474.Counter Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open scoped NumberField Classical
noncomputable section

set_option maxHeartbeats 3300000 in
theorem effective_expansion_product (hgraph : EffectivePatchGraph) :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : ι → K)
        (n : ℕ) (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ)) (d : Fin n → ℕ)
        (c : K) (x : AddMonoidAlgebra K (Option ι → ℤ)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (hg : ∀ j, g j ≠ 0)
        (_ : ∀ b : ι → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ b i) ^ m))
        (_ : ∀ i, Prime (p i)) (_ : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
        (b : Option ι → ℤ) (_ : c ≠ 0)
        (_ : x = AddMonoidAlgebra.single b c * ∏ i, p i ^ d i),
      FIND B : ℕ, TorusExpansionCut g hg x B) := by
  unfold EffectivePatchGraph at hgraph
  eff_intro' ι K a rel g n p d c x hgen ha hr hg hind hp hd b hc hx
  have hp' := fun i => (hp i).ne_zero
  eff_obtain w hw := effective_expansion_data ι K a rel g n p c hgen ha hr hp'
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  let s := expansionScale (expansionMultiplicity d) rel.length
  have hs : 0 < s := expansion_scale_pos hgen hr d
  eff_have : getE s
  · unfold s expansionScale expansionMultiplicity
    eff
  have hpos (l : ℕ) : 0 < errorDen s l w.2.1 := by unfold errorDen; positivity
  eff_obtain t ht := hgraph ι K a rel g n p (fun l => errorDen s l w.2.1)
    hgen ha hr hg hind hp hd hpos
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff_intro l
    eff_apply effective_expansion_den (s,l,w.2.1)
    eff
  have hwidth : ∃ W, familyWidth ((rel,w.1),t.2.1) = Part.some W := by
    obtain ⟨xs,hps,_⟩ := hw.1
    obtain ⟨W,hW,_⟩ := familyWidth_correct hgen ha hr hps (RingEquiv.refl K) _ ht.1
    exact ⟨W,hW⟩
  eff_obtain W hW := can_patch_width ((rel,w.1),t.2.1) hwidth
  · eff
  eff_have : getE (expansionDegree x)
  · unfold expansionDegree
    eff
  eff_have : getE (graphCut s t.1 (2 * expansionDegree x) W t.2.2.1 (w.2.2 + w.2.1))
  · eff_apply effective_expansion_graphCut (s,t.1,2 * expansionDegree x,W,t.2.2.1,w.2.2 + w.2.1)
    eff
  eff_use max t.2.2.2 (graphCut s t.1 (2 * expansionDegree x) W t.2.2.1 (w.2.2 + w.2.1))
  · eff
  exact expansion_bound hgen ha hr g hg p hp' d b c hc x hx w hw t.1 t.2.1
    t.2.2.1 t.2.2.2 W ht.1 hW ht.2

set_option maxHeartbeats 2800000 in
theorem effective_torus_expansion (hgraph : EffectivePatchGraph) : EffectiveTorusExpansion := by
  have hprod := effective_expansion_product hgraph
  unfold EffectiveTorusExpansion
  eff_intro' ι K a rel g x hgen ha hr hg hind hx
  eff_obtain z hz := effective_laurent_rows (Option ι) K a rel x 1 hgen ha hr hx one_ne_zero
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  obtain ⟨hu,_,hp,hd,_,he,_⟩ := hz
  eff_obtain v hv := effective_single_unit (Option ι) K z.2.1 hu
  · eff
  · eff
  · eff
  rw [hv.2] at he
  eff_have : getE (laurentMap K (Option ι))
  · eff_apply effective_laurentMap (Option ι) K <;> eff
  eff_apply hprod ι K a rel g z.1.length
    (fun i => laurentMap K (Option ι) (rowEntry z.1 i).1) (fun i => (rowEntry z.1 i).2.1)
    v.2 x hgen ha hr hg hind hp hd v.1 hv.1 he <;> try eff
  all_goals unfold rowEntry; eff

end
end Q474.Arithmetic
