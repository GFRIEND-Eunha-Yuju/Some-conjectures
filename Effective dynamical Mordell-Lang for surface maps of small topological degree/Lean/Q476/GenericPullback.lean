import Q476.GenericBlock
import Q476.GenericEndomorphism
import Q476.GenericMiddle
import Q476.GeomGenericAssembly

namespace Q476.GenericPullback

open Algo GeomLegalGraph GeomLegalChart GeomGenericSource MvPolynomial GeomSurfaceCertificate
open scoped Q476.Algo.Zariski

variable {L E : Type*} [Field L] [DecidableEq L] [Field E] [Algebra L E]
    {d t : ℕ} {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin t → DNF (Fin d) L}

set_option maxHeartbeats 800000 in
theorem exists_pullback (g : ProjectiveLoci charts components)
    (hirr : IsIrreducible g.surface)
    (hdom : g.surface ⊆ closure (definedValue charts '' (g.surface ∩ atlasDomain charts)))
    (j : Fin d) (least : IsLeast {i : Fin d | ∃ z ∈ g.surface, z.val i ≠ 0} j)
    (f : Fin d → E) (source : Generic g j f)
    (generates : IntermediateField.adjoin L (Set.range f) = ⊤) :
    ∃ (φ : E →ₐ[L] E) (c : Fin d → PolyExpr (Fin d) L), c ∈ charts ∧
      ∃ r : E, r ≠ 0 ∧ ∀ i, aeval f (c i).toMv = r * φ (f i) := by
  obtain ⟨hne, ho, hdense⟩ := chart_of_least g 1 hirr hdom j least
  have : Nonempty (chart g 1 j) := hne.to_subtype
  obtain ⟨u, hu⟩ := hne
  obtain ⟨c,hc,hn⟩ : u.val ∈ atlasDomain charts := u.property.1.2.1.2
  let r := aeval f (c j).toMv
  have hr : r ≠ 0 := by
    intro h
    have e := (source _).mp h u.val u.property.1.1 (hu.1 0)
    obtain ⟨a, _, he⟩ := GeomIteratedAtlas.chart_scale g c hc u.val u.property.1.1 hn
    have one : (definedValue charts u.val).val j = 1 := hu.2
    rw [he, Pi.smul_apply, smul_eq_mul] at one
    rw [← PolyExpr.value_eq_eval] at e
    change chartValue c u.val.val j = 0 at e
    rw [e, mul_zero] at one
    exact zero_ne_one one
  let w := fun i => aeval f (c i).toMv / r
  let ι : chart g 1 j → legal g 1 := Subtype.val
  let x := coordinates (ends g 1 ∘ ι) (middle g 1 ∘ ι)
  have : IsDomain (GeomChartField.B x) :=
    GeomChartField.domain x (chart_irreducible g 1 j hirr.2 ho)
      (GeomChartClosed.closed g 1 ι continuous_subtype_val j
        (fun z => z.property.1) (fun z => z.property.2))
  have rel (p : MvPolynomial (Fin d) L) : aeval w p = 0 ↔ aeval f p = 0 := by
    rw [GenericMiddle.test g hirr hdom j least f source p]
    refine GenericBlock.transfer x (fun i => Sum.inl ⟨0,i⟩) Sum.inr f w
      (on_chart g 1 j hirr.2 ⟨u,hu⟩ hdense f source) ?_ p
    intro i
    refine ⟨(c i).toMv, (c j).toMv, hr, ?_, (mul_div_cancel₀ _ hr).symm⟩
    intro z
    change eval z.val.val.val (c i).toMv = eval z.val.val.val (c j).toMv *
      (definedValue charts z.val.val).val i
    obtain ⟨a,ha⟩ := GeomGenericIterate.scale g c hc _ z.val.property.1.1
    have hu' : (definedValue charts z.val.val).val j = 1 := z.property.2
    rw [ha i, ha j, hu', mul_one]
  obtain ⟨φ,hφ⟩ := GenericEndomorphism.lift f w generates rel
  refine ⟨φ,c,hc,r,hr,fun i => ?_⟩
  rw [hφ]
  exact (mul_div_cancel₀ _ hr).symm

end Q476.GenericPullback

