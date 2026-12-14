import Q476.GeomGenericGraph
import Q476.GeomGenericIterate
import Q476.GeomGenericSource
import Q476.GeomGenericTransfer

/-! A single affine generic point and one chart for the pullback determine
the generic points of all legal triple graphs. -/

namespace Q476.GeomGenericAssembly

open Algo GeomLegalGraph GeomLegalChart GeomSurfaceCertificate MvPolynomial
open scoped Q476.Algo.Zariski

variable {L E : Type*} [Field L] [DecidableEq L] [Field E] [Algebra L E]
    {d t : ℕ} {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin t → DNF (Fin d) L}

theorem ratio (g : ProjectiveLoci charts components) (j₀ : Fin d)
    (f : Fin d → E) (hf : f j₀ = 1) (φ : E →ₐ[L] E)
    (c : Fin d → PolyExpr (Fin d) L) (hc : c ∈ charts)
    (a : E) (ha : a ≠ 0) (pull : ∀ j, aeval f (c j).toMv = a * φ (f j))
    (n : ℕ) {T : Type*} (u : T → NormalPoint L d)
    (hu : ∀ z, u z ∈ iteratedDomain g.surface (atlasDomain charts) (definedValue charts) n)
    (unit : ∀ z, ((definedValue charts)^[n] (u z)).val j₀ = 1) (j : Fin d) :
    ∃ p q : MvPolynomial (Fin d) L, aeval f q ≠ 0 ∧
      (∀ z, eval (u z).val p = eval (u z).val q * ((definedValue charts)^[n] (u z)).val j) ∧
      aeval f p = aeval f q * (φ ^ n) (f j) := by
  obtain ⟨P, ⟨b,hb,hP⟩, hp⟩ :=
    GeomGenericIterate.representatives g f φ c hc a ha pull n
  have eq : aeval f (P j₀) = b := by rw [hP, hf, map_one, mul_one]
  refine ⟨P j, P j₀, eq.trans_ne hb, ?_, by rw [eq, hP]⟩
  intro z
  obtain ⟨r, hr⟩ := hp _ (hu z)
  rw [hr j, hr j₀, unit z, mul_one]

theorem generic (g : ProjectiveLoci charts components) (k : ℕ) (j₀ : Fin d)
    (hirr : IsIrreducible g.surface)
    (hdom : g.surface ⊆ closure (definedValue charts '' (g.surface ∩ atlasDomain charts)))
    (least : IsLeast {i : Fin d | ∃ z ∈ g.surface, z.val i ≠ 0} j₀)
    (f : Fin d → E) (source : GeomGenericSource.Generic g j₀ f) (φ : E →ₐ[L] E)
    (c : Fin d → PolyExpr (Fin d) L) (hc : c ∈ charts)
    (a : E) (ha : a ≠ 0) (pull : ∀ j, aeval f (c j).toMv = a * φ (f j)) :
    GeomGenericGraph.Generic g k j₀ f φ := by
  have hf : f j₀ = 1 := by
    have e := (source (X j₀ - 1)).mpr (fun z _ hz => by simp [hz])
    simpa only [map_sub, aeval_X, map_one, sub_eq_zero] using e
  obtain ⟨hne, ho, hdense⟩ := chart_of_least g k hirr hdom j₀ least
  have : Nonempty (chart g k j₀) := hne.to_subtype
  let ι : chart g k j₀ → legal g k := Subtype.val
  let u : chart g k j₀ → NormalPoint L d := fun z => z.val.val
  let x := coordinates (ends g k ∘ ι) (middle g k ∘ ι)
  have : IsDomain (GeomChartField.B x) :=
    GeomChartField.domain x (GeomGenericSource.chart_irreducible g k j₀ hirr.2 ho)
      (GeomChartClosed.closed g k ι continuous_subtype_val j₀
        (fun z => z.property.1) (fun z => z.property.2))
  intro p
  refine GeomGenericTransfer.transfer x (fun j => Sum.inl ⟨0,j⟩) f
    (GeomGenericGraph.triple k f φ)
    (GeomGenericSource.on_chart g k j₀ hirr.2 hne hdense f source) ?_ p
  rintro (⟨i,j⟩ | j)
  · fin_cases i
    · refine ⟨X j, 1, by simp, ?_, ?_⟩
      · intro z
        rw [eval_X, map_one, one_mul]
        rfl
      · rw [aeval_X, map_one, one_mul] <;> rfl
    · have h := ratio g j₀ f hf φ c hc a ha pull (2*k) u
        (fun z => z.val.property.2) (fun z => z.property.1 1) j
      have e : (φ ^ (2*k)) (f j) = (φ ^ k) ((φ ^ k) (f j)) := by
        rw [two_mul, pow_add] <;> rfl
      rw [e] at h
      exact h
  · exact ratio g j₀ f hf φ c hc a ha pull k u
      (fun z => z.val.property.1.2) (fun z => z.property.2) j

end Q476.GeomGenericAssembly
