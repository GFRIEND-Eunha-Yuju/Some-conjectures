import CanonicalEffective
import StandardPatch
import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

abbrev StandardInput := Coeff × EqProjective × ℕ × HeightCode

noncomputable def standardInput (c : StandardInput) : CanonicalCode :=
  (c.1, c.2.1.chart c.2.2.1, c.2.2.2, ProjectiveEmbedding.chartRecipe c.2.1.1)

theorem standardInput_primrec : Primrec standardInput := by
  have hl : Primrec (fun c : StandardInput => c.1) := Primrec.fst
  have hq : Primrec (fun c : StandardInput => c.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun c : StandardInput => c.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hh : Primrec (fun c : StandardInput => c.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact hl.pair ((EqProjective.primrec_chart.comp hq hi).pair
    (hh.pair (ProjectiveEmbedding.primrec_chartRecipe.comp (Primrec.fst.comp hq))))

theorem CanonicalDatum.valid_standard (d : CanonicalDatum) (α : d.k)
    (c : StandardInput) (i : Fin d.embedding.n) (hi : c.2.2.1 = i.val)
    (hchart : d.chart = d.embedding.patch i) (hl : c.1.Represents α)
    (hq : c.2.1.Encodes α d.embedding)
    (hh : d.height.Realizes (𝟙 d.X) d.chart α c.2.2.2) :
    d.valid α (standardInput c) := by
  refine ⟨hl, ?_, hh, ?_⟩
  · change (c.2.1.chart c.2.2.1).Encodes α d.chart
    rw [hi, hchart]
    exact hq.chart i
  · change d.embedding.HasCode α d.chart (ProjectiveEmbedding.chartRecipe c.2.1.1)
    rw [hchart, hq.1]
    intro F inst x hx
    obtain ⟨hne, hrep⟩ := d.embedding.presented_patch α i x hx
    refine ⟨hne, ?_⟩
    intro ys hy
    obtain ⟨u, hu, he⟩ := hrep ys hy
    exact ⟨u, standard_coordinates_iff.mpr hu, he⟩

#print axioms standardInput_primrec
#print axioms CanonicalDatum.valid_standard

end Q478.External
