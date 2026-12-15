import StandardEffective
import PatchSelect

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

abbrev ProjectiveInput := Coeff × EqProjective × HeightCode

noncomputable def selectInput (c : ProjectiveInput) : StandardInput :=
  (c.1, c.2.1, patchIndex c.1 c.2.1, c.2.2)

theorem selectInput_computable : Computable selectInput := by
  have hl : Computable (fun c : ProjectiveInput => c.1) := Computable.fst
  have hq : Computable (fun c : ProjectiveInput => c.2.1) :=
    Computable.fst.comp Computable.snd
  have hh : Computable (fun c : ProjectiveInput => c.2.2) :=
    Computable.snd.comp Computable.snd
  exact hl.pair (hq.pair ((patchIndex_computable.comp hl hq).pair hh))

/-- No chart index, point or recipe is part of the input. A height code
only has to work on the first nonempty standard patch. -/
theorem projective_cut_effective :
    ∃ g : ProjectiveInput →. Poly, Partrec g ∧
      ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) (π : X ⟶ sp K)
        [IsProper π] [Smooth π] [IsIntegral X],
      ∀ (H : X.Line), H.IsAmple → ∀ (m : ℕ), 0 < m →
      ∀ s : Γ(Geometry.Bridge.sheaf (Geometry.canonical π ^ m / H), ⊤), s ≠ 0 →
      ∀ (e : ProjectiveEmbedding π) (α : K) (c : ProjectiveInput),
      c.1.Represents α → c.2.1.Encodes α e →
      (∀ i : Fin e.n, patchIndex c.1 c.2.1 = i.val →
        ∃ h : Presentation (pb (𝟙 X) (FixedRank.logCanonicalBundle π (vanishing (X := X) ∅))),
          h.Realizes (𝟙 X) (e.patch i) α c.2.2) →
      0 < topologicalKrullDim X →
        ∃ p ∈ g c, (∃ D : ℕ, ∀ t ∈ p, t.1.length = D) ∧
        ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
        (∀ y : sp K ⟶ X, y ≫ π = 𝟙 _ →
          supp (spMap (algebraMap K (AlgebraicClosure K)) ≫ y) ∈ Z) ∧
        ∀ {F : Type} [Field F] (x : X.pt F) (u : Fin e.n → F),
          e.HasCoordinates x u →
          (x.support ∈ Z ↔ p.eval ((π.pt x).toRingHom α) (List.ofFn u) = 0) := by
  obtain ⟨f, hf, h⟩ := standard_cut_effective
  refine ⟨fun c => f (selectInput c), hf.comp selectInput_computable, ?_⟩
  intro K _ _ X π _ _ _ H ha m hm s hs e α c hc hq hh hd
  obtain ⟨i, hi, hn⟩ := patchIndex_correct hc hq
  obtain ⟨height, hr⟩ := hh i hi
  let d : CanonicalDatum := {
    k := K
    X := X
    π := π
    projective := e.projective
    H := H
    ample := ha
    m := m
    positive := hm
    sectionK := s
    nonzero := hs
    chart := e.patch i
    nonempty := hn
    height := height
    embedding := e }
  exact h d α (selectInput c) i hi rfl hc hq hr hd

#print axioms projective_cut_effective

end Q478.External
