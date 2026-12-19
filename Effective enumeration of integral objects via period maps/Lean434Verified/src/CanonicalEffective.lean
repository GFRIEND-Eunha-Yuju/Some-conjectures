import CanonicalCut

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

theorem unitContactCode_primrec : Primrec unitContactCode := by
  have h : Primrec (fun r : Recipe => (r, [unitEquationCode])) :=
    Primrec.id.pair (Primrec.const _)
  exact (Primrec.const _).pair ((Primrec.const _).pair
    (Primrec.list_cons.comp h (Primrec.const [])))

theorem canonicalInput_primrec : Primrec canonicalInput := by
  have hl : Primrec (fun c : CanonicalCode => c.1) := Primrec.fst
  have hq : Primrec (fun c : CanonicalCode => c.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun c : CanonicalCode => c.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec (fun c : CanonicalCode => c.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h := hq.pair (hk.pair (hk.pair (unitContactCode_primrec.comp hr)))
  exact (hl.pair (Primrec.list_cons.comp h (Primrec.const []))).pair
    (Primrec.const ((1 : ℕ), (1 : ℤ), (1 : ℕ)))

/-- A single algorithm accepts just a primitive polynomial, chart equations,
one height code and projective coordinate rules. -/
theorem canonical_cut_effective :
    ∃ g : CanonicalCode →. Cut, Partrec g ∧
      ∀ (d : CanonicalDatum) (α : d.k) (c : CanonicalCode),
      d.valid α c → 0 < topologicalKrullDim d.X →
        ∃ e ∈ g c, e.1 = 0 ∧
        IsClosed (d.problem.exception α d.chart e.2) ∧
        d.problem.exception α d.chart e.2 ≠ Set.univ ∧
        ∀ y : sp d.k ⟶ d.X, y ≫ d.π = 𝟙 _ →
          supp (spMap (algebraMap d.k (AlgebraicClosure d.k)) ≫ y) ∈
            d.problem.exception α d.chart e.2 := by
  obtain ⟨g, hg, h⟩ := canonical_cut
  exact ⟨fun c => g (canonicalInput c), hg.comp canonicalInput_primrec.to_comp, h⟩

#print axioms canonicalInput_primrec
#print axioms canonical_cut_effective

end Q478.External
