import StandardInput
import StandardOutput
import HomogenizeEff

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

/-- The exceptional set is given on every field-valued point by one homogeneous
equation. The extra factor of the chart coordinate includes its complement. -/
theorem standard_cut_effective :
    ∃ g : StandardInput →. Poly, Partrec g ∧
      ∀ (d : CanonicalDatum) (α : d.k) (c : StandardInput) (i : Fin d.embedding.n),
      c.2.2.1 = i.val → d.chart = d.embedding.patch i →
      c.1.Represents α → c.2.1.Encodes α d.embedding →
      d.height.Realizes (𝟙 d.X) d.chart α c.2.2.2 → 0 < topologicalKrullDim d.X →
        ∃ p ∈ g c, (∃ D : ℕ, ∀ t ∈ p, t.1.length = D) ∧
        ∃ Z : Set d.X, IsClosed Z ∧ Z ≠ Set.univ ∧
        (∀ y : sp d.k ⟶ d.X, y ≫ d.π = 𝟙 _ →
          supp (spMap (algebraMap d.k (AlgebraicClosure d.k)) ≫ y) ∈ Z) ∧
        ∀ {F : Type} [Field F] (x : d.X.pt F) (u : Fin d.embedding.n → F),
          d.embedding.HasCoordinates x u →
          (x.support ∈ Z ↔ p.eval ((d.π.pt x).toRingHom α) (List.ofFn u) = 0) := by
  obtain ⟨f, hf, h⟩ := canonical_cut_effective
  let out : StandardInput → Cut → Poly := fun c e => homogenizeCode c.2.2.1 e.2
  have hout : Computable₂ out := by
    have hi : Computable (fun x : StandardInput × Cut => x.1.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
    exact .mk (homogenizeCode_computable.comp (hi.pair (Computable.snd.comp Computable.snd)))
  refine ⟨fun c => (f (standardInput c)).map (out c),
    (hf.comp standardInput_primrec.to_comp).map hout, ?_⟩
  intro d α c i hi hchart hl hq hh hd
  obtain ⟨e, he, _, hc, hp, hall⟩ :=
    h d α (standardInput c) (d.valid_standard α c i hi hchart hl hq hh) hd
  obtain ⟨hdom, hv⟩ := he
  refine ⟨out c e, ⟨hdom, congrArg (out c) hv⟩,
    ⟨_, homogenizeCode_degree c.2.2.1 e.2⟩,
    d.problem.exception α d.chart e.2, hc, hp, hall, ?_⟩
  intro F _ x u hu
  unfold out
  rw [hi]
  exact standard_exception_iff d α i hchart e.2 x u hu

#print axioms standard_cut_effective

end Q478.External
