import LiteralHeight
import LiteralNegative
import LiteralTuples

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta Bridge434.Jac

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

noncomputable def volumeHeight (n d : ℕ) (blocks : List (List Poly)) : HeightCode :=
  guardedHeight (blocks, (literalTuples n d).map literalMonomial)

theorem volumeHeight_computable :
    Computable (fun x : ℕ × ℕ × List (List Poly) => volumeHeight x.1 x.2.1 x.2.2) := by
  have ht : Computable (fun x : ℕ × ℕ × List (List Poly) => literalTuples x.1 x.2.1) :=
    literalTuples_computable.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hm : Primrec (fun l : List (List ℕ) => l.map literalMonomial) :=
    Primrec.id.list_map (.mk (literalMonomial_primrec.comp Primrec.snd))
  exact guardedHeight_primrec.to_comp.comp
    ((Computable.snd.comp Computable.snd).pair (hm.to_comp.comp ht))

theorem volumeHeight_realizes {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ sp K} [IsProper π] [Smooth π] {H : X.Line} {m : ℕ}
    {v : Fin m → X.Raw} {e : ProjectiveEmbedding π} {s : Fin e.n → X.Raw}
    (d : ℕ) (hg : H.Generates s) (hp : (Geometry.canonical π * H ^ d).Generates v)
    (i : Fin e.n) (α : K) (ps : List (Fin m → Poly))
    (hs : ∀ {F : Type} [Field F] [Algebra K F] (y : X.pt F),
      π.pt y = Sp.pt (algebraMap K F) → y.support ∈ (e.patch i).U →
      e.Rep y (fun j => y.eval (s j)))
    (he : (rawGenerator hp).Realizes (𝟙 X) (e.patch i) α (guardedRecipe (ps.map List.ofFn))) :
    ∃ h : Presentation (pb (𝟙 X) (FixedRank.logCanonicalBundle π (vanishing (X := X) ∅))),
      h.Realizes (𝟙 X) (e.patch i) α (volumeHeight e.n d (ps.map List.ofFn)) := by
  obtain ⟨r, a, ha⟩ := literalTuples_spec e.n d
  refine ⟨rawPresentation π hp (literal_power_generates hg a), he, ?_⟩
  change (rawGenerator (literal_power_generates hg a)).Realizes (𝟙 X) (e.patch i) α
    (Recipe.literal [] ((literalTuples e.n d).map literalMonomial))
  rw [ha, List.map_ofFn]
  exact literal_negative_realizes hg i α a hs

#print axioms volumeHeight_computable
#print axioms volumeHeight_realizes

end Q478.External
