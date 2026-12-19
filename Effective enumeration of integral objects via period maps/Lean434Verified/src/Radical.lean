import Nonempty
import OAI.NumberTheory.Transcendence.Eff.Eliminate

namespace OAI.NumberTheory.Transcendence.Effective
open scoped Classical Relations
open MvPolynomial

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1000

def radicalSpec478 (s : System478) (l : List (PolyCode RatCode)) : Prop :=
  Ideal.span {p | p ∈ l.map (decodePoly decodeRat s.1)} =
    (Ideal.span {p | p ∈ s.2.map (decodePoly decodeRat s.1)}).radical

private theorem encodeAll {A B : Type} {f : A → B} (hf : Function.Surjective f)
    (l : List B) : ∃ u : List A, u.map f = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons b l ih =>
    obtain ⟨a, rfl⟩ := hf b
    obtain ⟨u, rfl⟩ := ih
    exact ⟨a :: u, rfl⟩

theorem radical478 :
    ∃ f : System478 → List (PolyCode RatCode), Computable f ∧ ∀ s,
      Ideal.span {p | p ∈ (f s).map (decodePoly decodeRat s.1)} =
      (Ideal.span {p | p ∈ s.2.map (decodePoly decodeRat s.1)}).radical := by
  letI : MvIdealDec.{0,0} := MvIdealDec.assemblyStep
  change ∃ f : System478 → List (PolyCode RatCode), Computable f ∧ ∀ s, radicalSpec478 s (f s)
  apply can_iff_computable.mp
  eff_intro s
  eff_have hj : getE (Ideal.span {p | p ∈ s.2.map (decodePoly decodeRat s.1)}).radical
  · eff
  eff_obtain l hl := hj
  eff_obtain c hc : FIND c : List (PolyCode RatCode), c.map (decodePoly decodeRat s.1) = l
  · eff_search
    · exact encodeAll (surjective_decodePoly decodeRat s.1 surjective_decodeRat) l
    · eff
    · eff
  eff_use c
  · eff
  unfold radicalSpec478
  rw [hc]
  exact hl

#print axioms radical478
end OAI.NumberTheory.Transcendence.Effective

