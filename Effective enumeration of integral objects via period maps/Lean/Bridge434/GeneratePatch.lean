import Contract
import Radical
import JacSpecialized
import PatchSelect

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective Bridge434.Jac

namespace Q478.External
set_option synthInstance.maxSize 1000
set_option maxHeartbeats 800000

def rationalSystem (t : Coeff × EqPatch) : System478 :=
  (t.2.1 + 1, expandCoeff t.1 :: t.2.2.map (expandPoly t.2.1))

open Primrec in
theorem rationalSystem_primrec : Primrec rationalSystem := by
  have he : Primrec (fun q : EqPatch => q.2.map (expandPoly q.1)) :=
    snd.list_map (.mk (expandPoly_primrec.comp (fst.comp fst) snd))
  exact (Primrec.succ.comp (fst.comp snd)).pair
      (list_cons.comp (expandCoeff_primrec.comp fst) (he.comp snd))

theorem generate_patch :
    ∃ f : Coeff × EqPatch → List Poly, Computable f ∧
      ∀ {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
        {π : X ⟶ Sp k} (P : Patch π) (α : k) (c : Coeff) (q : EqPatch),
        c.Represents α → q.Encodes α P →
        Ideal.span {p | p ∈ (f (c,q)).map (fun t => t.val α P.n)} = P.ideal := by
  obtain ⟨r, hr, hs⟩ := radical478
  have hm : Computable (fun z : List (PolyCode OAI.NumberTheory.Transcendence.Effective.RatCode) => z.map contractPoly) := by
    have := eff_iff_computable.mpr contractPoly_computable
    apply eff_iff_computable.mp
    eff
  refine ⟨fun t => (r (rationalSystem t)).map contractPoly,
    hm.comp (hr.comp rationalSystem_primrec.to_comp), ?_⟩
  intro k _ _ X _ π P α c q hc hq
  let l := r (rationalSystem (c,q))
  have he : Ideal.span {p | p ∈ l.map (decodePoly decodeRat (P.n+1))} =
      (expandedIdeal P.n c q).radical := by
    have ht := hs (rationalSystem (c,q))
    change Ideal.span {p | p ∈ l.map (decodePoly decodeRat (q.1+1))} =
      (expandedIdeal q.1 c q).radical at ht
    rwa [hq.1] at ht
  have hh := specialized_span hc hq l he
  rw [List.map_map] at hh ⊢
  convert hh using 3
  all_goals simp only [Function.comp_def, contractPoly_val, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, l]

#print axioms generate_patch
end Q478.External


