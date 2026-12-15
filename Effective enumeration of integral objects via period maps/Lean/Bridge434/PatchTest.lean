import Nonempty
import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations

open OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.EffectiveVojta (Coeff EqPatch Poly)

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

def expandCoeff (c : Coeff) : PolyCode RatCode :=
  c.foldr (fun r p => ([], r) :: p.map (fun z => (0 :: z.1, z.2))) []

def expandPoly (n : ℕ) (p : Poly) : PolyCode RatCode :=
  p.flatMap fun t => (expandCoeff t.2).map (fun z => (z.1 ++ t.1.map Nat.succ, z.2))

noncomputable def patchTest (c : Coeff) (q : EqPatch) : Bool :=
  hasPoint478 (q.1 + 1, expandCoeff c :: q.2.map (expandPoly q.1))

open Primrec in
theorem expandCoeff_primrec : Primrec expandCoeff := by
  have ht : Primrec (fun z : List ℕ × RatCode => (0 :: z.1, z.2)) :=
    (list_cons.comp (const 0) fst).pair snd
  have hs : Primrec (fun t : RatCode × PolyCode RatCode =>
      (([] : List ℕ), t.1) :: t.2.map (fun z => (0 :: z.1, z.2))) :=
    list_cons.comp ((const []).pair fst) (snd.list_map (.mk (ht.comp snd)))
  exact list_foldr (h := fun _ t => (([] : List ℕ), t.1) ::
    t.2.map (fun z => (0 :: z.1, z.2))) (@Primrec.id Coeff _)
    (const ([] : PolyCode RatCode)) (.mk (hs.comp snd))

open Primrec in
theorem expandPoly_primrec : Primrec₂ expandPoly := by
  have ht : Primrec (fun t : List ℕ × Coeff =>
      (expandCoeff t.2).map (fun z => (z.1 ++ t.1.map Nat.succ, z.2))) := by
    exact (expandCoeff_primrec.comp snd).list_map (.mk
      ((list_append.comp (fst.comp snd)
        ((fst.comp fst).list_map (.mk (Primrec.succ.comp snd)))).pair (snd.comp snd)))
  exact .mk (snd.list_flatMap (.mk (ht.comp snd)))

open Primrec in
theorem patchTest_computable : Computable₂ patchTest := by
  have he : Primrec (fun q : EqPatch => q.2.map (expandPoly q.1)) :=
    snd.list_map (.mk (expandPoly_primrec.comp (fst.comp fst) snd))
  have h : Primrec (fun t : Coeff × EqPatch =>
      (t.2.1 + 1, expandCoeff t.1 :: t.2.2.map (expandPoly t.2.1))) :=
    (Primrec.succ.comp (fst.comp snd)).pair
      (list_cons.comp (expandCoeff_primrec.comp fst) (he.comp snd))
  exact hasPoint478_computable.comp h.to_comp

#print axioms patchTest_computable

end Q478.External
