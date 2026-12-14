import Q474.Arithmetic.TorusNonzeroCut
import Q474.Decision.PairBound

namespace Q474.Arithmetic
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section

theorem effective_listPolynomial :
    Can (ALL (K : Type) [Field K] [ERep K], enumField K ⟶ₑ
      INPUT cs : List K, getE (listPolynomial cs)) := by
  eff_intro' K
  eff_list_induction c cs ih
  · rw [listPolynomial]
    eff
  · rw [listPolynomial]
    eff

set_option maxHeartbeats 2400000 in
theorem effective_embeddedMerge :
    Can (ALL (K : Type) [Field K] [ERep K], enumField K ⟶ₑ
      INPUT (k w r B : ℕ) (rows : List (List ℕ)) (terms : List (List K × K)),
      ALL h : ∀ t ∈ terms, t.2 ≠ 0,
      getE (torusEmbed (codedMerge k w r B rows terms h))) := by
  eff_intro' K k w r B rows terms h
  unfold codedMerge mergedClass
  rw [map_sum]
  simp only [torusEmbed_single,Polynomial.coe_eval₂RingHom]
  eff_have : getE (AddMonoidAlgebra.singleZeroRingHom (R := K) (M := Option (Fin k) → ℤ))
  · eff_intro c
    eff_change getE (AddMonoidAlgebra.single (0 : Option (Fin k) → ℤ) c)
    eff
  eff_have : getE (Pi.basisFun ℤ (Option (Fin k)) none)
  · rw [show Pi.basisFun ℤ (Option (Fin k)) none = (fun j => if none = j then (1 : ℤ) else 0) by
      funext j
      simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]]
    eff
  eff_have : INPUT i : Fin terms.length,
      getE (exponentRow (rowWeight k B (rows.getD i.val [])))
  · eff_intro i
    eff_change getE (fun j : Option (Fin k) =>
      j.elim 0 (fun t => ((rows.getD i.val []).getD t.val 0 : ℤ) - B))
    eff
  eff_have : INPUT i : Fin terms.length, getE (termUnit terms h i : K)
  · eff_intro i
    eff_change getE (terms.get i).2
    eff
  eff [effective_listPolynomial]

end
end Q474.Arithmetic

