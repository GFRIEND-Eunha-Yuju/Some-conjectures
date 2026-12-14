import Q474.Decision.FindCode
import Mathlib.Computability.PartrecCode

/-! Search for a witness of a partially computable positive test. One
failed or nonterminating branch cannot block any other branch. -/

namespace Q474.Geometry

open Encodable Nat.Partrec.Code Q474.Decision

variable {A B : Type*} [Primcodable A] [Primcodable B]

theorem branch_search (p : A → B →. Bool) (hp : Partrec₂ p) :
    ∃ g : A →. B, Partrec g ∧ ∀ a, (∃ b, true ∈ p a b) →
      ∃ b ∈ g a, true ∈ p a b := by
  unfold Partrec₂ Partrec at hp
  obtain ⟨c, hc⟩ := exists_code.mp hp
  let check := fun (a : A) (w : B × ℕ) =>
    decide (evaln w.2 c (encode (a, w.1)) = some (encode true))
  have hcheck : Primrec₂ check := by
    apply Primrec₂.mk
    exact PrimrecPred.decide (Primrec.eq.comp
      (primrec_evaln.comp (((Primrec.snd.comp Primrec.snd).pair (Primrec.const c)).pair
        (Primrec.encode.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))))
      (Primrec.const _))
  have he (a : A) (b : B) : (∃ n, check a (b, n) = true) ↔ true ∈ p a b := by
    simp only [check, decide_eq_true_eq]
    change (∃ n, encode true ∈ evaln n c (encode (a, b))) ↔ true ∈ p a b
    rw [← evaln_complete, hc]
    simp [encodek, Part.mem_map_iff]
  refine ⟨fun a => (findCode (check a)).map Prod.fst,
    (findCode_partrec hcheck).map (Computable.fst.comp Computable.snd).to₂, ?_⟩
  rintro a ⟨b, hb⟩
  obtain ⟨n, hn⟩ := (he a b).mpr hb
  obtain ⟨⟨w, k⟩, hw, hk⟩ := findCode_spec (p := check a) ⟨(b, n), hn⟩
  exact ⟨w, Part.mem_map Prod.fst (Part.eq_some_iff.mp hw), (he a w).mp ⟨k, hk⟩⟩

end Q474.Geometry
