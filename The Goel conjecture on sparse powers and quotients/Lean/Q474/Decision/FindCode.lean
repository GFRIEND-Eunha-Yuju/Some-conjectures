import Mathlib.Computability.Partrec

namespace Q474.Decision

variable {α β : Type*} [Primcodable β]

noncomputable def findCode (p : β → Bool) : Part β :=
  Nat.rfindOpt fun n => (Encodable.decode (α := β) n).bind fun y =>
    bif p y then some y else none

theorem findCode_partrec [Primcodable α] {p : α → β → Bool} (hp : Primrec₂ p) :
    Partrec (fun x => findCode (p x)) := by
  apply Partrec.rfindOpt
  apply Computable.bind_decode_iff.mpr
  exact Computable₂.mk (Primrec.cond (hp.comp Primrec.fst Primrec.snd)
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to_comp

theorem findCode_spec {p : β → Bool} (h : ∃ y, p y = true) :
    ∃ y, findCode p = Part.some y ∧ p y = true := by
  obtain ⟨a, ha⟩ := h
  have hdom : (findCode p).Dom := by
    refine Nat.rfindOpt_dom.mpr ⟨Encodable.encode a, a, ?_⟩
    simp [Encodable.encodek, ha]
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hdom
  refine ⟨b, Part.eq_some_iff.mpr hb, ?_⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hb
  obtain ⟨t, _, ht⟩ := Option.mem_bind_iff.mp hn
  cases h : p t <;> simp [h] at ht
  exact ht ▸ h

end Q474.Decision
