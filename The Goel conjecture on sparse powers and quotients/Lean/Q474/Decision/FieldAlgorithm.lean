import Q474.Decision.FieldSemantics
import Q474.Decision.PowerClasses
import Q474.Decision.RawThreshold

namespace Q474.Decision.FieldCode

/-- Apply the field test to the expression generated at the requested index. -/
def powerTest (input : List (List Code × Code)) (isPower : Code → Bool) (n : ℕ) : Bool :=
  isPower (evalSum input n)

/-- Probe each progression beyond the local bound, then list the exceptional
indices and the starting residues of all full progressions. -/
def powerOutput (w : ℕ) (b c : ℕ → ℕ) (input : List (List Code × Code))
    (isPower : Code → Bool) : List ℕ × List ℕ :=
  powerCode w (fun r => cutoff (b r) (c r) + 1) (powerTest input isPower)

section Uniform

variable {α : Type*} [Primcodable α] {w : α → ℕ} {b c : α → ℕ → ℕ}
  {input : α → List (List Code × Code)} {isPower : α → Code → Bool}

theorem powerTest_computable (hi : Computable input) (hp : Computable₂ isPower) :
    Computable₂ (fun x => powerTest (input x) (isPower x)) :=
  Computable₂.mk (hp.comp Computable.fst
    (evalSum_primrec.to_comp.comp (hi.comp Computable.fst) Computable.snd))

theorem powerOutput_computable (hw : Computable w) (hb : Computable₂ b)
    (hc : Computable₂ c) (hi : Computable input) (hp : Computable₂ isPower) :
    Computable (fun x => powerOutput (w x) (b x) (c x) (input x) (isPower x)) :=
  powerCode_computable hw (cutoff_succ_computable hb hc) (powerTest_computable hi hp)

end Uniform

variable {K : Type*} [Field K] {a : K} {w d : ℕ} {b c : ℕ → ℕ}
  {input : List (List Code × Code)} {terms : List (List K × K)} {isPower : Code → Bool}

theorem powerTest_correct (hi : SeriesRepresents a input terms)
    (hp : ∀ p v, Represents a p v → (isPower p = true ↔ ∃ y : K, y ^ d = v))
    (n : ℕ) : powerTest input isPower n = true ↔ ∃ y : K, y ^ d = seriesValue terms n :=
  hp _ _ (evalSum_represents hi n)

theorem powerOutput_correct (hw : 0 < w) (hi : SeriesRepresents a input terms)
    (hp : ∀ p v, Represents a p v → (isPower p = true ↔ ∃ y : K, y ^ d = v))
    (hd : ∀ r, r < w →
      (∃ root : ℕ → K, Q474.Arithmetic.SimpleRepresentation root ∧
        ∀ m, root m ^ d = seriesValue terms (w * m + r)) ∨
      (∀ m, (∃ y : K, y ^ d = seriesValue terms (w * m + r)) →
        m < cutoff (b r) (c r) + 1)) (n : ℕ) :
    (n ∈ (powerOutput w b c input isPower).1 ∨
      ∃ r ∈ (powerOutput w b c input isPower).2, ∃ m : ℕ, n = r + w * m) ↔
      ∃ y : K, y ^ d = seriesValue terms n :=
  powerCode_correct (M := fun r => cutoff (b r) (c r) + 1) hw (powerTest_correct hi hp) hd n

end Q474.Decision.FieldCode
