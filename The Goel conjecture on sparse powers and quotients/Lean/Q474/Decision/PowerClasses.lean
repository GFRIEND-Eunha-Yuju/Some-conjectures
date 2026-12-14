import Q474.Decision.FiniteCode
import Q474.Arithmetic.Evaluation

namespace Q474.Decision

/-- Probe the first index where sporadic hits are excluded. This computes
    the class flag without a choice of a root representation. -/
def probeFinite (w : ℕ) (M : ℕ → ℕ) (test : ℕ → Bool) (r : ℕ) : Bool :=
  !(test (w * M r + r))

def powerCode (w : ℕ) (M : ℕ → ℕ) (test : ℕ → Bool) : List ℕ × List ℕ :=
  let f := probeFinite w M test
  finiteCode w (finiteThreshold w f M) f test

theorem probeFinite_computable {α : Type*} [Primcodable α] {w : α → ℕ}
    {M : α → ℕ → ℕ} {test : α → ℕ → Bool}
    (hw : Computable w) (hM : Computable₂ M) (ht : Computable₂ test) :
    Computable₂ (fun x => probeFinite (w x) (M x) (test x)) := by
  have hi : Computable (fun z : α × ℕ => w z.1 * M z.1 z.2 + z.2) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (hw.comp Computable.fst)
        (hM.comp Computable.fst Computable.snd)) Computable.snd
  exact Computable₂.mk (Primrec.not.to_comp.comp (ht.comp Computable.fst hi))

theorem powerCode_computable {α : Type*} [Primcodable α] {w : α → ℕ}
    {M : α → ℕ → ℕ} {test : α → ℕ → Bool}
    (hw : Computable w) (hM : Computable₂ M) (ht : Computable₂ test) :
    Computable (fun x => powerCode (w x) (M x) (test x)) :=
  finiteCodeOfCuts_computable hw (probeFinite_computable hw hM ht) hM ht

variable {K : Type*} [Field K] {w d : ℕ} {M : ℕ → ℕ}
    {test : ℕ → Bool} {a : ℕ → K}

theorem power_probe
    (ht : ∀ n, test n = true ↔ ∃ y : K, y ^ d = a n)
    (hd : ∀ r, r < w →
      (∃ b : ℕ → K, Q474.Arithmetic.SimpleRepresentation b ∧
        ∀ m, b m ^ d = a (w * m + r)) ∨
      (∀ m, (∃ y : K, y ^ d = a (w * m + r)) → m < M r))
    (r : ℕ) (hr : r < w) :
    (probeFinite w M test r = false →
      ∃ b : ℕ → K, Q474.Arithmetic.SimpleRepresentation b ∧
        ∀ m, b m ^ d = a (w * m + r)) ∧
    (probeFinite w M test r = true →
      ∀ m, (∃ y : K, y ^ d = a (w * m + r)) → m < M r) := by
  rcases hd r hr with h | h
  · refine ⟨fun _ => h, ?_⟩
    obtain ⟨b, _, hb⟩ := h
    have htest := (ht _).mpr ⟨b (M r), hb (M r)⟩
    simp [probeFinite, htest]
  · refine ⟨?_, fun _ => h⟩
    have htest : test (w * M r + r) ≠ true :=
      fun he => Nat.lt_irrefl _ (h (M r) ((ht _).mp he))
    simp [probeFinite, htest]

theorem power_classes_output (hw : 0 < w)
    (ht : ∀ n, test n = true ↔ ∃ y : K, y ^ d = a n)
    (hd : ∀ r, r < w →
      (∃ b : ℕ → K, Q474.Arithmetic.SimpleRepresentation b ∧
        ∀ m, b m ^ d = a (w * m + r)) ∨
      (∀ m, (∃ y : K, y ^ d = a (w * m + r)) → m < M r))
    (n : ℕ) :
    (n ∈ finiteAnswers w (probeFinite w M test) M test ∨
      ∃ r ∈ fullResidues w (probeFinite w M test), ∃ m : ℕ, n = r + w * m) ↔
      ∃ y : K, y ^ d = a n := by
  refine allClasses_progressions (test := test) (M := M) (f := probeFinite w M test)
    (hit := fun i => ∃ y : K, y ^ d = a i) hw
    (fun r hr => (power_probe ht hd r hr).2)
    (fun r _ _ m _ => ht (w * m + r)) ?_ n
  intro r hr hf m
  obtain ⟨b, _, hb⟩ := (power_probe ht hd r hr).1 hf
  exact ⟨b m, hb m⟩

theorem powerCode_correct (hw : 0 < w)
    (ht : ∀ n, test n = true ↔ ∃ y : K, y ^ d = a n)
    (hd : ∀ r, r < w →
      (∃ b : ℕ → K, Q474.Arithmetic.SimpleRepresentation b ∧
        ∀ m, b m ^ d = a (w * m + r)) ∨
      (∀ m, (∃ y : K, y ^ d = a (w * m + r)) → m < M r))
    (n : ℕ) :
    (n ∈ (powerCode w M test).1 ∨
      ∃ r ∈ (powerCode w M test).2, ∃ m : ℕ, n = r + w * m) ↔
      ∃ y : K, y ^ d = a n := by
  refine finiteCode_progressions (f := probeFinite w M test) (M := M)
    (test := test) hw le_rfl (fun r hr => (power_probe ht hd r hr).2)
    (fun i _ => ht i) ?_ n
  intro r hr hf m
  obtain ⟨b, _, hb⟩ := (power_probe ht hd r hr).1 hf
  exact ⟨b m, hb m⟩

end Q474.Decision
