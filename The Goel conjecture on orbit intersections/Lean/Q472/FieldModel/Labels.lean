import Q472.Spectrum.Readers
import Q472.Spectrum.Search

/-!
Dispatch a checked spectrum to the constant, polynomial or exponential
case. The empty sum represents the zero orbit. The exponential case
returns a specific root, chosen by its natural number code. Separation
then supplies the infinite-order hypotheses of the height arguments.
-/

namespace Q472.FieldModel.Labels

open Q472.Spectrum
open Q472.Spectrum.Branch

inductive Tag (K : Type*) where
  | constant
  | polynomial
  | exponential (a : K)
  deriving DecidableEq

variable {K : Type*} [Field K] [DecidableEq K] [Encodable K]

private def pick (t : Finset K) (h : t.Nonempty) : K :=
  (Encodable.decode ((t.image Encodable.encode).min' (h.image Encodable.encode)) :
    Option K).getD 1

private theorem pick_spec (t : Finset K) (h : t.Nonempty) :
    pick t h ∈ t ∧ ∀ b ∈ t, Encodable.encode (pick t h) ≤ Encodable.encode b := by
  let m := (t.image Encodable.encode).min' (h.image Encodable.encode)
  have hm : m ∈ t.image Encodable.encode :=
    Finset.min'_mem _ (h.image Encodable.encode)
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hm
  have hp : pick t h = a := by
    change (Encodable.decode m : Option K).getD 1 = a
    simp [← he, Encodable.encodek]
  rw [hp]
  refine ⟨ha, fun b hb => ?_⟩
  rw [he]
  exact Finset.min'_le (t.image Encodable.encode) _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)

def classify (s : Finset K) (d : K → ℕ) : Tag K :=
  if h : (s.erase 1).Nonempty then .exponential (pick _ h)
  else if 1 ∈ s ∧ 0 < d 1 then .polynomial else .constant

def ofTable {ι : Type*} (t : Search.Table K ι) : Tag K :=
  classify (Search.roots t) (Search.indices t)

private theorem sparse (s : Finset K) (h : ¬ (s.erase 1).Nonempty) :
    s = ∅ ∨ s = {1} := by
  have only_one (x : K) (hx : x ∈ s) : x = 1 := by
    by_contra hn
    exact h ⟨x, Finset.mem_erase.mpr ⟨hn, hx⟩⟩
  by_cases hs : 1 ∈ s
  · right
    ext x
    rw [Finset.mem_singleton]
    exact ⟨only_one x, fun he => he.symm ▸ hs⟩
  · left
    ext x
    constructor
    · intro hx
      exact (hs (only_one x hx ▸ hx)).elim
    · simp

theorem constant_iff (s : Finset K) (d : K → ℕ) :
    classify s d = .constant ↔ s = ∅ ∨ s = {1} ∧ d 1 = 0 := by
  by_cases h : (s.erase 1).Nonempty
  · have h0 : s ≠ ∅ := by rintro rfl; simp at h
    have h1 : s ≠ {1} := by rintro rfl; simp at h
    simp [classify, h, h0, h1]
  · rcases sparse s h with rfl | rfl
    · simp [classify]
    · by_cases hd : d 1 = 0
      · simp [classify, hd]
      · simp [classify, hd, Nat.pos_of_ne_zero hd]

theorem polynomial_iff (s : Finset K) (d : K → ℕ) :
    classify s d = .polynomial ↔ s = {1} ∧ 0 < d 1 := by
  by_cases h : (s.erase 1).Nonempty
  · have h1 : s ≠ {1} := by rintro rfl; simp at h
    simp [classify, h, h1]
  · rcases sparse s h with rfl | rfl
    · simp [classify]
    · by_cases hd : 0 < d 1 <;> simp [classify, hd]

theorem exponential_iff (s : Finset K) (d : K → ℕ) (a : K) :
    classify s d = .exponential a ↔
      a ∈ s ∧ a ≠ 1 ∧ ∀ b ∈ s, b ≠ 1 → Encodable.encode a ≤ Encodable.encode b := by
  by_cases h : (s.erase 1).Nonempty
  · rw [classify, dif_pos h, Tag.exponential.injEq]
    obtain ⟨hm, hmin⟩ := pick_spec _ h
    obtain ⟨hn, hs⟩ := Finset.mem_erase.mp hm
    constructor
    · rintro rfl
      exact ⟨hs, hn, fun b hb hb1 => hmin b (Finset.mem_erase.mpr ⟨hb1, hb⟩)⟩
    · rintro ⟨ha, ha1, hleast⟩
      apply Encodable.encode_injective
      exact le_antisymm (hmin a (Finset.mem_erase.mpr ⟨ha1, ha⟩)) (hleast _ hs hn)
  · rw [classify, dif_neg h]
    constructor
    · split <;> intro he <;> cases he
    · rintro ⟨ha, ha1, _⟩
      exact (h ⟨a, Finset.mem_erase.mpr ⟨ha1, ha⟩⟩).elim

theorem exists_exponential_iff (s : Finset K) (d : K → ℕ) :
    (∃ a, classify s d = .exponential a) ↔ ∃ a ∈ s, a ≠ 1 := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨hm, hn, _⟩ := (exponential_iff s d a).mp ha
    exact ⟨a, hm, hn⟩
  · rintro ⟨a, ha, hn⟩
    have h : (s.erase 1).Nonempty := ⟨a, Finset.mem_erase.mpr ⟨hn, ha⟩⟩
    exact ⟨pick _ h, by rw [classify, dif_pos h]⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [CharZero K]
  {A : Module.End K (ι → K)} {z : ι → K} {M r k : ℕ} (D : Data A z M r k)

/-- Recover an active index directly from the exponential tag. -/
def selected {a : K} (h : classify D.s D.d = .exponential a) : ↥D.s :=
  ⟨a, ((exponential_iff D.s D.d a).mp h).1⟩

theorem selected_infinite (hsep : Separated D.s) {a : K}
    (h : classify D.s D.d = .exponential a) :
    ¬ IsOfFinOrder (D.base (selected D h)) :=
  D.base_infinite hsep _ ((exponential_iff D.s D.d a).mp h).2.1

theorem orders (hsep : Separated D.s) :
    (∀ i j : ↥D.s, i ≠ j → ¬ IsOfFinOrder (D.base i / D.base j)) ∧
    (∀ i : ↥D.s, i.val ≠ 1 → ¬ IsOfFinOrder (D.base i)) :=
  ⟨D.ratio_infinite hsep, D.base_infinite hsep⟩

end Q472.FieldModel.Labels
