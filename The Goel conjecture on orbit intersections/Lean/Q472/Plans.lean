import Q472.Lattice.Decision
import Q472.Recovery

namespace Q472.Plans
open Decision.Solver
variable {ι : Type*}

def square (bound comparison cutoff : ℕ) : ℕ :=
  max bound (max cutoff (comparison * (cutoff + 1))) + 1

theorem outside {n m bound comparison cutoff : ℕ}
    (hn : n ≤ comparison * (m + 1)) (hm : m ≤ comparison * (n + 1))
    (h : square bound comparison cutoff ≤ max n m) :
    bound < max n m ∧ cutoff < n ∧ cutoff < m := by
  unfold square at h
  refine ⟨by omega, ?_, ?_⟩
  · by_contra! hu
    have hsmall : m ≤ comparison * (cutoff + 1) :=
      hm.trans (Nat.mul_le_mul_left comparison (Nat.add_le_add_right hu 1))
    omega
  · by_contra! hu
    have hsmall : n ≤ comparison * (cutoff + 1) :=
      hn.trans (Nat.mul_le_mul_left comparison (Nat.add_le_add_right hu 1))
    omega

def plan (bound comparison cutoff : ℕ) (cases : List ι)
    (ws : ι → List Lattice.Constraint)
    (residual : ι → Lattice.Line → List (List ℤ)) : Plan where
  square := square bound comparison cutoff
  rows := []
  cols := []
  lines := cases.flatMap fun e => Lattice.Decision.compile (ws e) (residual e)

theorem valid (test : ℕ → ℕ → Bool) (bound comparison cutoff : ℕ)
    (cases : List ι) (ws : ι → List Lattice.Constraint)
    (residual : ι → Lattice.Line → List (List ℤ))
    (P : ι → ℤ → ℤ → Prop)
    (free : ∀ e ∈ cases, ∃ w ∈ ws e, w.modulus = 0 ∧ (w.a ≠ 0 ∨ w.b ≠ 0))
    (horner_spec : ∀ e ∈ cases, ∀ s, Lattice.solve (ws e) = some s → ∀ t,
      (∀ p ∈ residual e s, horner p t = 0) ↔ P e (s.x t) (s.y t))
    (compare : ∀ n m, test n m = true →
      n ≤ comparison * (m + 1) ∧ m ≤ comparison * (n + 1))
    (back : ∀ e ∈ cases, ∀ n m : ℕ, (∀ w ∈ ws e, w.Holds n m) → P e n m →
      test n m = true)
    (forward : ∀ n m, test n m = true → bound < max n m → cutoff < n → cutoff < m →
      ∃ e ∈ cases, (∀ w ∈ ws e, w.Holds n m) ∧ P e n m) :
    Valid test (plan bound comparison cutoff cases ws residual) := by
  constructor
  · intro n h
    simp [plan] at h
  · intro m h
    simp [plan] at h
  · intro l hl t ht
    obtain ⟨e,he,hl'⟩ := List.mem_flatMap.mp hl
    have hr := (Lattice.Decision.compile_iff (ws e) (residual e) (P e)
      (free e he) (horner_spec e he) (l.a + l.b*t) (l.c + l.d*t)).mp
      ⟨l,hl',t,rfl,rfl,ht.2.2⟩
    apply back e he
    · rw [Int.toNat_of_nonneg ht.1, Int.toNat_of_nonneg ht.2.1]
      exact hr.1
    · rw [Int.toNat_of_nonneg ht.1, Int.toNat_of_nonneg ht.2.1]
      exact hr.2
  · intro n m hhit hbig _ _
    obtain ⟨hn,hm⟩ := compare n m hhit
    obtain ⟨hb,h1,h2⟩ := outside (bound := bound) (cutoff := cutoff) hn hm hbig
    obtain ⟨e,he,hws,hp⟩ := forward n m hhit hb h1 h2
    obtain ⟨l,hl,t,ha,hc,heq⟩ := (Lattice.Decision.compile_iff (ws e)
      (residual e) (P e) (free e he) (horner_spec e he) n m).mpr ⟨hws,hp⟩
    exact ⟨l, List.mem_flatMap.mpr ⟨e,he,hl⟩,t,ha,hc,heq⟩

end Q472.Plans

