import Mathlib

/-! Iteration on the domain of a partial map, including the intermediate
steps of each block used in a residue class. -/

namespace Q476.Algo

variable {X : Type*}

/-- Stop at the first undefined step, with no choice of a replacement point. -/
def partialIterate (f : X → Option X) : ℕ → X → Option X
  | 0, P => some P
  | n + 1, P =>
    match f P with
    | none => none
    | some Q => partialIterate f n Q

theorem partialIterate_one (f : X → Option X) (P : X) :
    partialIterate f 1 P = f P := by
  cases h : f P <;> simp [partialIterate, h]

theorem partialIterate_add (f : X → Option X) (i j : ℕ) (P : X) :
    partialIterate f (i + j) P = (partialIterate f i P).bind (partialIterate f j) := by
  induction i generalizing P with
  | zero => simp [partialIterate]
  | succ i ih =>
    cases h : f P with
    | none => simp [Nat.succ_add, partialIterate, h]
    | some Q => simpa only [Nat.succ_add, partialIterate, h] using ih Q

theorem partialIterate_blocks (f : X → Option X) (k m : ℕ) (P : X) :
    partialIterate (partialIterate f k) m P = partialIterate f (k * m) P := by
  induction m generalizing P with
  | zero => rfl
  | succ m ih =>
    have one : partialIterate (partialIterate f k) 1 = partialIterate f k :=
      funext (partialIterate_one (partialIterate f k))
    rw [Nat.mul_succ, partialIterate_add (partialIterate f k) m 1 P,
      partialIterate_add f (k * m) k P, ih P, one]

theorem partialIterate_prefix (f : X → Option X) (P Q : X) (i j : ℕ)
    (defined : partialIterate f (i + j) P = some Q) :
    ∃ R, partialIterate f i P = some R ∧ partialIterate f j R = some Q := by
  rw [partialIterate_add] at defined
  cases h : partialIterate f i P with
  | none => simp [h] at defined
  | some R =>
    rw [h] at defined
    exact ⟨R, rfl, defined⟩

def OrbitDefined (f : X → Option X) (P : X) : Prop :=
  ∀ n : ℕ, (partialIterate f n P).isSome = true

/-- The promise is a proof argument and supplies no point data at run time. -/
def orbitPoint (f : X → Option X) (P : X) (h : OrbitDefined f P) (n : ℕ) : X :=
  (partialIterate f n P).get (h n)

theorem partialIterate_orbitPoint (f : X → Option X) (P : X) (h : OrbitDefined f P)
    (n : ℕ) : partialIterate f n P = some (orbitPoint f P h n) :=
  (Option.some_get (x := partialIterate f n P) (h n)).symm

theorem orbitPoint_zero (f : X → Option X) (P : X) (h : OrbitDefined f P) :
    orbitPoint f P h 0 = P := rfl

theorem orbitPoint_iterate (f : X → Option X) (P : X) (h : OrbitDefined f P) (i j : ℕ) :
    partialIterate f j (orbitPoint f P h i) = some (orbitPoint f P h (i + j)) := by
  have heq := partialIterate_add f i j P
  rw [partialIterate_orbitPoint f P h (i + j), partialIterate_orbitPoint f P h i] at heq
  exact heq.symm

theorem orbitPoint_next (f : X → Option X) (P : X) (h : OrbitDefined f P) (i : ℕ) :
    f (orbitPoint f P h i) = some (orbitPoint f P h (i + 1)) := by
  simpa only [partialIterate_one] using orbitPoint_iterate f P h i 1

theorem orbitPoint_step (f : X → Option X) (P : X) (h : OrbitDefined f P) (i j : ℕ)
    (heq : orbitPoint f P h i = orbitPoint f P h j) :
    orbitPoint f P h (i + 1) = orbitPoint f P h (j + 1) := by
  apply Option.some.inj
  rw [← orbitPoint_next f P h i, ← orbitPoint_next f P h j, heq]

theorem orbitDefined_iff_exists (f : X → Option X) (P : X) :
    OrbitDefined f P ↔ ∃ x : ℕ → X, x 0 = P ∧ ∀ i, f (x i) = some (x (i + 1)) := by
  constructor
  · intro h
    exact ⟨orbitPoint f P h, orbitPoint_zero f P h, orbitPoint_next f P h⟩
  · rintro ⟨x, hx, step⟩ n
    refine Option.isSome_iff_exists.mpr ⟨x n, ?_⟩
    induction n with
    | zero => simp only [partialIterate, hx]
    | succ n ih =>
      rw [partialIterate_add f n 1, ih]
      change partialIterate f 1 (x n) = some (x (n + 1))
      rw [partialIterate_one, step]

theorem orbitPoint_residue_next (f : X → Option X) (P : X) (h : OrbitDefined f P)
    (k r m : ℕ) : partialIterate f k (orbitPoint f P h (k * m + r)) =
      some (orbitPoint f P h (k * (m + 1) + r)) := by
  rw [Nat.mul_succ, Nat.add_right_comm (k * m) k r]
  exact orbitPoint_iterate f P h (k * m + r) k

theorem partialIterate_residue (f : X → Option X) (P : X) (h : OrbitDefined f P)
    (k r m : ℕ) : partialIterate (partialIterate f k) m (orbitPoint f P h r) =
      some (orbitPoint f P h (k * m + r)) := by
  rw [partialIterate_blocks, Nat.add_comm (k * m) r]
  exact orbitPoint_iterate f P h r (k * m)

theorem orbitPoint_residue_defined (f : X → Option X) (P : X) (h : OrbitDefined f P)
    (k r : ℕ) : OrbitDefined (partialIterate f k) (orbitPoint f P h r) :=
  fun m => Option.isSome_iff_exists.mpr ⟨_, partialIterate_residue f P h k r m⟩

theorem orbitPoint_residue (f : X → Option X) (P : X) (h : OrbitDefined f P)
    (k r m : ℕ) :
    orbitPoint (partialIterate f k) (orbitPoint f P h r) (orbitPoint_residue_defined f P h k r) m =
      orbitPoint f P h (k * m + r) := by
  apply Option.some.inj
  exact (partialIterate_orbitPoint _ _ (orbitPoint_residue_defined f P h k r) m).symm.trans
    (partialIterate_residue f P h k r m)

theorem orbitPoint_hit_iff (f : X → Option X) (P : X) (h : OrbitDefined f P)
    (hit : X → Bool) (n : ℕ) :
    hit (orbitPoint f P h n) = true ↔ ∃ Q, partialIterate f n P = some Q ∧ hit Q = true := by
  rw [partialIterate_orbitPoint f P h n]
  simp

/-- The left side uses the progression list interface of the discrete solver. -/
theorem orbitPoint_output_iff (f : X → Option X) (P : X) (h : OrbitDefined f P)
    (hit : X → Bool) (a : List (ℕ × ℕ)) (n : ℕ) :
    ((∃ p ∈ a, ∃ t : ℕ, n = p.1 + p.2 * t) ↔ hit (orbitPoint f P h n) = true) ↔
    ((∃ p ∈ a, ∃ t : ℕ, n = p.1 + p.2 * t) ↔
      ∃ Q, partialIterate f n P = some Q ∧ hit Q = true) := by
  rw [orbitPoint_hit_iff f P h hit n]

end Q476.Algo
