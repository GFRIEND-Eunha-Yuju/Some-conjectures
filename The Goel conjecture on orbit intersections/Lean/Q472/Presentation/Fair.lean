import Q472.Geometry.Stable

/-!
Fair enumeration of the stable subgroup certificates in Section 5.
At budget b we try each depth up to b. At each depth the two searches
over integer tables are independent, so we filter each side before
forming pairs. No basis for the ambient rational point group is needed.
-/

namespace Q472.Presentation.Fair

open Q472.Geometry.Stable

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

abbrev Table (s : Finset G) (b : ℕ) :=
  ↥s → ↥s → ↥(Finset.Icc (-(b : ℤ)) (b : ℤ))

def coefficients {s : Finset G} {b : ℕ} (c : Table s b) : ↥s → ↥s → ℤ :=
  fun x y => (c x y).val

def tables (s : Finset G) (φ : G →+ G) (b : ℕ) : Finset (Table s b) :=
  Finset.univ.filter fun c => Certificate s φ (coefficients c)

theorem mem_tables {s : Finset G} {φ : G →+ G} {b : ℕ} {c : Table s b} :
    c ∈ tables s φ b ↔ Certificate s φ (coefficients c) := by
  simp only [tables, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every given successful table occurs at all sufficiently large budgets.
The suprema use zero for the empty table. -/
theorem eventually_mem_tables {s : Finset G} {φ : G →+ G} {c : ↥s → ↥s → ℤ}
    (hc : Certificate s φ c) :
    ∃ B : ℕ, ∀ b ≥ B, ∃ d ∈ tables s φ b, coefficients d = c := by
  let magnitude (p : ↥s × ↥s) := (c p.1 p.2).toNat + (-(c p.1 p.2)).toNat
  refine ⟨Finset.univ.sup magnitude, ?_⟩
  intro b hb
  have bound (x y : ↥s) : c x y ∈ Finset.Icc (-(b : ℤ)) (b : ℤ) := by
    have h : magnitude (x, y) ≤ b :=
      le_trans (Finset.le_sup (f := magnitude) (Finset.mem_univ (x, y))) hb
    change (c x y).toNat + (-(c x y)).toNat ≤ b at h
    rw [Finset.mem_Icc]
    omega
  exact ⟨fun x y => ⟨c x y, bound x y⟩, mem_tables.mpr hc, rfl⟩

variable (φ ψ : G →+ G) (seed : Finset G)

/-- Retain the depth and both bounded tables, including their common index set. -/
def search (b : ℕ) :
    Finset (Σ n : ℕ, Table (stages φ ψ seed n) b × Table (stages φ ψ seed n) b) :=
  (Finset.range (b + 1)).sigma fun n =>
    (tables (stages φ ψ seed n) φ b).product (tables (stages φ ψ seed n) ψ b)

theorem mem_search {b n : ℕ} {c d : Table (stages φ ψ seed n) b} :
    ⟨n, c, d⟩ ∈ search φ ψ seed b ↔
      n ≤ b ∧ Certificate (stages φ ψ seed n) φ (coefficients c) ∧
        Certificate (stages φ ψ seed n) ψ (coefficients d) := by
  simp only [search, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hn, h⟩
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp h
    exact ⟨hn, mem_tables.mp hc, mem_tables.mp hd⟩
  · rintro ⟨hn, hc, hd⟩
    exact ⟨hn, Finset.mem_product.mpr ⟨mem_tables.mpr hc, mem_tables.mpr hd⟩⟩

theorem eventually_nonempty [IsNoetherian ℤ G] :
    ∃ B : ℕ, ∀ b ≥ B, (search φ ψ seed b).Nonempty := by
  obtain ⟨n, ⟨c, hc⟩, ⟨d, hd⟩⟩ := exists_certificate φ ψ seed
  obtain ⟨C, hC⟩ := eventually_mem_tables hc
  obtain ⟨D, hD⟩ := eventually_mem_tables hd
  refine ⟨max n (max C D), ?_⟩
  intro b hb
  obtain ⟨hn, hCD⟩ := max_le_iff.mp hb
  obtain ⟨hCb, hDb⟩ := max_le_iff.mp hCD
  obtain ⟨c', hc', _⟩ := hC b hCb
  obtain ⟨d', hd', _⟩ := hD b hDb
  exact ⟨⟨n, c', d'⟩, (mem_search φ ψ seed).mpr
    ⟨hn, mem_tables.mp hc', mem_tables.mp hd'⟩⟩

theorem exists_success [IsNoetherian ℤ G] : ∃ b, 0 < (search φ ψ seed b).card := by
  obtain ⟨B, hB⟩ := eventually_nonempty φ ψ seed
  exact ⟨B, Finset.card_pos.mpr (hB B le_rfl)⟩

/-- The unbounded search is justified by the Noetherian termination proof. -/
def firstBudget [IsNoetherian ℤ G] : ℕ :=
  Nat.find (exists_success φ ψ seed)

theorem firstBudget_spec [IsNoetherian ℤ G] :
    (search φ ψ seed (firstBudget φ ψ seed)).Nonempty :=
  Finset.card_pos.mp (Nat.find_spec (exists_success φ ψ seed))

theorem firstBudget_minimal [IsNoetherian ℤ G] {b : ℕ}
    (h : (search φ ψ seed b).Nonempty) : firstBudget φ ψ seed ≤ b :=
  Nat.find_min' (exists_success φ ψ seed) (Finset.card_pos.mpr h)

theorem search_orbits {b n : ℕ} {c d : Table (stages φ ψ seed n) b}
    (h : ⟨n, c, d⟩ ∈ search φ ψ seed b)
    {p q t u : G} (hp : p ∈ seed) (hq : q ∈ seed) (ht : t ∈ seed) (hu : u ∈ seed)
    (i j : ℕ) :
    (fun x => φ x + t)^[i] p ∈ generated (stages φ ψ seed n) ∧
    (fun x => ψ x + u)^[j] q ∈ generated (stages φ ψ seed n) := by
  obtain ⟨_, hc, hd⟩ := (mem_search φ ψ seed).mp h
  exact both_orbits_mem φ ψ seed hc hd hp hq ht hu i j

end Q472.Presentation.Fair
