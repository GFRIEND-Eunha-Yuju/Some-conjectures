import Q474.Geometry.DescentProgram
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps

/-! Descent on a list of equations. Splitting requires two non-members of
the radical whose product lies in it. A bound on a principal open requires
only the non-membership of its defining equation and a bound there. -/

namespace Q474.Geometry

variable {C R F : Type*} [CommRing R] [Field F]

noncomputable def nodeRadical (p : C → R) (s : List C) : Ideal R :=
  (Ideal.span (p '' {c | c ∈ s})).radical

def nodeHit (p : C → R) (z : ℕ → R →+* F) (s : List C) (m : ℕ) : Prop :=
  ∀ c ∈ s, z m (p c) = 0

theorem nodeHit.radical {p : C → R} {z : ℕ → R →+* F} {s : List C} {m : ℕ}
    (h : nodeHit p z s m) {f : R} (hf : f ∈ nodeRadical p s) : z m f = 0 := by
  have hk : Ideal.span (p '' {c | c ∈ s}) ≤ RingHom.ker (z m) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨c, hc, rfl⟩
    exact RingHom.mem_ker.mpr (h c hc)
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hf
  have hz := RingHom.mem_ker.mp (hk hn)
  rw [map_pow] at hz
  exact eq_zero_of_pow_eq_zero hz

theorem nodeRadical_cons (p : C → R) (s : List C) (c : C)
    (hc : p c ∉ nodeRadical p s) : nodeRadical p s < nodeRadical p (c :: s) := by
  apply lt_of_le_not_ge
  · apply Ideal.radical_mono
    apply Ideal.span_mono
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨d, List.mem_cons_of_mem _ hd, rfl⟩
  · intro h
    exact hc (h (Ideal.le_radical (Ideal.subset_span ⟨c, List.mem_cons_self, rfl⟩)))

/-- The three branches are tested independently. A successful principal-open
certificate can be used even before a decision of primality. -/
def nodeBranch (p : C → R) (z : ℕ → R →+* F) (s : List C)
    (b : ℕ) (children : List (List C)) : Prop :=
  (nodeRadical p s = ⊤ ∧ children = []) ∨
  (∃ c d, p c ∉ nodeRadical p s ∧ p d ∉ nodeRadical p s ∧
    p c * p d ∈ nodeRadical p s ∧ children = [c :: s, d :: s]) ∨
  (∃ c, p c ∉ nodeRadical p s ∧ children = [c :: s] ∧
    ∀ m, nodeHit p z s m → z m (p c) ≠ 0 → m ≤ b)

theorem nodeBranch.decrease {p : C → R} {z : ℕ → R →+* F} {s : List C}
    {b : ℕ} {children : List (List C)} (h : nodeBranch p z s b children) :
    ∀ t ∈ children, nodeRadical p s < nodeRadical p t := by
  rcases h with ⟨_, rfl⟩ | ⟨c, d, hc, hd, _, rfl⟩ | ⟨c, hc, rfl, _⟩
  · simp
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact nodeRadical_cons p s c hc
    · exact nodeRadical_cons p s d hd
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact nodeRadical_cons p s c hc

theorem nodeBranch.cover {p : C → R} {z : ℕ → R →+* F} {s : List C}
    {b : ℕ} {children : List (List C)} (h : nodeBranch p z s b children)
    (m : ℕ) (hm : nodeHit p z s m) (hb : b < m) :
    ∃ t ∈ children, nodeHit p z t m := by
  have cons (c : C) (hc : z m (p c) = 0) : nodeHit p z (c :: s) m := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | h'
    · exact hc
    · exact hm _ h'
  rcases h with ⟨he, _⟩ | ⟨c, d, _, _, hcd, rfl⟩ | ⟨c, _, rfl, hcut⟩
  · have h1 := hm.radical (f := 1) (by rw [he]; exact Submodule.mem_top)
    exact (one_ne_zero ((map_one _).symm.trans h1)).elim
  · have hz := hm.radical hcd
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with hc | hd
    · exact ⟨_, List.mem_cons_self, cons c hc⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, cons d hd⟩
  · exact ⟨_, List.mem_cons_self, cons c (not_ne_iff.mp fun hn => hb.not_ge (hcut m hm hn))⟩

theorem idealDescent_correct [IsNoetherianRing R]
    (p : C → R) (z : ℕ → R →+* F) (step : List C →. (ℕ × List (List C)))
    (h : ∀ s, nodeRadical p s ≠ ⊥ →
      ∃ b children, (b, children) ∈ step s ∧ nodeBranch p z s b children)
    (s : List C) (hs : nodeRadical p s ≠ ⊥) :
    ∃ u ∈ descentRun step s, ∀ m, nodeHit p z s m → m ≤ u := by
  let _ : WellFoundedGT (Ideal R) := inferInstanceAs (WellFoundedGT (Submodule R R))
  refine descentRun_correct step (fun t => OrderDual.toDual (nodeRadical p t))
    (fun t => nodeRadical p t ≠ ⊥) (nodeHit p z) ?_ s hs
  intro t ht
  obtain ⟨b, children, hstep, hbranch⟩ := h t ht
  refine ⟨b, children, hstep, ?_, hbranch.cover⟩
  intro u hu
  have hd := hbranch.decrease u hu
  exact ⟨ne_bot_of_gt hd, hd⟩

end Q474.Geometry
