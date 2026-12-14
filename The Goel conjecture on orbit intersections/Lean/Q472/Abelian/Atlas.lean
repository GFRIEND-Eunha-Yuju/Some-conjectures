import Q472.Abelian.Chart
import Q472.Abelian.Projective

/-!
Rational division by an integer at least two.  For each target the
projective formulas determine all charts and all equations.  The proof
of finiteness for each quotient is used only for termination.
-/

namespace Q472.Abelian.Atlas

open Q472.Presentation

structure Input (R S K G : Type*) [CommRing R] [CommRing S] [Field K]
    [AddCommGroup G] [Algebra K S] (d s : ℕ) where
  D : Projective.Data R S d s
  M : Projective.Model D K G
  finite : ∀ (m : ℕ), 2 ≤ m → ∀ (i : Fin d) (b : R × (Fin d → R)),
    b ∈ Projective.branches D m →
      Module.Finite K (S ⧸ Ideal.span (Set.range (Projective.system D i b)))
  coord : Fin (d + 1) → S
  ev : (Fin (d + 1) → K) → S →ₐ[K] K
  on_coord : ∀ v i, ev v (coord i) = v i
  agree : ∀ v p, ev v p = M.evAux v p
  read : (Fin d → K) → G
  read_spec : ∀ w x, M.rep w x → read w = x

variable {R S K G : Type*} [CommRing R] [CommRing S] [Field K] [AddCommGroup G]
  [Algebra K S] [Encodable S] [DecidableEq S] [DecidableEq K] {d s : ℕ}

section Target

variable (codes : Chart.Codes K S) (P : Input R S K G d s) (m : ℕ) (hm : 2 ≤ m)

def piece (i : Fin d) (b : {b // b ∈ Projective.branches P.D m}) : Chart.Piece K G :=
  Chart.ofFinite codes (Projective.system P.D i b.val) (P.finite m hm i b.val b.property)
    P.coord P.ev P.on_coord (fun v => P.read (Fin.tail v))

def atlas : List (Chart.Piece K G) :=
  (List.finRange d).flatMap fun i =>
    (Projective.branches P.D m).attach.map (piece codes P m hm i)

theorem piece_iff (i : Fin d) (b : {b // b ∈ Projective.branches P.D m}) (x : G) :
    (∃ v, (piece codes P m hm i b).test v = true ∧
      (piece codes P m hm i b).readPoint v = x) ↔
    ∃ v : Fin (d + 1) → K,
      (∀ a, P.M.evAux v (Projective.system P.D i b.val a) = 0) ∧
      P.M.rep (Fin.tail v) x := by
  change (∃ v : Fin (d + 1) → K,
    decide (∀ a, P.ev v (Projective.system P.D i b.val a) = 0) = true ∧
    P.read (Fin.tail v) = x) ↔ _
  simp only [decide_eq_true_eq, P.agree]
  constructor
  · rintro ⟨v, hv, hx⟩
    obtain ⟨_, _, _, y, hy, _⟩ :=
      (Projective.solution_iff P.M m i b.val b.property v).mp hv
    have he : y = x := (P.read_spec _ y hy).symm.trans hx
    exact ⟨v, hv, he ▸ hy⟩
  · rintro ⟨v, hv, hx⟩
    exact ⟨v, hv, P.read_spec _ x hx⟩

theorem atlas_iff (x : G) :
    (∃ c ∈ atlas codes P m hm, ∃ v, c.test v = true ∧ c.readPoint v = x) ↔
      m • x = P.M.target := by
  refine Iff.trans ?_ (Projective.covered P.M m x)
  constructor
  · rintro ⟨c, hc, hv⟩
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
    exact ⟨i, b.val, b.property, (piece_iff codes P m hm i b x).mp hv⟩
  · rintro ⟨i, b, hb, hv⟩
    refine ⟨piece codes P m hm i ⟨b, hb⟩, ?_,
      (piece_iff codes P m hm i ⟨b, hb⟩ x).mpr hv⟩
    exact List.mem_flatMap.mpr ⟨i, by simp,
      List.mem_map.mpr ⟨⟨b, hb⟩, by simp, rfl⟩⟩

end Target

/-- Use the target's chart and local formulas to perform both division tests. -/
def fibreTests [DecidableEq G] (codes : Chart.Codes K S) (roots : Polynomial K → List K)
    (correct : ∀ p : Polynomial K, p ≠ 0 → ∀ a : K, a ∈ roots p ↔ p.eval a = 0)
    (family : G → Input R S K G d s) (targets : ∀ x, (family x).M.target = x) :
    FibreTests G :=
  Chart.fibreTests roots (fun m hm x => atlas codes (family x) m hm)
    (fun m hm x y => (atlas_iff codes (family x) m hm y).trans (by rw [targets x]))
    correct

end Q472.Abelian.Atlas
