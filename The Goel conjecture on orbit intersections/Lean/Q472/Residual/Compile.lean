import Q472.Residual.Affine
import Q472.Residual.Coordinates

/-!
# Vector polynomial equations on an integer line

The executable functions use explicit rational coordinates. The existence
theorems work for an arbitrary vector space by restricting to the finitely
many rational coordinates needed for the two lists of coefficients.
-/

namespace Q472.Residual.Compile

open Q472.Decision.Solver

/-- Substitute the two affine arguments, subtract, then clear denominators. -/
def polynomial (p q : List ℚ) (a b c d : ℤ) : List ℤ :=
  Clear.coeffs (Affine.difference p q a b c d)

theorem polynomial_iff (p q : List ℚ) (a b c d t : ℤ) :
    horner (polynomial p q a b c d) t = 0 ↔
      Clear.eval p (a + b * t) = Clear.eval q (c + d * t) := by
  unfold polynomial
  rw [Clear.coeffs_iff, Affine.difference_iff]

variable {I J V : Type*} [AddCommGroup V]

/-- Each index is a matched pair. A pair has its own list of coordinates. -/
def equations (indices : List I) (p q : I → List V)
    (fs : I → List (V →+ ℚ)) (a b c d : ℤ) : List (List ℤ) :=
  indices.flatMap fun i => (fs i).map fun (f : V →+ ℚ) =>
    polynomial ((p i).map f) ((q i).map f) a b c d

def line (indices : List I) (p q : I → List V)
    (fs : I → List (V →+ ℚ)) (a b c d : ℤ) : Line :=
  ⟨a, b, c, d, equations indices p q fs a b c d⟩

/-- Coordinates need only separate the evaluations of the given two lists. -/
def Separates (p q : I → List V) (fs : I → List (V →+ ℚ)) : Prop :=
  ∀ i, ∀ n m : ℤ, (∀ f ∈ fs i, f (Vector.eval (p i) n) = f (Vector.eval (q i) m)) ↔
    Vector.eval (p i) n = Vector.eval (q i) m

theorem equations_iff (indices : List I) (p q : I → List V)
    (fs : I → List (V →+ ℚ)) (a b c d t : ℤ)
    (hall : ∀ i, i ∈ indices) (hfs : Separates p q fs) :
    (∀ e ∈ equations indices p q fs a b c d, horner e t = 0) ↔
      ∀ i, Vector.eval (p i) (a + b * t) = Vector.eval (q i) (c + d * t) := by
  unfold equations
  constructor
  · intro hz i
    apply (hfs i _ _).mp
    intro f hf
    rw [← Vector.read_eval, ← Vector.read_eval, ← polynomial_iff]
    exact hz _ (List.mem_flatMap.mpr ⟨i, hall i, List.mem_map.mpr ⟨f, hf, rfl⟩⟩)
  · intro he e hem
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hi
    rw [polynomial_iff, Vector.read_eval, Vector.read_eval]
    exact (hfs i _ _).mpr (he i) f hf

theorem accepts_iff (indices : List I) (p q : I → List V)
    (fs : I → List (V →+ ℚ)) (a b c d t : ℤ)
    (hall : ∀ i, i ∈ indices) (hfs : Separates p q fs) :
    (line indices p q fs a b c d).accepts t ↔
      0 ≤ a + b * t ∧ 0 ≤ c + d * t ∧
      ∀ i, Vector.eval (p i) (a + b * t) = Vector.eval (q i) (c + d * t) := by
  simp only [Line.accepts, line, equations_iff indices p q fs a b c d t hall hfs]

/-- The coefficient lists themselves guarantee that finite readers exist. -/
theorem exists_equations [Finite I] [Module ℚ V] (p q : I → List V) (a b c d : ℤ) :
    ∃ eqs : List (List ℤ), ∀ t : ℤ, (∀ e ∈ eqs, horner e t = 0) ↔
      ∀ i, Vector.eval (p i) (a + b * t) = Vector.eval (q i) (c + d * t) := by
  classical
  let _ := Fintype.ofFinite I
  choose fs hfs using fun i => Coordinates.exists_readers (p i) (q i)
  exact ⟨equations Finset.univ.toList p q fs a b c d,
    fun t => equations_iff Finset.univ.toList p q fs a b c d t (fun i => by simp) hfs⟩

/-- Specialization to the fixed-ratio vector constraints of a matching.
The line supplies the multiplicative equations, with the nonnegative
parameters tested separately by Line.accepts. -/
theorem exists_matched [Finite I] [Module ℂ V]
    (e : I ≃ J) (r : I → ℂ) (x : I → ℕ → V) (y : J → ℕ → V)
    (hx : ∀ i, ∃ p : List V, ∀ n : ℕ, Vector.eval p n = x i n)
    (hy : ∀ j, ∃ p : List V, ∀ m : ℕ, Vector.eval p m = y j m)
    (a b c d : ℤ) :
    ∃ eqs : List (List ℤ), ∀ (t : ℤ) (n m : ℕ), a + b * t = n → c + d * t = m →
      ((∀ p ∈ eqs, horner p t = 0) ↔ ∀ i, r i • x i n = y (e i) m) := by
  classical
  let _ : Module ℚ V := Module.compHom V (algebraMap ℚ ℂ)
  choose p hp using hx
  choose q hq using hy
  obtain ⟨eqs, heqs⟩ := exists_equations
    (fun i => (p i).map (fun v => r i • v)) (fun i => q (e i)) a b c d
  refine ⟨eqs, ?_⟩
  intro t n m hn hm
  rw [heqs t, hn, hm]
  exact forall_congr' fun i => by rw [Vector.smul_eval, hp i n, hq (e i) m]

end Q472.Residual.Compile
