import Q472.Abelian.Formula
import Q472.Abelian.FormulaInputRings

/-!
Finite polynomial expressions for the input equations and local maps.
The same expression evaluates in the ground field and in the coordinate ring.
-/
namespace Q472.Abelian.FormulaInput

inductive Syntax (K ι : Type*) where
  | scalar : K → Syntax K ι
  | variableAt : ι → Syntax K ι
  | plus : Syntax K ι → Syntax K ι → Syntax K ι
  | times : Syntax K ι → Syntax K ι → Syntax K ι
  | power : Syntax K ι → ℕ → Syntax K ι

variable {K ι R L G : Type*} {d s : ℕ} [Field K] [CommRing R]
  [Algebra K R] [Field L] [Algebra K L]

def Syntax.eval (v : ι → R) : Syntax K ι → R
  | .scalar a => algebraMap K R a
  | .variableAt i => v i
  | .plus p q => p.eval v + q.eval v
  | .times p q => p.eval v * q.eval v
  | .power p n => p.eval v ^ n

theorem Syntax.specialize (e : R →ₐ[K] L) (v : ι → R) (p : Syntax K ι) :
    e (p.eval v) = p.eval (e ∘ v) := by
  induction p with
  | scalar a => exact e.commutes a
  | variableAt i => rfl
  | plus p q hp hq => rw [eval, map_add, hp, hq, eval]
  | times p q hp hq => rw [eval, map_mul, hp, hq, eval]
  | power p n hp => rw [eval, map_pow, hp, eval]

structure Piece (K ι : Type*) (d : ℕ) where
  guard : Syntax K ι
  out : Fin d → Syntax K ι

structure Input (K : Type*) (d s : ℕ) where
  equations : Fin s → Syntax K (Fin d)
  origin : Fin d → K
  subtraction : List (Piece K (Fin d ⊕ Fin d) d)

def Piece.eval (v : ι → R) (b : Piece K ι d) : R × (Fin d → R) :=
  (b.guard.eval v, fun i => (b.out i).eval v)

def Valid (rep : (Fin d → L) → G → Prop) (bs : List (Piece K ι d))
    (v : ι → L) (x : G) : Prop :=
  (∃ b ∈ bs, b.guard.eval v ≠ 0) ∧
  ∀ b ∈ bs, b.guard.eval v ≠ 0 → rep (fun i => (b.out i).eval v) x

theorem valid_specialize [AddCommGroup G] (rep : (Fin d → L) → G → Prop)
    (e : R →ₐ[K] L) (v : ι → R) (bs : List (Piece K ι d)) (x : G)
    (h : Valid rep bs (e ∘ v) x) :
    Formula.Correct e.toRingHom rep (bs.map (Piece.eval v)) x := by
  constructor
  · obtain ⟨b, hb, hne⟩ := h.1
    refine ⟨b.eval v, List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
    change e (b.guard.eval v) ≠ 0
    rwa [Syntax.specialize]
  · intro c hc hn
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    change e (b.guard.eval v) ≠ 0 at hn
    rw [Syntax.specialize] at hn
    change rep (fun i => e ((b.out i).eval v)) x
    simp only [Syntax.specialize]
    exact h.2 b hb hn

def sub (P : Input K d s) (u v : Fin d → R) :=
  P.subtraction.map (Piece.eval (Sum.elim u v))

def Subtraction [AddCommGroup G] (P : Input K d s) (rep : (Fin d → L) → G → Prop) : Prop :=
  ∀ {u v x y}, rep u x → rep v y → Valid rep P.subtraction (Sum.elim u v) (x - y)

theorem sub_correct [AddCommGroup G] (P : Input K d s) (rep : (Fin d → L) → G → Prop)
    (e : R →ₐ[K] L) (h : Subtraction P rep) :
    Formula.SubCorrect e.toRingHom rep (sub P) := by
  intro u v x y hx hy
  have eq : e ∘ Sum.elim u v = Sum.elim (e ∘ u) (e ∘ v) := by
    funext i
    cases i <;> rfl
  apply valid_specialize rep e (Sum.elim u v) P.subtraction (x - y)
  rw [eq]
  exact h hx hy

def selectPiece [DecidableEq K] (v : ι → K) : List (Piece K ι d) → (Fin d → K)
  | [] => 0
  | b :: bs => if b.guard.eval v = 0 then selectPiece v bs else fun i => (b.out i).eval v

theorem selectPiece_spec [DecidableEq K] {rep : (Fin d → K) → G → Prop}
    {bs : List (Piece K ι d)} {v : ι → K} {x : G} (h : Valid rep bs v x) :
    rep (selectPiece v bs) x := by
  induction bs with
  | nil =>
    obtain ⟨b, hb, _⟩ := h.1
    simp at hb
  | cons b bs ih =>
    rw [selectPiece]
    split
    · rename_i hz
      apply ih
      refine ⟨?_, fun c hc => h.2 c (List.mem_cons_of_mem _ hc)⟩
      obtain ⟨c, hc, hn⟩ := h.1
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (hn hz).elim
      · exact ⟨c, hc, hn⟩
    · exact h.2 b (by simp) (by assumption)

end Q472.Abelian.FormulaInput
