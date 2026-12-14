import Q472.Abelian.FormulaInput
import Q472.Abelian.Coordinates

namespace Q472.Abelian.FormulaInput
variable {K R S L G B : Type*} [Field K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] [Field L] [Algebra K L] [AddCommGroup G]
  [AddCommGroup B] {d s : ℕ}

/-- Geometric meaning of the equations, the origin, and the subtraction atlas.
All conditions concern individual points over the given field. -/
structure Meaning (P : Input K d s) (L G : Type*) [Field L] [Algebra K L]
    [AddCommGroup G] where
  rep : (Fin d → L) → G → Prop
  nonzero : ∀ {w x}, rep w x → ∃ i, w i ≠ 0
  scale : ∀ {w x}, rep w x → ∀ c : L, c ≠ 0 → rep (fun i => c * w i) x
  projective : ∀ {u v x y}, rep u x → rep v y →
    (x = y ↔ ∃ c : L, c ≠ 0 ∧ ∀ i, u i = c * v i)
  equations : ∀ w : Fin d → L, (∃ i, w i ≠ 0) →
    ((∀ j, (P.equations j).eval w = 0) ↔ ∃ x, rep w x)
  cover : ∀ x, ∃ w, rep w x
  origin : rep (algebraMap K L ∘ P.origin) 0
  subtraction : Subtraction P rep

variable {P : Input K d s}

theorem Meaning.unique (M : Meaning P L G) {w x y} (hx : M.rep w x)
    (hy : M.rep w y) : x = y :=
  (M.projective hx hy).mpr ⟨1, one_ne_zero, fun _ => (one_mul _).symm⟩

theorem Meaning.normalized (M : Meaning P L G) (x : G) :
    ∃ (i : Fin d) (w : Fin d → L), w i = 1 ∧ M.rep w x := by
  obtain ⟨w, hw⟩ := M.cover x
  obtain ⟨i, hi⟩ := M.nonzero hw
  exact ⟨i, _, inv_mul_cancel₀ hi, M.scale hw _ (inv_ne_zero hi)⟩

variable (A : Rings K R S d)

/-- Compile the equations and subtraction expressions into the small
polynomial ring. The auxiliary variable is introduced only in the large ring. -/
def data (P : Input K d s) (y : Fin d → K) (j : Fin d) : Projective.Data R S d s where
  incl := A.incl
  X := A.X
  z := A.z
  F i := (P.equations i).eval A.X
  O := algebraMap K R ∘ P.origin
  sub := sub P
  Y := algebraMap K R ∘ y
  j := j

def projectiveModel (M : Meaning P L G)
    (base : (Fin d → L) → R →ₐ[K] L)
    (aux : (Fin (d+1) → L) → S →ₐ[K] L)
    (restrict : ∀ v r, aux v (A.incl r) = base (Fin.tail v) r)
    (aux_z : ∀ v, aux v A.z = v 0) (base_X : ∀ v i, base v (A.X i) = v i)
    (y : Fin d → K) (j : Fin d) (hj : y j ≠ 0)
    (x : G) (hx : M.rep (algebraMap K L ∘ y) x) :
    Projective.Model (data A P y j) L G where
  ev w := (base w).toRingHom
  evAux v := (aux v).toRingHom
  restrict := restrict
  aux := aux_z
  coord := base_X
  rep := M.rep
  target := x
  target_rep w := by
    change M.rep (fun i => (base w) (algebraMap K R (y i))) x
    simp only [AlgHom.commutes]
    exact hx
  target_nonzero w := by
    change (base w) (algebraMap K R (y j)) ≠ 0
    rw [AlgHom.commutes]
    intro h
    exact hj ((algebraMap K L).injective (h.trans (map_zero _).symm))
  zero_rep w := by
    change M.rep (fun i => (base w) (algebraMap K R (P.origin i))) 0
    simp only [AlgHom.commutes]
    exact M.origin
  projective := M.projective
  equations w i hi := by
    change (∀ a, base w ((P.equations a).eval A.X) = 0) ↔ ∃ x, M.rep w x
    have hX : base w ∘ A.X = w := funext (base_X w)
    simp only [Syntax.specialize, hX]
    exact M.equations w ⟨i, by rw [hi]; exact one_ne_zero⟩
  cover := M.normalized
  sub w := sub_correct P M.rep (base w) M.subtraction

/-- Concrete coordinate operations on rational points. -/
structure Codec (P : Input K d s) (G : Type*) [AddCommGroup G] where
  meaning : Meaning P K G
  write : G → Fin d → K
  write_spec : ∀ x, meaning.rep (write x) x
  pivot : G → Fin d
  pivot_spec : ∀ x, write x (pivot x) ≠ 0
  read : (Fin d → K) → G
  read_spec : ∀ w x, meaning.rep w x → read w = x

def coordinates (C : Codec P G) : Coordinates R S K G d s where
  data x := data A P (C.write x) (C.pivot x)
  rational x := projectiveModel A C.meaning A.base A.aux A.restrict A.aux_z A.base_X
    (C.write x) (C.pivot x) (C.pivot_spec x) x (C.write_spec x)
  target _ := rfl
  coord := Fin.cons A.z (A.incl ∘ A.X)
  ev := A.aux
  on_coord := by
    intro v i
    cases i using Fin.cases with
    | zero => exact A.aux_z v
    | succ j =>
      change A.aux v (A.incl (A.X j)) = v j.succ
      rw [A.restrict, A.base_X]
      rfl
  agree _ _ _ := rfl
  read := C.read
  read_spec _ := C.read_spec

theorem Codec.lift (C : Codec P G) (M : Meaning P L B) (x : G) :
    ∃ b : B, M.rep (algebraMap K L ∘ C.write x) b := by
  have hn : (algebraMap K L ∘ C.write x) (C.pivot x) ≠ 0 := by
    intro h
    exact C.pivot_spec x ((algebraMap K L).injective (h.trans (map_zero _).symm))
  apply (M.equations _ ⟨_, hn⟩).mp
  intro j
  have h := (C.meaning.equations (C.write x) ⟨_, C.pivot_spec x⟩).mpr
    ⟨x, C.write_spec x⟩ j
  have he := Syntax.specialize (Algebra.ofId K L) (C.write x) (P.equations j)
  rw [h, map_zero] at he
  exact he.symm

theorem realizes (hA : A.Geometric) (C : Codec P G)
    (M : Meaning P (AlgebraicClosure K) B) :
    (coordinates A C).Realizes B := by
  obtain ⟨e, f, hr, hz, hx⟩ := hA
  refine ⟨e, ?_⟩
  intro x
  obtain ⟨b, hb⟩ := C.lift M x
  refine ⟨projectiveModel A M
    (fun w => (MvPolynomial.aeval w).comp f.toAlgHom)
    (fun v => (MvPolynomial.aeval v).comp e.toAlgHom)
    hr hz hx (C.write x) (C.pivot x) (C.pivot_spec x) b hb, ?_⟩
  intro v r
  rfl

/-- Evaluate a self-map from its finite list of local formulas. -/
def action [DecidableEq K] (C : Codec P G) (bs : List (Piece K (Fin d) d)) (x : G) : G :=
  C.read (selectPiece (C.write x) bs)

theorem action_spec [DecidableEq K] (C : Codec P G) (bs : List (Piece K (Fin d) d))
    (F : G → G) (h : ∀ w x, C.meaning.rep w x → Valid C.meaning.rep bs w (F x))
    (x : G) : action C bs x = F x :=
  C.read_spec _ _ (selectPiece_spec (h _ _ (C.write_spec x)))

end Q472.Abelian.FormulaInput
