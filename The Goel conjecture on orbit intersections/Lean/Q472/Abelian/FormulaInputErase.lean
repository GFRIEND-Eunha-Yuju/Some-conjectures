import Q472.Abelian.FormulaInputGroup

/-!
Pure coordinate operations. All occurrences of the semantic group in the
correctness of normalization are behind the proof-valued boundary Ready.
-/
namespace Q472.Abelian.FormulaInput
variable {K G : Type*} [Field K] [AddCommGroup G] [DecidableEq K]
  {d s : ℕ} {P : Input K d s}

def Accepts (P : Input K d s) (w : Fin d → K) : Prop :=
  (∃ i, w i ≠ 0) ∧ ∀ j, (P.equations j).eval w = 0

structure Ready (P : Input K d s) : Prop where
  origin_ok : Accepts P P.origin
  normalize_ok : ∀ w (h : Accepts P w) j, (P.equations j).eval (normalizedVector w h.1) = 0

theorem ready (M : Meaning P K G) : Ready P := by
  have h0 : M.rep P.origin 0 := M.origin
  refine ⟨⟨M.nonzero h0, (M.equations _ (M.nonzero h0)).mpr ⟨0, h0⟩⟩, ?_⟩
  intro w h
  obtain ⟨x, hx⟩ := (M.equations w h.1).mp h.2
  exact (normalize M w ⟨x, hx⟩).vanishes

variable (h : Ready P)

def pack (w : Fin d → K) (hw : Accepts P w) : Point P where
  val := normalizedVector w hw.1
  nz := ⟨pivot w hw.1, by rw [normalized_pivot]; exact one_ne_zero⟩
  vanishes := h.normalize_ok w hw
  first := normalized_first w hw.1

def readCore (w : Fin d → K) : Point P :=
  if hw : (∃ i, w i ≠ 0) ∧ ∀ j, (P.equations j).eval w = 0 then
    pack h w hw
  else pack h P.origin h.origin_ok

def evalCore (bs : List (Piece K (Fin d) d)) (x : Point P) : Point P :=
  readCore h (selectPiece x.val bs)

def zeroCore : Point P := readCore h P.origin
def subCore (x y : Point P) : Point P :=
  readCore h (selectPiece (Sum.elim x.val y.val) P.subtraction)
def negCore (x : Point P) := subCore h (zeroCore h) x
def addCore (x y : Point P) := subCore h x (negCore h y)

theorem readCore_eq (M : Meaning P K G) : readCore (ready M) = read M := rfl
theorem evalCore_eq (M : Meaning P K G) : evalCore (ready M) = evaluate M := rfl

structure Laws (h : Ready P) : Prop where
  assoc : ∀ x y z, addCore h (addCore h x y) z = addCore h x (addCore h y z)
  comm : ∀ x y, addCore h x y = addCore h y x
  left : ∀ x, addCore h (zeroCore h) x = x
  right : ∀ x, addCore h x (zeroCore h) = x
  cancel : ∀ x, addCore h (negCore h x) x = zeroCore h
  sub : ∀ x y, subCore h x y = addCore h x (negCore h y)

theorem laws (M : Meaning P K G) : Laws (ready M) := by
  letI := pointGroup M
  exact ⟨fun x y z => add_assoc x y z, fun x y => add_comm x y, fun x => zero_add x,
    fun x => add_zero x, fun x => neg_add_cancel x, fun x y => sub_eq_add_neg x y⟩

@[instance_reducible] def groupCore (hl : Laws h) : AddCommGroup (Point P) :=
  letI : Zero (Point P) := ⟨zeroCore h⟩
  letI : Add (Point P) := ⟨addCore h⟩
  letI : Neg (Point P) := ⟨negCore h⟩
  { zero := zeroCore h
    add := addCore h
    neg := negCore h
    sub := subCore h
    nsmul := nsmulRec
    zsmul := zsmulRec nsmulRec
    add_assoc := hl.assoc
    add_comm := hl.comm
    zero_add := hl.left
    add_zero := hl.right
    neg_add_cancel := hl.cancel
    sub_eq_add_neg := hl.sub }

theorem groupCore_eq (M : Meaning P K G) : groupCore (ready M) (laws M) = pointGroup M := rfl

end Q472.Abelian.FormulaInput
