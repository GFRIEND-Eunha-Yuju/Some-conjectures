import Q472.Abelian.FormulaInputPoints

/-!
The projective coordinate group computes its operations by evaluating
subtraction charts and normalizing. Neither inversion of the semantic
bijection nor equality on scheme morphisms enters those operations.
-/
namespace Q472.Abelian.FormulaInput
variable {K G : Type*} [Field K] [AddCommGroup G] {d s : ℕ} {P : Input K d s}
  [DecidableEq K] (M : Meaning P K G)

def negatePoint (x : Point P) := subtract M (origin M) x
def addPoint (x y : Point P) := subtract M x (negatePoint M y)

theorem decode_negate (x : Point P) : decode M (negatePoint M x) = - decode M x := by
  rw [negatePoint, decode_sub, decode_zero, zero_sub]

theorem decode_add (x y : Point P) :
    decode M (addPoint M x y) = decode M x + decode M y := by
  rw [addPoint, decode_sub, decode_negate, sub_neg_eq_add]

@[instance_reducible] def pointGroup : AddCommGroup (Point P) :=
  letI : Zero (Point P) := ⟨origin M⟩
  letI : Add (Point P) := ⟨addPoint M⟩
  letI : Neg (Point P) := ⟨negatePoint M⟩
  { zero := origin M
    add := addPoint M
    neg := negatePoint M
    sub := subtract M
    nsmul := nsmulRec
    zsmul := zsmulRec nsmulRec
    add_assoc x y z := by
      apply decode_injective M
      change decode M (addPoint M (addPoint M x y) z) = decode M (addPoint M x (addPoint M y z))
      simp only [decode_add, add_assoc]
    add_comm x y := by
      apply decode_injective M
      change decode M (addPoint M x y) = decode M (addPoint M y x)
      rw [decode_add, decode_add, add_comm]
    zero_add x := by
      apply decode_injective M
      change decode M (addPoint M (origin M) x) = decode M x
      rw [decode_add, decode_zero, zero_add]
    add_zero x := by
      apply decode_injective M
      change decode M (addPoint M x (origin M)) = decode M x
      rw [decode_add, decode_zero, add_zero]
    neg_add_cancel x := by
      apply decode_injective M
      change decode M (addPoint M (negatePoint M x) x) = decode M (origin M)
      rw [decode_add, decode_negate, neg_add_cancel, decode_zero]
    sub_eq_add_neg x y := by
      apply decode_injective M
      change decode M (subtract M x y) = decode M (addPoint M x (negatePoint M y))
      rw [decode_sub, decode_add, decode_negate, sub_eq_add_neg] }

noncomputable def pointEquiv :
    letI := pointGroup M
    Point P ≃+ G := by
  letI := pointGroup M
  exact { Equiv.ofBijective (decode M) ⟨decode_injective M, decode_surjective M⟩ with
          map_add' := decode_add M }

def onPoints :
    letI := pointGroup M
    Meaning P K (Point P) := by
  letI := pointGroup M
  exact
    { rep := fun w x => M.rep w (decode M x)
      nonzero := fun h => M.nonzero h
      scale := fun h c hc => M.scale h c hc
      projective := fun hu hv => (decode_injective M).eq_iff.symm.trans (M.projective hu hv)
      equations := by
        intro w hn
        refine (M.equations w hn).trans ?_
        constructor
        · rintro ⟨x, hx⟩
          obtain ⟨p, rfl⟩ := decode_surjective M x
          exact ⟨p, hx⟩
        · rintro ⟨p, hp⟩
          exact ⟨decode M p, hp⟩
      cover := fun x => ⟨x.val, decode_rep M x⟩
      origin := by
        change M.rep (algebraMap K K ∘ P.origin) (decode M (origin M))
        rw [decode_zero]
        exact M.origin
      subtraction := by
        intro u v x y hx hy
        change Valid M.rep P.subtraction (Sum.elim u v) (decode M (subtract M x y))
        rw [decode_sub]
        exact M.subtraction hx hy }

def codec :
    letI := pointGroup M
    Codec P (Point P) := by
  letI := pointGroup M
  exact
    { meaning := onPoints M
      write := Point.val
      write_spec := decode_rep M
      pivot := fun x => pivot x.val x.nz
      pivot_spec := fun x => pivot_ne x.val x.nz
      read := read M
      read_spec := by
        intro w x hw
        exact decode_injective M (decode_read M hw) }

def evaluate (bs : List (Piece K (Fin d) d)) (x : Point P) : Point P :=
  read M (selectPiece x.val bs)

def Represents (bs : List (Piece K (Fin d) d)) (F : G → G) : Prop :=
  ∀ {w x}, M.rep w x → Valid M.rep bs w (F x)

theorem evaluate_spec (bs : List (Piece K (Fin d) d)) (F : G → G)
    (h : Represents M bs F) (x : Point P) :
    decode M (evaluate M bs x) = F (decode M x) :=
  decode_read M (selectPiece_spec (h (decode_rep M x)))

end Q472.Abelian.FormulaInput
