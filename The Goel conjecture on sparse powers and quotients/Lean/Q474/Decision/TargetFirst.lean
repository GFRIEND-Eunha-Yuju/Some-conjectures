import Q474.Decision.PrimitivePolys
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.API

/-! EffAG orders graph variables as source and target. The polynomial
code for a Vojta patch takes the target coordinates first. -/
namespace Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.EffectiveVojta
noncomputable section
local notation "VPoly" => OAI.NumberTheory.EffectiveVojta.Poly

def targetIndex (m n : ℕ) : Fin m ⊕ Fin n → Fin (n + m) :=
  Sum.elim (Fin.natAdd n) (Fin.castAdd m)

theorem effective_targetIndex :
    Can (INPUT (m n : ℕ), getE (targetIndex m n)) := by
  eff_intro m n
  unfold targetIndex
  eff_change getE (Sum.elim (fun i : Fin m => (⟨n + i.val,by omega⟩ : Fin (n + m)))
    (fun j : Fin n => (⟨j.val,by omega⟩ : Fin (n + m))))
  eff

variable {K : Type} [Field K] {m n : ℕ}

def targetFirst (ps : List (MvPolynomial (Fin m ⊕ Fin n) K)) :=
  ps.map (MvPolynomial.rename (targetIndex m n))

theorem effective_targetFirst :
    Can (ALL (K : Type) [Field K] [ERep K], INPUT (m n : ℕ)
      (ps : List (MvPolynomial (Fin m ⊕ Fin n) K)), getE (targetFirst ps)) := by
  eff_intro' K m n ps
  eff_have : getE (targetIndex m n)
  · eff_apply effective_targetIndex m n <;> eff
  unfold targetFirst
  eff

theorem effective_write_targetFirst :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel),
      INPUT (m n : ℕ) (ps : List (MvPolynomial (Fin m ⊕ Fin n) K)),
        FIND qs : List VPoly, EncodesPolys a (targetFirst ps) qs) := by
  eff_intro' K a rel hgen hr m n ps
  eff_have : getE (targetFirst ps)
  · eff_apply effective_targetFirst K m n ps <;> eff
  eff_apply effective_write_polys K a rel hgen hr (n + m) (targetFirst ps) <;> eff

theorem targetIndex_correct {F : Type} (x : Fin m → F) (y : Fin n → F) :
    Fin.append y x ∘ targetIndex m n = Sum.elim x y := by
  funext i
  cases i <;> simp [targetIndex]

theorem EncodesPolys.graph_iff {a : K} {qs : List VPoly}
    {ps : List (MvPolynomial (Fin m ⊕ Fin n) K)}
    (h : EncodesPolys a (targetFirst ps) qs)
    {P : PP.Pred K (Fin m ⊕ Fin n)} (hc : PP.Codes (PP.equations ps) P)
    {F : Type} [Field F] (f : K →+* F) (x : Fin m → F) (y : Fin n → F) :
    (∀ q ∈ qs, OAI.NumberTheory.EffectiveVojta.Poly.eval q (f a)
      (List.ofFn y ++ List.ofFn x) = 0) ↔ P f (Sum.elim x y) := by
  rw [← List.ofFn_fin_append, h.zeros, ← hc f (Sum.elim x y), PP.holds_equations,
    targetFirst,List.forall_mem_map]
  simp only [MvPolynomial.eval₂_rename,targetIndex_correct]

end
end Q474.Decision.FieldCode
