import Q476.CurveBivariateCode

namespace Q476.CurveBivariate

open Q476.Algo Q476.CurveTail Q476.CurveGenericValues Filter Height

variable {L F : Type*} [Field L] [Field F] [Algebra L F] [Algebra ℚ L] {d : ℕ}

theorem finite_small (code : L → ℕ) (accurate : Accurate code)
    (E : IntermediateField ℚ L) (finite : FiniteDimensional ℚ E) (B : ℕ) :
    Set.Finite {c : L | c ∈ E ∧ code c ≤ B} := by
  letI : NumberField E := CurveFieldDescent.numberField E finite
  have hw : 0 < (totalWeight E : ℝ) := by exact_mod_cast NumberField.totalWeight_pos E
  have small := NumberField.finite_setOfPred_logHeight₁_le E
    ((B : ℝ) * (totalWeight E : ℝ))
  apply (small.image (fun z : E => (z : L))).subset
  rintro c ⟨hc,low⟩
  let z : E := ⟨c,hc⟩
  exact ⟨z,(div_le_iff₀ hw).mp ((accurate E finite z).1.trans (Nat.cast_le.mpr low)), rfl⟩

theorem high_tail [DecidableEq L] [CharZero L] [Encodable L] [IsAlgClosed L]
    [Algebra.IsAlgebraic ℚ L] (code : L → ℕ) (accurate : Accurate code)
    {C : DNF (Fin d) L} (E : Evaluation L F (Points C)) (i : Fin d)
    (a : F) (trans : Transcendental L a)
    (coords : ∀ᶠ P : Points C in cofinite, P.val.val i = E.value a P)
    (x : ℕ → NormalPoint L d) (inside : ∀ n, DNF.Holds C (x n).val)
    (inj : Function.Injective x)
    (K : IntermediateField ℚ L) (finite : FiniteDimensional ℚ K)
    (mem : ∀ n, (x n).val i ∈ K) (B : ℕ) :
    ∃ n, ∀ m ≥ n, B < code ((x m).val i) := by
  let y := fun n => (⟨x n, inside n⟩ : Points C)
  have one : Function.Injective y := fun _ _ h => inj (congrArg Subtype.val h)
  have exceptional : Set.Finite {P : Points C | ¬ P.val.val i = E.value a P} := coords
  have small := finite_small code accurate K finite B
  have fibers := small.biUnion (fun c _ => E.fibers a trans c)
  have bad := (exceptional.union fibers).preimage one.injOn
  obtain ⟨last,bound⟩ := bad.bddAbove
  refine ⟨last+1, fun m hm => ?_⟩
  by_contra! low
  apply (not_le_of_gt (show last < m from hm))
  apply bound
  by_cases eq : (x m).val i = E.value a (y m)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨(x m).val i,
      Set.mem_iUnion.mpr ⟨⟨mem m, low⟩, eq.symm⟩⟩)
  · exact Or.inl eq

end Q476.CurveBivariate
