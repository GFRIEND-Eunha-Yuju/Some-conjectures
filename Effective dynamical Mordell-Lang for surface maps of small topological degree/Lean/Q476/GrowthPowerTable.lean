import Q476.GrowthStructure

/-! A rational multiplication table from the relation for a power basis. -/

namespace Q476.Growth

variable {n : ℕ}

/-- Apply the companion matrix without constructing its zero entries. -/
private def companionStep (p u : Fin (n+1) → ℚ) (k : Fin (n+1)) : ℚ :=
  Fin.cases (motive := fun _ => ℚ) 0 (fun i => u i.castSucc) k + u (Fin.last n) * p k

/-- Materialize each vector before the next step uses its last coordinate. -/
private def powerCoordinates (p : Fin (n+1) → ℚ) : ℕ → Vector ℚ (n+1)
  | 0 => Vector.ofFn (fun k => if k = 0 then 1 else 0)
  | m+1 =>
    let previous := powerCoordinates p m
    Vector.ofFn (companionStep p (fun i => previous[i.val]))

/-- The relation is θ^(n+1) = ∑ i, p i • θ^i. Product columns with the same
    exponent sum share a vector. -/
def tableOfPowers (p : Fin (n+1) → ℚ) : StructureTable (n+1) :=
  let powers := Vector.ofFn (fun m : Fin (2*n+1) => powerCoordinates p m.val)
  { unit := fun k => powers[0][k.val]
    coeff := fun i j k => (powers[i.val+j.val]'(by omega))[k.val] }

variable {K : Type} [Field K] [NumberField K]

private theorem companionStep_eval (p : Fin (n+1) → ℚ) (θ : K)
    (b : Module.Basis (Fin (n+1)) ℚ K)
    (hpow : ∀ i, b i = θ ^ i.val) (hrel : θ ^ (n+1) = ∑ i, p i • b i)
    (u : Fin (n+1) → ℚ) :
    ∑ k, companionStep p u k • b k = (∑ i, u i • b i) * θ := by
  have shift :
      (∑ k, (Fin.cases (motive := fun _ => ℚ) 0 (fun i : Fin n => u i.castSucc) k) • b k) =
        (∑ i : Fin n, u i.castSucc • b i.castSucc) * θ := by
    rw [Fin.sum_univ_succ, Finset.sum_mul]
    simp only [Fin.cases_zero, zero_smul, zero_add, Fin.cases_succ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, hpow, hpow]
    exact congrArg (fun z : K => u i.castSucc • z) (pow_succ θ i.val)
  simp only [companionStep, add_smul, Finset.sum_add_distrib]
  rw [shift, Fin.sum_univ_castSucc (fun i => u i • b i), add_mul, smul_mul_assoc,
    hpow (Fin.last n), Fin.val_last, ← pow_succ, hrel, Finset.smul_sum]
  simp only [smul_smul]

theorem tableOfPowers_eq_tableOfBasis (p : Fin (n+1) → ℚ) (θ : K)
    (b : Module.Basis (Fin (n+1)) ℚ K)
    (hpow : ∀ i, b i = θ ^ i.val) (hrel : θ ^ (n+1) = ∑ i, p i • b i) :
    tableOfPowers p = tableOfBasis b := by
  have value (m : ℕ) : (∑ k : Fin (n+1), (powerCoordinates p m)[k.val] • b k) = θ ^ m := by
    induction m with
    | zero =>
      rw [Finset.sum_eq_single (0 : Fin (n+1))]
      · simp [powerCoordinates, hpow]
      · intro i _ hi
        simp [powerCoordinates, hi]
      · simp
    | succ m ih =>
      rw [pow_succ, ← ih]
      simp only [powerCoordinates, Vector.getElem_ofFn]
      exact companionStep_eval p θ b hpow hrel (fun i => (powerCoordinates p m)[i.val])
  have coordinate (m : ℕ) (k : Fin (n+1)) :
      (powerCoordinates p m)[k.val] = b.repr (θ ^ m) k := by
    have expansion := congrFun
      (b.repr_sum_self (fun i => (powerCoordinates p m)[i.val])) k
    rw [value m] at expansion
    exact expansion.symm
  apply StructureTable.ext
  · funext k
    simpa only [tableOfPowers, tableOfBasis, Vector.getElem_ofFn, pow_zero] using
      coordinate 0 k
  · funext i j k
    simp only [tableOfPowers, tableOfBasis, Vector.getElem_ofFn, hpow, ← pow_add]
    exact coordinate (i.val + j.val) k

theorem tableOfPowers_valid (p : Fin (n+1) → ℚ) (θ : K)
    (b : Module.Basis (Fin (n+1)) ℚ K)
    (hpow : ∀ i, b i = θ ^ i.val) (hrel : θ ^ (n+1) = ∑ i, p i • b i) :
    (tableOfPowers p).Valid := by
  rw [tableOfPowers_eq_tableOfBasis p θ b hpow hrel]
  exact tableOfBasis_valid b

end Q476.Growth
