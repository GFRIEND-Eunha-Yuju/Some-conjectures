import Q474.Arithmetic.TrialDivision
import Q474.Arithmetic.TermModel
import Q474.Decision.DualCodes
import Q474.Decision.RelationData
import Q474.Decision.Coverage

/-! From a primitive integral element and the actual coefficient lists
to all columns needed by the quotient test. -/
namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode
noncomputable section
variable {K Γ : Type*} [Field K]

def termDegree (F : List (K × Polynomial K)) : ℕ :=
  F.foldr (fun z d => max z.2.natDegree d) 0

theorem termDegree_le (F : List (K × Polynomial K)) (z : K × Polynomial K) (hz : z ∈ F) :
    z.2.natDegree ≤ termDegree F := by
  induction F with
  | nil => simp at hz
  | cons t F ih =>
    rcases List.mem_cons.mp hz with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

def termRatios (F G : List (K × Polynomial K)) : List K :=
  F.flatMap fun f => G.map fun g => f.1 / g.1

def dualValues (a : K) (rel : List Rational.Code) : List K :=
  (syntheticValues a rel).2.map fun c => c / Q474.Decision.horner a (syntheticValues a rel).2

def candidateBox (a : K) (rel : List Rational.Code) (qs : List (List Rational.Code)) : List K :=
  trialBox (dualValues a rel) (Rational.bundleDen qs)
    (rel.length * Rational.bundleDen qs * familyBound rel qs * Rational.rootBound rel ^ rel.length)

def CoversValues (a : K) (xs : List K) (qs : List (List Rational.Code)) : Prop :=
  ∀ x ∈ xs, ∃ q ∈ qs, x = Rational.eval a q

variable [NumberField K] {a : K} {rel : List Rational.Code}

theorem coversValues_exists (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (hr : Rational.Relation a rel) (xs : List K) : ∃ qs, CoversValues a xs qs := by
  induction xs with
  | nil => exact ⟨[], by simp [CoversValues]⟩
  | cons x xs ih =>
    obtain ⟨qs,hqs⟩ := ih
    obtain ⟨p,hp⟩ := coverage a hgen x
    obtain ⟨q,hq⟩ := Rational.rowOK_exists hr hgen hp
    refine ⟨q :: qs, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact ⟨q, List.mem_cons_self, (Rational.rowOK_iff hr hp _).mp hq⟩
    · obtain ⟨r,hs,he⟩ := hqs y h
      exact ⟨r,List.mem_cons_of_mem q hs,he⟩

theorem dualValues_eq (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (hr : Rational.Relation a rel) :
    dualValues a rel = List.ofFn (traceDualPower a hgen) := by
  suffices aux : ∀ {ps : List Code} {xs ys : List K},
      List.Forall₂ (Represents a) ps xs → List.Forall₂ (Represents a) ps ys → xs = ys from
    aux (dualCodes_values a rel) (dualCodes_correct hr hgen)
  intro ps xs ys hx
  induction hx generalizing ys with
  | nil => intro hy; cases hy; rfl
  | cons h _ ih =>
    intro hy
    cases hy with
    | cons h' ht => rw [represents_unique h h', ih ht]

theorem cover_integral (ha : IsIntegral ℤ a) {xs : List K} {qs : List (List Rational.Code)}
    (hc : CoversValues a xs qs) (x : K) (hx : x ∈ xs) :
    IsIntegral ℤ ((Rational.bundleDen qs : K) * x) := by
  obtain ⟨q,hm,rfl⟩ := hc x hx
  obtain ⟨k,hk⟩ := Rational.commonDen_dvd hm
  rw [hk, Nat.cast_mul, mul_comm _ (k : K), mul_assoc]
  have hi : IsIntegral ℤ (k : K) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := (k : ℤ)))
  exact hi.mul (Rational.eval_integral ha q)

theorem cover_bound (hr : Rational.Relation a rel) {xs : List K} {qs : List (List Rational.Code)}
    (hc : CoversValues a xs qs) (x : K) (hx : x ∈ xs) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ (familyBound rel qs : ℝ) := by
  obtain ⟨q,hm,rfl⟩ := hc x hx
  exact (Rational.valueBound_spec hr q σ).trans (Nat.cast_le.mpr (familyBound_le rel hm))

variable [CommGroup Γ] [UniqueProds Γ]

theorem reject_nondivision (χ : Γ →* Kˣ) (F G : List (K × Polynomial K))
    (P Q : MonoidAlgebra (Polynomial K) Γ) (hf : Models χ F P) (hg : Models χ G Q)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (qs : List (List Rational.Code)) (hc : CoversValues a (termRatios F G) qs)
    (s : List (ℕ × K)) (hs : Rejects F G (candidateBox a rel qs) (termDegree F) s) :
    ¬ Q ∣ P := by
  classical
  by_cases hq : Q = 0
  · rintro ⟨H,h⟩
    have hz : tailValues F = 0 := by
      funext m
      rw [tailValues, hf.1, h, hq, zero_mul, map_zero]
      rfl
    exact hs.1 (by rw [hz, sample_zero])
  obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr
    (show Q.coeff ≠ 0 from fun h => hq (MonoidAlgebra.coeff_eq_zero.mp h))
  have hm (z : Γ) (hz : z ∈ P.coeff.support) :
      (χ z : K) / (χ x : K) ∈ termRatios F G :=
    List.mem_flatMap.mpr ⟨_,hf.2.1 z hz,List.mem_map.mpr ⟨_,hg.2.1 x hx,rfl⟩⟩
  rw [candidateBox, dualValues_eq hgen hr, hr.1] at hs
  refine trial_rejects_dvd χ P Q F G (fun m _ => hf.1 m) (fun m _ => hg.1 m) x hx
    a hgen (Rational.rootBound rel) (familyBound rel qs) (Rational.bundleDen qs)
    (Nat.succ_pos _) (familyBound_pos _ _) (Rational.bundleDen_pos _) ha (Rational.root_norm hr)
    (fun z hz => cover_integral ha hc _ (hm z hz))
    (fun z hz => cover_bound hr hc _ (hm z hz)) (termDegree F) ?_ s hs
  exact Finset.sup_le_iff.mpr fun z hz => termDegree_le F _ (hf.2.1 z hz)

end
end Q474.Arithmetic
