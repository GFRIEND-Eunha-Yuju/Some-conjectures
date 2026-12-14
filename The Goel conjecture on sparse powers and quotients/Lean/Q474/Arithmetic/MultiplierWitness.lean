import Q474.Arithmetic.ScalarTerms
import Q474.Arithmetic.MultiplierBound

/-! For a scalar multiplier, decide the existence of an identity even on
an arbitrary tail. A positive result constructs an identity at every
index and a quotient with the desired coefficient degree bound. -/
namespace Q474.Arithmetic
open MonoidAlgebra Q474.Decision OAI.NumberTheory.Transcendence.Effective
noncomputable section
variable {K : Type*} [Field K]

def HasMultiplier (F G : List (K × Polynomial K)) (c : Polynomial K) : Prop :=
  ∃ R : MonoidAlgebra (Polynomial K) Kˣ, ∃ N : ℕ, ∀ m : ℕ, m ≥ N →
    c.eval (m : K) * evalTermList F m = evalTermList G m * recurrenceEval (Units.coeHom K) m R

def MultiplierWitness (F G : List (K × Polynomial K)) (c : Polynomial K)
    (L : List (K × Polynomial K)) : Prop :=
  (∀ z ∈ L, z.1 ≠ 0 ∧ z.2.natDegree ≤ termDegree F) ∧
    ∀ m : ℕ, c.eval (m : K) * evalTermList F m = evalTermList G m * evalTermList L m

theorem check_multiplier (F G : List (K × Polynomial K)) (c : Polynomial K)
    (L : List (K × Polynomial K)) :
    MultiplierWitness F G c L ↔
      (∀ z ∈ L, z.1 ≠ 0 ∧ z.2.natDegree ≤ termDegree F) ∧
      evalTermList (scalarTerms c F) 0 = evalTermList G 0 * evalTermList L 0 ∧
      ∀ m ≥ 1, evalTermList (scalarTerms c F) m = evalTermList G m * evalTermList L m := by
  simp only [MultiplierWitness,scalarTerms_eval]
  exact and_congr_right fun _ => ⟨fun h => ⟨h 0,fun m _ => h m⟩,
    fun ⟨h0,h⟩ m => by cases m with
      | zero => exact h0
      | succ n => exact h _ (Nat.succ_pos n)⟩

variable {H : Subgroup Kˣ} {F G : List (K × Polynomial K)}
  {P Q : MonoidAlgebra (Polynomial K) H} {c : Polynomial K}

theorem scalar_dvd_iff [CharZero K] (hf : Models H.subtype F P)
    (hg : Models H.subtype G Q) (hc : c ≠ 0) :
    HasMultiplier F G c ↔ Q ∣ single 1 c * P := by
  constructor
  · rintro ⟨R,N,h⟩
    apply quotient_tail_descent H.subtype (fun _ _ he => Subtype.ext he) _ _ R N
    intro m hm
    rw [← (model_scalar hf c hc).1, scalarTerms_eval, ← hg.1, h m hm]
  · rintro ⟨R,he⟩
    refine ⟨mapDomainRingHom (Polynomial K) H.subtype R,0,fun m _ => ?_⟩
    rw [hf.1, hg.1, eval_embedding]
    exact recurrence_multiplier _ m c P Q R he

theorem answer_none_iff [CharZero K] [UniqueProds H] (hf : Models H.subtype F P)
    (hg : Models H.subtype G Q) (hc : c ≠ 0) {v : Option (List (List K × K))}
    (hv : DivisionAnswer (scalarTerms c F) G v) : v = none ↔ ¬ HasMultiplier F G c := by
  rcases hv with ⟨rfl,h⟩ | ⟨L,rfl,_,hn,he⟩
  · exact iff_of_true rfl (fun h' => h H inferInstance _ _ (model_scalar hf c hc) hg
      ((scalar_dvd_iff hf hg hc).mp h'))
  · refine iff_of_false (by simp) (fun h => h ?_)
    refine ⟨listAlgebra L (fun z hz => (hn z hz).1),1,fun m hm => ?_⟩
    rw [listAlgebra_eval, ← he m hm, scalarTerms_eval]

theorem bounded_multiplier [CharZero K] [UniqueProds H] (hf : Models H.subtype F P)
    (hg : Models H.subtype G Q) (hq : Q ≠ 0) (hc : c ≠ 0)
    (hd : c.natDegree ≤ coefficientNatDegree Q) (h : HasMultiplier F G c) :
    ∃ L, MultiplierWitness F G c L := by
  obtain ⟨R,he⟩ := (scalar_dvd_iff hf hg hc).mp h
  have hdeg := hadamard_multiplier_degree_le hq c hd he
  have hfdeg : coefficientNatDegree P ≤ termDegree F :=
    Finset.sup_le_iff.mpr fun z hz => termDegree_le F _ (hf.2.1 z hz)
  let e := (Fintype.equivFin ↥(R.coeff.support)).symm
  let χ := (Units.coeHom K).comp H.subtype
  let L := List.ofFn fun j => (χ (e j).val, R.coeff (e j).val)
  refine ⟨L,fun z hz => ?_,fun m => ?_⟩
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨Units.ne_zero (H.subtype _),
      (coeff_natDegree_le R _).trans (hdeg.trans hfdeg)⟩
  have hl : evalTermList L m = recurrenceEval χ m R := by
    let f := fun i : R.coeff.support => (R.coeff i.val).eval (m : K) * χ i.val ^ m
    rw [evalTermList, List.map_ofFn]
    change (List.ofFn (fun j => f (e j))).sum = _
    rw [Fin.sum_ofFn, Equiv.sum_comp e f, recurrence_expansion]
    exact Finset.sum_attach R.coeff.support (fun i => (R.coeff i).eval (m : K) * χ i ^ m)
  rw [hf.1,hg.1,hl]
  exact recurrence_multiplier χ m c P Q R he

theorem effective_multiplier_search :
    Can (ALL (K : Type*) [Field K] [CharZero K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate K ⟶ₑ
      INPUT (F G : List (K × Polynomial K)) (c : Polynomial K),
      ALL (_ : ∃ L, MultiplierWitness F G c L),
      FIND L, MultiplierWitness F G c L) := by
  eff_intro' K F G c h
  eff_search
  · exact h
  · eff
  · eff_intro L
    eff_apply can_semi_of_decide
    rw [check_multiplier]
    eff_have : getE (termDegree F)
    · eff_apply effective_termDegree K _ <;> eff
    eff_have : getE (scalarTerms c F)
    · unfold scalarTerms
      eff
    eff_have : getE (∀ m ≥ 1, evalTermList (scalarTerms c F) m = evalTermList G m * evalTermList L m)
    · eff_apply effective_check_quotient K _ _ _ <;> eff
    eff_have : getE (evalTermList (scalarTerms c F) 0 = evalTermList G 0 * evalTermList L 0)
    · unfold evalTermList
      eff
    eff

end
end Q474.Arithmetic
