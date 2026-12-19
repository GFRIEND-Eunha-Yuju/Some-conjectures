import PlaceCodes

/-!
# Finite inputs for the fixed-place enumeration

An input consists of finite lists of integer and natural number data. The field
is named by generators in the chosen complex embedding, places by lists of
ideal generators. The other six lists are relations on arrows, composition,
source, inverse, equations on the atlas, and unit, respectively. The four
arities are recovered from lengths. Interpretations (including geometric
hypotheses) are parameters in the correctness theorem only.
-/
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output.PlaceRaw
open Descent AtlasComparison AtlasYoneda StackTransport PlaceInput PlacePresentation PlaceCodes
noncomputable section
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
open scoped Classical
universe u v

abbrev Equation := PolyCode ComplexCode
abbrev Input := (List ComplexCode × List (List ComplexCode)) ×
  (List ZeroJoin.Code × List ZeroJoin.Code) × (List ZeroJoin.Code × List ZeroJoin.Code) ×
  (List Equation × List Equation)

/-- Total arithmetic reader. The zero fallback is immaterial on integral names. -/
def integer (K : IntermediateField ℚ ℂ) (c : ComplexCode) : 𝓞 K :=
  if h : (decodeComplex c : ℂ) ∈ K then
    if g : IsIntegral ℤ (⟨_,h⟩ : K) then ⟨_,g⟩ else 0
  else 0

@[effect] theorem can_integer :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT c : ComplexCode, getE (integer K c)) := by
  let := orbit_algebraic
  eff_intro K _ hK c
  eff_have hm := can_nf_mem K (decodeComplex c)
  · eff
  · eff
  unfold integer
  eff_cases h : (decodeComplex c : ℂ) ∈ K
  · eff
  · rw [dite_eq_left h]
    eff_have x : getE (⟨_,h⟩ : K)
    · eff_change getE (decodeComplex c)
      eff
    eff
  · rw [dite_eq_right h]
    eff

theorem integer_eq {K : IntermediateField ℚ ℂ} [NumberField K] {c : ComplexCode}
    {x : 𝓞 K} (h : decodeComplex c = inclQbar K (x : K)) : integer K c = x := by
  unfold integer
  rw [h]
  change (if hm : ((x : K) : ℂ) ∈ K then
    if g : IsIntegral ℤ (⟨_,hm⟩ : K) then (⟨_,g⟩ : 𝓞 K) else 0 else 0) = x
  rw [dite_eq_left (x : K).2, dite_eq_left (show IsIntegral ℤ (x : K) from x.2)]
  rfl

/-- Read the size and the indexed family from an ordinary list name. -/
private theorem can_family :
    Can (ALL (α : Type) [ERep α] (n : ℕ) (f : Fin n → α),
      getE (List.ofFn f) ⟶ₑ getE n ∧ₑ getE f) := by
  eff_intro α _ n f h
  eff_split
  · eff_via (List.ofFn f).length
    · eff
    · simp
  · eff_intro i
    eff_via (List.ofFn f)[i.val]'(by simp)
    · eff
    · simp

/-- Exact agreement with a typed arithmetic presentation. In particular the
three lists of operations on arrow generators must have the same length. -/
structure Represents (c : Input) (K : IntermediateField ℚ ℂ) (rows : List (List (𝓞 K)))
    {d w k r : ℕ} (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
    (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
    (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code) : Prop where
  field : K = genField (c.1.1.map decodeComplex)
  places : c.1.2.map (List.map (integer K)) = rows
  rel : c.2.1.1 = List.ofFn v
  comp : c.2.1.2 = List.ofFn p
  source : c.2.2.1.1 = List.ofFn q
  inv : c.2.2.1.2 = List.ofFn invCode
  eqns : c.2.2.2.1.map (decodePoly (integer K) k) = List.ofFn E
  unit : c.2.2.2.2.map (decodePoly (integer K) k) = List.ofFn unitCode

/-- Every effective input of the typed search follows from the one finite code. -/
theorem can_unpack_input :
    Can (INPUT c : Input, ALL (K : IntermediateField ℚ ℂ) [NumberField K]
      (rows : List (List (𝓞 K))) (d w k r : ℕ) (v : Fin w → ZeroJoin.Code)
      (p : Fin d → ZeroJoin.Code) (q : Fin k → ZeroJoin.Code)
      (E : Fin r → MvPolynomial (Fin k) (𝓞 K)) (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K))
      (invCode : Fin d → ZeroJoin.Code) (_ : Represents c K rows v p q E unitCode invCode),
      nfData K ∧ₑ getE rows ∧ₑ getE d ∧ₑ getE w ∧ₑ getE k ∧ₑ getE r ∧ₑ getE v ∧ₑ
        getE p ∧ₑ getE q ∧ₑ getE E ∧ₑ getE unitCode ∧ₑ getE invCode) := by
  eff_intro c K _ rows d w k r v p q E unitCode invCode h
  eff_have hk : nfData K
  · rw [h.field]
    eff
  eff_have hv := can_family _ w v
  · rw [← h.rel]
    eff
  eff_have hp := can_family _ d p
  · rw [← h.comp]
    eff
  eff_have hq := can_family _ k q
  · rw [← h.source]
    eff
  eff_have hi := can_family _ d invCode
  · rw [← h.inv]
    eff
  eff_have he := can_family _ r E
  · rw [← h.eqns]
    eff
  eff_have hu := can_family _ d unitCode
  · rw [← h.unit]
    eff
  eff_have hr : getE rows
  · rw [← h.places]
    eff
  eff

/-- Recovering a name works uniformly also for the lists nested in an input. -/
private theorem can_names :
    Can (ALL (α β : Type) [ERep α] [ERep β] (f : β → α),
      (INPUT x : α, FIND y : β, f y = x) ⟶ₑ
      INPUT l : List α, FIND ys : List β, ys.map f = l) := by
  eff_intro α β _ _ f alg l
  eff_obtain ys hs := can_list_choose α β (fun x y => f y = x) l
  · eff
  · eff_intro x _
    eff_apply alg x
    eff
  eff_use ys
  · eff
  clear * - hs
  induction hs with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons h ih

private theorem can_complex_name :
    Can (INPUT x : qbar, FIND y : ComplexCode, decodeComplex y = x) := by
  eff_intro (x,hx)
  eff_obtain y hy := hx
  eff_use y
  · eff
  exact Subtype.ext hy

private theorem can_integer_name :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K],
      INPUT x : 𝓞 K, FIND y : ComplexCode, integer K y = x) := by
  eff_intro K _ x
  eff_obtain c hc := can_complex_name (inclQbar K (x : K))
  · eff
  eff_use c
  · eff
  exact integer_eq hc

/-- Going in the other direction uses only the original effective inputs. -/
theorem can_pack_input :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT rows : List (List (𝓞 K)), INPUT d w k r : ℕ,
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code,
      INPUT q : Fin k → ZeroJoin.Code, INPUT E : Fin r → MvPolynomial (Fin k) (𝓞 K),
      INPUT unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K), INPUT invCode : Fin d → ZeroJoin.Code,
      FIND c : Input, Represents c K rows v p q E unitCode invCode) := by
  eff_intro K _ hK rows d w k r v p q E unitCode invCode
  eff_obtain l hl := hK
  eff_obtain names hn := can_names qbar ComplexCode decodeComplex l
  · eff_apply can_complex_name
  · eff
  eff_obtain ps hps := can_names (List (𝓞 K)) (List ComplexCode) (List.map (integer K)) rows
  · eff_apply can_names (𝓞 K) ComplexCode (integer K)
    eff_apply can_integer_name K
  · eff
  eff_have poly := can_encodePoly ComplexCode (𝓞 K) (integer K) k
  · eff_apply can_integer_name K
  eff_have polys := can_names (MvPolynomial (Fin k) (𝓞 K)) Equation (decodePoly (integer K) k)
  · eff_apply poly
  eff_obtain eqs he := polys (List.ofFn E)
  · eff
  eff_obtain units hu := polys (List.ofFn unitCode)
  · eff
  eff_use ((names,ps), (List.ofFn v,List.ofFn p), (List.ofFn q,List.ofFn invCode), (eqs,units))
  · eff
  exact ⟨hl.trans (congrArg genField hn.symm),hps,rfl,rfl,rfl,rfl,he,hu⟩

/-- The promised interpretations of one finite input. The index is the actual
specification of the output list, never a proof that such a list exists. -/
inductive Interprets (c : Input) : (List Word → Prop) → Prop where
  | chart (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
      (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
      (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
      (rep : Represents c K rows v p q E unitCode invCode)
      (S : Finset (FinPlace K)) (h : Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme)
      (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
      [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
      [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
      (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (T : Chart D U A B d w k) :
      letI := coefficients T
      ∀ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l))
        (_ : PlaceFiber.NormalStepAt D (affineMap K ℂ ≫ h.generic)),
      Interprets c (ExactList T t.present h.generic)

/-- All interpretations of a given input share one computation. -/
theorem can_enumerate_raw :
    Can (INPUT c : Input, ALL (R : List Word → Prop) (_ : Interprets.{u,v} c R),
      FIND l : List Word, R l) := by
  have run := PlaceCodes.can_enumerate_codes.{u,v}
  eff_intro c R hR
  cases hR with
  | chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE progress =>
    eff_have data := can_unpack_input c K rows d w k r v p q E unitCode invCode rep
    · eff
    let := coefficients T
    let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
    eff_apply run K rows d w k r v p q E unitCode invCode S h D F t U A B T hv H hq hE progress
    all_goals eff

/-- A single Mathlib partial recursive function on plain finite data. -/
theorem partrec_enumerate :
    ∃ f : Input →. List Word, Partrec f ∧ ∀ c R, Interprets.{u,v} c R → ∃ l ∈ f c, R l := by
  let P := fun c : Input => {R : List Word → Prop // Interprets.{u,v} c R}
  have run : Can (INPUT c : Input, ALL h : P c, FIND l : List Word, h.val l) := by
    eff_intro c h
    eff_apply can_enumerate_raw.{u,v} c h.val h.property
    eff
  obtain ⟨f,hf,good⟩ := (can_param_iff_partrec P (fun _ h l => h.val l)).mp run
  exact ⟨f,hf,fun c R h => good c ⟨R,h⟩⟩

#print axioms can_integer
#print axioms integer_eq
#print axioms can_unpack_input
#print axioms can_pack_input
#print axioms can_enumerate_raw
#print axioms partrec_enumerate
end
end Positive.Output.PlaceRaw
