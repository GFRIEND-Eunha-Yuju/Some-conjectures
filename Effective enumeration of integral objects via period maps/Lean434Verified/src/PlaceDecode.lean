import PlaceRaw

/-!
# Checking and decoding arithmetic input

In particular, recognizing the finite places does not presuppose an ideal
membership algorithm. We reduce each nonzero row to a computable finite
quotient, and test for repetitions of the ideals rather than their names.
-/
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output.PlaceDecode
open PlaceInput PlaceRaw PlaceCodes
noncomputable section
set_option maxHeartbeats 11000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
open scoped Classical
universe u v

section Places
private theorem mem_span_test {R : Type} [CommRing R] (l : List R) (a : R) :
    a ∈ rowIdeal l ↔ ∀ P : R → Prop, P 0 → (∀ x y, P x → P y → P (x + y)) →
      (∀ x y, P y → P (x * y)) → (∀ x ∈ l, P x) → P a := by
  constructor
  · intro ha P hz hp hm hl
    let I : Ideal R := {
      carrier := {x | P x}
      zero_mem' := hz
      add_mem' := fun {x y} => hp x y
      smul_mem' := fun x y => hm x y }
    exact (show rowIdeal l ≤ I from Ideal.span_le.mpr (fun x hx => hl x hx)) ha
  · intro h
    exact h (fun x => x ∈ rowIdeal l) (rowIdeal l).zero_mem
      (fun _ _ => (rowIdeal l).add_mem) (fun x _ => (rowIdeal l).mul_mem_left x)
      (fun _ hx => Ideal.subset_span hx)

private theorem can_finite_span :
    Can (ALL (R : Type) [CommRing R] [ERep R],
      getE (0 : R) ⟶ₑ getE (fun x y : R => x + y) ⟶ₑ getE (fun x y : R => x * y) ⟶ₑ
      finData R ⟶ₑ INPUT l : List R, INPUT x : R, getE (x ∈ rowIdeal l)) := by
  eff_intro R _ _ _ _ _ _ l x
  rw [mem_span_test]
  eff

variable {K : IntermediateField ℚ ℂ} [NumberField K]

private theorem can_row_modulus :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], INPUT l : List (𝓞 K),
      ALL (_ : ∃ a ∈ l, a ≠ 0), FIND d : ℕ, 0 < d ∧ (d : 𝓞 K) ∈ rowIdeal l) := by
  let := enum_algebraic
  eff_intro K _ l hl
  eff_obtain d hd := can_int_clear_list K (l.map fun x : 𝓞 K => (x : K)⁻¹)
  · eff
  eff_use d
  · eff
  obtain ⟨x,hx,hn⟩ := hl
  have hn' : (x : K) ≠ 0 := fun h => hn (RingOfIntegers.ext h)
  let y : 𝓞 K := ⟨(d : K) * (x : K)⁻¹,
    hd.2 _ (List.mem_map_of_mem (f := fun t : 𝓞 K => (t : K)⁻¹) hx)⟩
  have hy : y * x = (d : 𝓞 K) := by
    apply RingOfIntegers.ext
    change (d : K) * (x : K)⁻¹ * (x : K) = algebraMap (𝓞 K) K (d : 𝓞 K)
    rw [mul_assoc, inv_mul_cancel₀ hn', mul_one, map_natCast]
  exact ⟨hd.1,hy ▸ (rowIdeal l).mul_mem_left y (Ideal.subset_span hx : x ∈ rowIdeal l)⟩

private theorem image_eq (l : List (𝓞 K)) (d : ℕ) :
    intImage K d (rowIdeal l) = rowIdeal (l.map (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 K)}))) := by
  unfold intImage rowIdeal
  rw [Ideal.map_span]
  congr 1
  ext x
  simp

private theorem can_row_image :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT l : List (𝓞 K), INPUT d : ℕ, ALL (_ : 0 < d),
      getE (fun y => y ∈ intImage K d (rowIdeal l))) := by
  eff_intro K _ hK l d hd y
  rw [image_eq]
  eff_have hf : finData (𝓞 K ⧸ Ideal.span {(d : 𝓞 K)})
  · eff_apply can_intRing_quot_finData K d hd <;> eff
  eff_apply can_finite_span (𝓞 K ⧸ Ideal.span {(d : 𝓞 K)})
    (l.map (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 K)}))) y
  all_goals eff

omit [NumberField K] in
private theorem row_zero {l : List (𝓞 K)} (h : ¬ ∃ a ∈ l, a ≠ 0) : rowIdeal l = ⊥ := by
  push Not at h
  exact bot_unique (Ideal.span_le.mpr (fun x hx => Ideal.mem_bot.mpr (h x hx)))

/-- Membership in an arbitrary finitely generated ideal, including the zero ideal. -/
@[effect] theorem can_row_mem :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT l : List (𝓞 K), INPUT x : 𝓞 K, getE (x ∈ rowIdeal l)) := by
  eff_intro K _ hK l x
  eff_cases h : ∃ a ∈ l, a ≠ 0
  · eff
  · eff_obtain d hd := can_row_modulus K l h
    · eff
    rw [int_mem_image_iff K d _ hd.2]
    eff_have hi := can_row_image K l d hd.1
    all_goals eff
  · rw [row_zero h, Ideal.mem_bot]
    eff

/-- Comparison of ideals given by possibly unrelated generator lists. -/
@[effect] theorem can_row_eq :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT l m : List (𝓞 K), getE (rowIdeal l = rowIdeal m)) := by
  eff_intro K _ hK l m
  eff_via ((∀ x ∈ l, x ∈ rowIdeal m) ∧ ∀ y ∈ m, y ∈ rowIdeal l)
  · eff
  · apply propext
    rw [le_antisymm_iff]
    exact and_congr Ideal.span_le.symm Ideal.span_le.symm

private theorem place_iff {l : List (𝓞 K)} {d : ℕ} (hd : 0 < d) (hm : (d : 𝓞 K) ∈ rowIdeal l) :
    (∃ v : FinPlace K, rowIdeal l = v.asIdeal) ↔
      intPrimeTest (fun x => x ∈ intImage K d (rowIdeal l)) := by
  rw [int_prime_correspondence K d hd]
  constructor
  · rintro ⟨v,hv⟩
    rw [hv] at hm ⊢
    exact ⟨v,hm,fun x => (int_mem_image_iff K d _ hm x).symm⟩
  · rintro ⟨v,_,h⟩
    exact ⟨v,Ideal.ext fun x => (int_mem_image_iff K d _ hm x).trans (h x)⟩

@[effect] theorem can_is_place :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT l : List (𝓞 K), getE (∃ v : FinPlace K, rowIdeal l = v.asIdeal)) := by
  eff_intro K _ hK l
  eff_cases h : ∃ a ∈ l, a ≠ 0
  · eff
  · eff_obtain d hd := can_row_modulus K l h
    · eff
    rw [place_iff hd.1 hd.2]
    eff_have hi := can_row_image K l d hd.1
    · eff
    · eff
    · eff
    eff_have hf : finData (𝓞 K ⧸ Ideal.span {(d : 𝓞 K)})
    · eff_apply can_intRing_quot_finData K d hd.1 <;> eff
    eff_apply can_intPrimeTest (𝓞 K ⧸ Ideal.span {(d : 𝓞 K)})
    all_goals eff
  · eff_false
    rintro ⟨v,hv⟩
    exact v.ne_bot (hv.symm.trans (row_zero h))

omit [NumberField K] in
theorem presents_mem {rows : List (List (𝓞 K))} {S : Finset (FinPlace K)}
    (h : Presents S rows) (v : FinPlace K) : v ∈ S ↔ v.asIdeal ∈ rows.map rowIdeal := by
  obtain ⟨g,hg,hp⟩ := h
  rw [(hp.map rowIdeal).mem_iff, List.map_map, List.mem_map]
  constructor
  · intro hv
    exact ⟨v,Finset.mem_toList.mpr hv,hg v hv⟩
  · rintro ⟨w,hw,he⟩
    have hw' := Finset.mem_toList.mp hw
    have e : w = v := IsDedekindDomain.HeightOneSpectrum.ext ((hg w hw').symm.trans he)
    exact e ▸ hw'

omit [NumberField K] in
theorem presents_unique {rows : List (List (𝓞 K))} {S S' : Finset (FinPlace K)}
    (h : Presents S rows) (h' : Presents S' rows) : S = S' := by
  ext v
  exact (presents_mem h v).trans (presents_mem h' v).symm

omit [NumberField K] in
theorem presents_iff (rows : List (List (𝓞 K))) :
    (∃ S : Finset (FinPlace K), Presents S rows) ↔
      (∀ l ∈ rows, ∃ v : FinPlace K, rowIdeal l = v.asIdeal) ∧ (rows.map rowIdeal).Nodup := by
  constructor
  · rintro ⟨S,g,hg,hp⟩
    constructor
    · intro l hl
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hl)
      exact ⟨v,hg v (Finset.mem_toList.mp hv)⟩
    · rw [(hp.map rowIdeal).nodup_iff,List.map_map]
      apply S.nodup_toList.map_on
      intro v hv w hw he
      exact IsDedekindDomain.HeightOneSpectrum.ext
        (((hg v (Finset.mem_toList.mp hv)).symm.trans he).trans (hg w (Finset.mem_toList.mp hw)))
  · induction rows with
    | nil => exact fun _ => ⟨∅,fun _ => [],by simp,by simp⟩
    | cons l rows ih =>
      rintro ⟨h,hnd⟩
      obtain ⟨v,hv⟩ := h l (List.mem_cons_self ..)
      rw [List.map_cons,List.nodup_cons] at hnd
      obtain ⟨S,hs⟩ := ih ⟨fun x hx => h x (List.mem_cons_of_mem _ hx), hnd.2⟩
      have hn : v ∉ S := fun hm => hnd.1 (hv.symm ▸ (presents_mem hs v).mp hm)
      obtain ⟨g,hg,hp⟩ := hs
      let g' := fun w => if w = v then l else g w
      have old : S.toList.map g' = S.toList.map g := by
        apply List.map_congr_left
        intro w hw
        have hwv : w ≠ v := fun (e : w = v) => hn (e ▸ Finset.mem_toList.mp hw)
        simp [g',hwv]
      refine ⟨insert v S,g',?_,?_⟩
      · intro w hw
        by_cases e : w = v
        · simpa [g',e] using hv
        · simpa [g',e] using hg w ((Finset.mem_insert.mp hw).resolve_left e)
      · have hp' := (Finset.toList_insert hn).map g'
        rw [List.map_cons,old,show g' v = l by simp [g']] at hp'
        exact (List.Perm.cons l hp).trans hp'.symm

/-- Decide precisely the existence of the finite-place interpretation. -/
@[effect] theorem can_presents :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT rows : List (List (𝓞 K)), getE (∃ S : Finset (FinPlace K), Presents S rows)) := by
  eff_intro K _ hK rows
  rw [presents_iff, List.Nodup, List.pairwise_map]
  eff

end Places

/-- Nonzero denominators and exactly one root in the displayed open interval. -/
def Isolates (z : AlgCode) : Prop :=
  (∀ a ∈ z.1, 0 < a.2) ∧ 0 < z.2.1.2 ∧ 0 < z.2.2.2 ∧ ∃! x : ℝ, z.describes x

def Scalar (z : ComplexCode) : Prop := Isolates z.1 ∧ Isolates z.2

@[effect] theorem eff_isolates : Eff Isolates := by
  let : EffQE := EffQE.assemblyStep
  let : ESABase := EffBaseStep.assemblyStep
  let : Geo.SA.QE := DNF.assemblyStepQE
  let : ESATheory := ESATheory.assemblyStep
  eff_intro z
  eff_have good : getE (∃! x : ℝ, z.describes x)
  · eff_apply esa.decide
    unfold ExistsUnique
    esa_eff
  unfold Isolates
  eff

@[effect] theorem eff_scalar : Eff Scalar := by unfold Scalar; eff

/-- Arithmetic data read with exactly the conventions of `PlaceRaw`. -/
abbrev baseField (c : Input) := genField (c.1.1.map decodeComplex)

def placeRows (c : Input) : List (List (𝓞 (baseField c))) :=
  c.1.2.map (List.map (integer (baseField c)))

def Arity (c : Input) : Prop :=
  c.2.2.1.2.length = c.2.1.2.length ∧ c.2.2.2.2.length = c.2.1.2.length

def Readable (c : Input) : Prop :=
  Arity c ∧ ∃ S : Finset (FinPlace (baseField c)), Presents S (placeRows c)

@[effect] theorem eff_readable : Eff Readable := by
  eff_intro c
  eff_have hk : nfData (baseField c)
  · unfold baseField
    eff
  eff_have hr : getE (placeRows c)
  · unfold placeRows
    eff
  unfold Readable Arity
  eff

theorem computable_readable : Computable (fun c : Input => decide (Readable c)) := by
  apply eff_iff_computable.mp
  eff

theorem readable_of_represents {c : Input} {K : IntermediateField ℚ ℂ}
    {rows : List (List (𝓞 K))} {d w k r : ℕ} {v : Fin w → ZeroJoin.Code}
    {p : Fin d → ZeroJoin.Code} {q : Fin k → ZeroJoin.Code}
    {E : Fin r → MvPolynomial (Fin k) (𝓞 K)} {unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)}
    {invCode : Fin d → ZeroJoin.Code} {S : Finset (FinPlace K)}
    (h : PlaceRaw.Represents c K rows v p q E unitCode invCode) (hs : Presents S rows) : Readable c := by
  constructor
  · have hu := congrArg List.length h.unit
    simp only [List.length_map, List.length_ofFn] at hu
    unfold Arity
    simp only [h.comp,h.inv,List.length_ofFn,hu,and_self]
  · have he : K = baseField c := h.field
    subst K
    rw [← h.places] at hs
    exact ⟨S,hs⟩

/-- A typed arithmetic input with consistent operation sizes and a genuine
finite set of excluded places. No geometric hypotheses occur here. -/
def Decodes (c : Input) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (rows : List (List (𝓞 K)))
    (S : Finset (FinPlace K)) (d w k r : ℕ) (v : Fin w → ZeroJoin.Code)
    (p : Fin d → ZeroJoin.Code) (q : Fin k → ZeroJoin.Code)
    (E : Fin r → MvPolynomial (Fin k) (𝓞 K)) (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K))
    (invCode : Fin d → ZeroJoin.Code),
    PlaceRaw.Represents c K rows v p q E unitCode invCode ∧ Presents S rows

private theorem family {α : Type} {l : List α} {n : ℕ} (h : l.length = n) :
    ∃ f : Fin n → α, l = List.ofFn f := by
  subst n
  exact ⟨l.get,by simp⟩

theorem readable_iff (c : Input) : Readable c ↔ Decodes c := by
  constructor
  · rintro ⟨⟨hi,hu⟩,S,hs⟩
    let k := c.2.2.1.1.length
    let dec := decodePoly (integer (baseField c)) k
    obtain ⟨invCode,hi'⟩ := family hi
    obtain ⟨unitCode,hu'⟩ := family ((List.length_map (f := dec)).trans hu)
    obtain ⟨E,he⟩ := family (List.length_map (as := c.2.2.2.1) (f := dec))
    exact ⟨baseField c,inferInstance,placeRows c,S,c.2.1.2.length,c.2.1.1.length,k,
      c.2.2.2.1.length,c.2.1.1.get,c.2.1.2.get,c.2.2.1.1.get,E,unitCode,invCode,
      ⟨rfl,rfl,by simp,by simp,by simp,hi',he,hu'⟩,hs⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rep,hs⟩
    exact readable_of_represents rep hs

theorem readable_of_interprets {c : Input} {R : List Word → Prop}
    (h : Interprets.{u,v} c R) : Readable c := by
  cases h with
  | chart K rows d w k r v p q E unitCode invCode rep S hs =>
    exact readable_of_represents rep hs

#print axioms readable_iff
#print axioms readable_of_interprets
#print axioms computable_readable
#print axioms can_row_mem
#print axioms can_row_eq
#print axioms can_is_place
#print axioms can_presents
#print axioms eff_scalar
end
end Positive.Output.PlaceDecode
