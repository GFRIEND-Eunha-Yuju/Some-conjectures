import PlaceCount

/-!
# Effective scalar names and normalization of actual arithmetic data

Choose the first valid isolating name of each algebraic number in the fixed
natural-number coding. The choice depends on the value, including for the
zero fallback of the legacy decoder. The construction needs no geometric data.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
universe u v i
namespace Positive.Output.PlaceNormalize
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport

private theorem coeff_roundtrip (l : List RatCode) :
    decodeCoeff (l.map (encodeRat ∘ decodeRat)) = decodeCoeff l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold decodeCoeff at *
    simp only [List.map_cons, List.foldr_cons, Function.comp_apply, decodeRat_encodeRat, ih]

/-- The positive-denominator condition does not exclude any real algebraic number. -/
theorem exists_isolating (x : algebraicClosure ℚ ℝ) :
    ∃ z, Isolates z ∧ decodeAlg z = x := by
  obtain ⟨c,hc⟩ := exists_describes x
  let z : AlgCode := (c.1.map (encodeRat ∘ decodeRat), encodeRat (decodeRat c.2.1),
    encodeRat (decodeRat c.2.2))
  have hz (y : ℝ) : z.describes y ↔ y = x := by
    simpa only [z, AlgCode.describes, decodeRat_encodeRat, coeff_roundtrip] using hc y
  have hu : ∃! y : ℝ, z.describes y := ⟨x,(hz _).mpr rfl,fun y => (hz y).mp⟩
  refine ⟨z,⟨?_,Rat.den_pos _,Rat.den_pos _,hu⟩,?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact Rat.den_pos _
  · exact Subtype.ext ((hz _).mp (((decodeAlg_graph z _).mp rfl).1 hu))

/-- Total coverage by genuinely isolating names, including the number zero. -/
theorem exists_scalar (x : qbar) : ∃ z, Scalar z ∧ decodeComplex z = x := by
  obtain ⟨a,ha,hx⟩ := exists_isolating ⟨_,re_mem_alg x.property⟩
  obtain ⟨b,hb,hy⟩ := exists_isolating ⟨_,im_mem_alg x.property⟩
  refine ⟨(a,b),⟨ha,hb⟩,?_⟩
  simp only [decodeComplex,hx,hy]
  rfl

private def candidate (n : ℕ) : ComplexCode :=
  (Encodable.decode n).getD (([],(0,1),(0,1)),([],(0,1),(0,1)))

private theorem found (x : qbar) :
    ∃ n, Scalar (candidate n) ∧ decodeComplex (candidate n) = x := by
  obtain ⟨z,hz⟩ := exists_scalar x
  refine ⟨Encodable.encode z,?_⟩
  rw [show candidate (Encodable.encode z) = z by unfold candidate; rw [Encodable.encodek]; rfl]
  exact hz

/-- One name for each value, independent of all its previous names. -/
def name (x : qbar) : ComplexCode := candidate (Nat.find (found x))

theorem scalar_name (x : qbar) : Scalar (name x) := (Nat.find_spec (found x)).1
@[simp] theorem decode_name (x : qbar) : decodeComplex (name x) = x := (Nat.find_spec (found x)).2

private theorem eff_candidate : Eff candidate := by
  have hd : Eff (@Encodable.decode ComplexCode _) := StandardCode.eff_decode
  eff_intro n
  unfold candidate
  eff

@[effect] theorem eff_name : Eff name := by
  let := enum_algebraic
  have hc := eff_candidate
  eff_intro x
  unfold name
  eff

/-- Canonicalization is a total computable retraction on plain finite codes. -/
def scalarCode (z : ComplexCode) : ComplexCode := name (decodeComplex z)

theorem computable_scalarCode : Computable scalarCode := by
  apply eff_iff_computable.mp
  unfold scalarCode
  eff

theorem scalarCode_eq (z w : ComplexCode) :
    scalarCode z = scalarCode w ↔ decodeComplex z = decodeComplex w := by
  unfold scalarCode
  exact (Function.LeftInverse.injective decode_name).eq_iff

theorem scalarCode_spec (z : ComplexCode) : Scalar (scalarCode z) ∧
    decodeComplex (scalarCode z) = decodeComplex z ∧ scalarCode (scalarCode z) = scalarCode z :=
  ⟨scalar_name _, decode_name _, (scalarCode_eq _ _).mpr (decode_name _)⟩

section Field
variable (K : IntermediateField ℚ ℂ) [NumberField K]

/-- Names for place and equation entries are names of integers of the field.
This test rules out the second zero fallback of `integer`. -/
def IntegralName (z : ComplexCode) : Prop :=
  Scalar z ∧ decodeComplex z = inclQbar K (integer K z : K)

theorem integralName_iff (z : ComplexCode) :
    IntegralName K z ↔ Scalar z ∧ ∃ x : 𝓞 K, decodeComplex z = inclQbar K (x : K) := by
  exact and_congr_right fun _ => ⟨fun h => ⟨_,h⟩,fun ⟨x,h⟩ => by rw [integer_eq h]; exact h⟩

@[effect] theorem can_integralName : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K],
    nfData K ⟶ₑ getE (IntegralName K)) := by
  let := enum_algebraic
  eff_intro K _ hK z
  unfold IntegralName
  eff

def intCode (z : ComplexCode) : ComplexCode := name (inclQbar K (integer K z : K))

@[effect] theorem can_intCode : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K],
    nfData K ⟶ₑ getE (intCode K)) := by
  eff_intro K _ hK z
  unfold intCode
  eff

@[simp] theorem integer_intCode (z : ComplexCode) : integer K (intCode K z) = integer K z :=
  integer_eq (decode_name _)

theorem integral_intCode (z : ComplexCode) : IntegralName K (intCode K z) := by
  rw [IntegralName,integer_intCode]
  exact ⟨scalar_name _,decode_name _⟩

/-- Preserve all monomials, replacing the coefficients with isolated integer names. -/
def eqCode (p : Equation) : Equation := p.map fun a => (a.1,intCode K a.2)

theorem decode_eqCode (n : ℕ) (p : Equation) :
    decodePoly (integer K) n (eqCode K p) = decodePoly (integer K) n p := by
  simp only [decodePoly, eqCode, List.map_map, Function.comp_def, integer_intCode]
end Field

/-- This is independent of the syntactic and prime-ideal checks in `Readable`. -/
def Strict (c : Input) : Prop :=
  (∀ z ∈ c.1.1, Scalar z) ∧
  (∀ l ∈ c.1.2, ∀ z ∈ l, IntegralName (baseField c) z) ∧
  (∀ p ∈ c.2.2.2.1, ∀ a ∈ p, IntegralName (baseField c) a.2) ∧
  (∀ p ∈ c.2.2.2.2, ∀ a ∈ p, IntegralName (baseField c) a.2)

@[effect] theorem eff_strict : Eff Strict := by
  eff_intro c
  eff_have hk : nfData (baseField c)
  · unfold baseField
    eff
  unfold Strict
  eff

theorem computable_strict : ComputablePred Strict := by
  apply computablePred_iff_computable_decide.mpr
  apply eff_iff_computable.mp
  eff

/-- Normalize the scalar fields of every input, leaving the four lists of
integer-coefficient operation codes unchanged. -/
def normalize (c : Input) : Input :=
  let K := baseField c
  ((c.1.1.map scalarCode,c.1.2.map (List.map (intCode K))), c.2.1, c.2.2.1,
    (c.2.2.2.1.map (eqCode K),c.2.2.2.2.map (eqCode K)))

theorem computable_normalize : Computable normalize := by
  apply eff_iff_computable.mp
  eff_intro c
  eff_have hk : nfData (baseField c)
  · unfold baseField
    eff
  unfold normalize scalarCode eqCode
  eff

@[simp] theorem base_normalize (c : Input) : baseField (normalize c) = baseField c := by
  simp only [baseField,normalize,List.map_map,Function.comp_def,scalarCode,decode_name]

theorem strict_normalize (c : Input) : Strict (normalize c) := by
  unfold Strict
  simp only [base_normalize]
  simp only [normalize,eqCode,List.forall_mem_map]
  exact ⟨fun _ _ => scalar_name _,fun _ _ _ _ => integral_intCode _ _,
    fun _ _ _ _ => integral_intCode _ _,fun _ _ _ _ => integral_intCode _ _⟩

private theorem intCode_congr {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (h : K = L) : intCode K = intCode L := by subst L; rfl

private theorem eqCode_congr {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (h : K = L) : eqCode K = eqCode L := by subst L; rfl

@[simp] theorem normalize_idem (c : Input) : normalize (normalize c) = normalize c := by
  rw [normalize.eq_def (normalize c)]
  simp only [eqCode_congr (base_normalize c),intCode_congr (base_normalize c)]
  simp only [normalize,eqCode,List.map_map,Function.comp_def,scalarCode,decode_name,
    show ∀ z, intCode (baseField c) (intCode (baseField c) z) = intCode (baseField c) z from
      fun z => congrArg (fun a : 𝓞 (baseField c) => name (inclQbar (baseField c) (a : baseField c)))
        (integer_intCode _ z)]
  rfl

/-- The exact arithmetic presentation is unchanged in *both* directions,
including when some original names were read using a zero fallback. -/
theorem represents_iff (c : Input) (K : IntermediateField ℚ ℂ)
    (rows : List (List (𝓞 K))) {d w k r : ℕ} (v : Fin w → ZeroJoin.Code)
    (p : Fin d → ZeroJoin.Code) (q : Fin k → ZeroJoin.Code)
    (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
    (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code) :
    PlaceRaw.Represents (normalize c) K rows v p q E unitCode invCode ↔
    PlaceRaw.Represents c K rows v p q E unitCode invCode := by
  by_cases h : K = baseField c
  · subst K
    have hr : (normalize c).1.2.map (List.map (integer (baseField c))) = placeRows c := by
      simp only [normalize,placeRows,List.map_map,Function.comp_def,integer_intCode]
    have he (l : List Equation) :
        (l.map (eqCode (baseField c))).map (decodePoly (integer (baseField c)) k) =
          l.map (decodePoly (integer (baseField c)) k) := by
      simp only [List.map_map,Function.comp_def,decode_eqCode]
    exact ⟨fun a => ⟨rfl,hr.symm.trans a.places,a.rel,a.comp,a.source,a.inv,
      (he _).symm.trans a.eqns,(he _).symm.trans a.unit⟩,
      fun a => ⟨(base_normalize c).symm,hr.trans a.places,a.rel,a.comp,a.source,a.inv,
      (he _).trans a.eqns,(he _).trans a.unit⟩⟩
  · exact ⟨fun a => (h (a.field.trans (base_normalize c))).elim,fun a => (h a.field).elim⟩

theorem readable_normalize (c : Input) : Readable (normalize c) ↔ Readable c := by
  rw [readable_iff,readable_iff]
  unfold Decodes
  simp only [represents_iff]

theorem interprets_normalize (c : Input) (R : List Word → Prop) :
    Interprets.{u,v} (normalize c) R ↔ Interprets.{u,v} c R := by
  constructor
  · intro hR
    cases hR with
    | chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE progress =>
      exact .chart K rows d w k r v p q E unitCode invCode
        ((represents_iff c K rows v p q E unitCode invCode).mp rep) S h D F t U A B T hv H hq hE progress
  · intro hR
    cases hR with
    | chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE progress =>
      exact .chart K rows d w k r v p q E unitCode invCode
        ((represents_iff c K rows v p q E unitCode invCode).mpr rep) S h D F t U A B T hv H hq hE progress

@[simp] theorem check_normalize (c : Input) : check (normalize c) = check c := by
  simp [check,readable_normalize]

/-- Pack arbitrary effective arithmetic data with no use of the two zero
fallbacks in the resulting scalar names. -/
theorem can_pack_strict :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT rows : List (List (𝓞 K)), INPUT d w k r : ℕ,
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code,
      INPUT q : Fin k → ZeroJoin.Code, INPUT E : Fin r → MvPolynomial (Fin k) (𝓞 K),
      INPUT unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K), INPUT invCode : Fin d → ZeroJoin.Code,
      FIND c : Input, Strict c ∧ PlaceRaw.Represents c K rows v p q E unitCode invCode) := by
  have hn := eff_iff_computable.mpr computable_normalize
  eff_intro K _ hK rows d w k r v p q E unitCode invCode
  eff_obtain c hc := can_pack_input K rows d w k r v p q E unitCode invCode
  all_goals try eff
  eff_use normalize c
  · eff
  exact ⟨strict_normalize c,(represents_iff c K rows v p q E unitCode invCode).mpr hc⟩

/-- A fixed, canonical encoding of the actual coefficient packet. -/
def write (x : Packet qbar) : Word :=
  (name x.1,x.2.1.map name,x.2.2.map fun a => (name a.1,a.2.map name))

@[simp] theorem read_write (x : Packet qbar) : read (write x) = x := by
  simp [PlaceCodes.read,write,List.map_map,Function.comp_def]

@[effect] theorem eff_write : Eff write := by
  unfold write
  eff

def canon (w : Word) : Word := write (read w)

@[simp] theorem read_canon (w : Word) : read (canon w) = read w := read_write _

@[simp] theorem canon_idem (w : Word) : canon (canon w) = canon w := congrArg write (read_canon w)

theorem canon_eq_iff (w z : Word) : canon w = canon z ↔ read w = read z :=
  (Function.LeftInverse.injective read_write).eq_iff

theorem computable_canon : Computable canon := by
  apply eff_iff_computable.mp
  have h := PlaceCodes.eff_read
  unfold canon
  eff

/-- The scalar of the field, every anchor coordinate, the images of the
field generator and every arrow coordinate are isolating names. -/
def Named (w : Word) : Prop :=
  Scalar w.1 ∧ (∀ z ∈ w.2.1, Scalar z) ∧
    ∀ a ∈ w.2.2, Scalar a.1 ∧ ∀ z ∈ a.2, Scalar z

theorem named_canon (w : Word) : Named (canon w) := by
  simp only [Named,canon,write,List.forall_mem_map]
  exact ⟨scalar_name _,fun _ _ => scalar_name _,fun _ _ => ⟨scalar_name _,fun _ _ => scalar_name _⟩⟩

theorem computable_named : ComputablePred Named := by
  apply computablePred_iff_computable_decide.mpr
  apply eff_iff_computable.mp
  eff_intro w
  unfold Named
  eff

section Words
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D] {U A B : Type}
    [CommRing U] [CommRing A] [CommRing B] [Algebra U A] {d w k : ℕ}
    {T : Chart D U A B d w k} {F : Target.{v,u} (placeOpen K s).toScheme}
    {M : Presentation F D} {b : Sp K ⟶ (placeOpen K s).toScheme}

theorem denotes_canon (z : Word) (Y : Value F (Over.mk b)) :
    Denotes T M b (canon z) Y ↔ Denotes T M b z Y := by
  simp only [Denotes,Framed,Records,read_canon]

/-- Renaming words preserves the entire classification including the indexing
of the actual isomorphism classes. No class or list position is dropped. -/
theorem exactList_canon {l : List Word} (h : ExactList T M b l) :
    ExactList T M b (l.map canon) := by
  let e : Fin (l.map canon).length ≃ Fin l.length := finCongr (List.length_map canon)
  have den (i : Fin (l.map canon).length) (Y : Value F (Over.mk b)) :
      Denotes T M b ((l.map canon).get i) Y ↔ Denotes T M b (l.get (e i)) Y := by
    have he : (l.map canon).get i = canon (l.get (e i)) := by simp [e]
    rw [he,denotes_canon]
  have sound (i : Fin (l.map canon).length) : ∃ Y, Denotes T M b ((l.map canon).get i) Y := by
    obtain ⟨Y,hY⟩ := h.sound _ (List.get_mem l (e i))
    exact ⟨Y,(den i Y).mpr hY⟩
  have sep (i j : Fin (l.map canon).length) (Y Z : Value F (Over.mk b))
      (hy : Denotes T M b ((l.map canon).get i) Y) (hz : Denotes T M b ((l.map canon).get j) Z) :
      i = j ↔ Nonempty (Y ≅ Z) := e.injective.eq_iff.symm.trans
    (h.separates _ _ Y Z ((den i Y).mp hy) ((den j Z).mp hz))
  obtain ⟨g,hg⟩ := h.classes
  refine ⟨List.nodup_iff_injective_get.mpr ?_,?_,?_,sep,⟨g.trans e.symm,?_⟩,
    (List.length_map canon).trans h.count⟩
  · intro i j he
    obtain ⟨Y,hY⟩ := sound i
    exact (sep i j Y Y hY (he ▸ hY)).mpr ⟨Iso.refl _⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
    exact sound i
  · intro Y
    rw [h.complete Y]
    constructor
    · rintro ⟨i,hi,hu⟩
      refine ⟨e.symm i,(den _ Y).mpr (by rw [e.apply_symm_apply]; exact hi),?_⟩
      intro j hj
      exact e.injective ((hu (e j) ((den _ Y).mp hj)).trans (e.apply_symm_apply i).symm)
    · rintro ⟨i,hi,hu⟩
      refine ⟨e i,(den _ Y).mp hi,?_⟩
      intro j hj
      exact (e.apply_symm_apply j).symm.trans (congrArg e (hu (e.symm j)
        ((den _ Y).mpr (by rw [e.apply_symm_apply]; exact hj))))
  · intro Y i
    rw [den,← hg,Equiv.trans_apply,Equiv.symm_apply_eq]
end Words

/-- A concrete list transformer. Decoded packet equality, including the order
of the Galois arrows, is decidable using finite codes alone. -/
theorem computable_samePacket : ComputablePred fun p : Word × Word =>
    PlaceCodes.read p.1 = PlaceCodes.read p.2 := by
  simp_rw [← canon_eq_iff]
  apply computablePred_iff_computable_decide.mpr
  apply eff_iff_computable.mp
  have hc := eff_iff_computable.mpr computable_canon
  eff_intro z
  eff

theorem computable_canonList : Computable (List.map canon) := by
  apply eff_iff_computable.mp
  have hc := eff_iff_computable.mpr computable_canon
  eff_intro l
  eff

def transform (f : Input →. List Word) (c : Input) : Part (List Word) :=
  (f (normalize c)).map (List.map canon)

theorem partrec_transform {f : Input →. List Word} (hf : Partrec f) : Partrec (transform f) :=
  (hf.comp computable_normalize).map (computable_canonList.comp Computable.snd).to₂

theorem transform_dom (f : Input →. List Word) (c : Input) :
    (transform f c).Dom ↔ (f (normalize c)).Dom := Iff.rfl

theorem transform_fixed (f : Input →. List Word) (c : Input) :
    transform f (normalize c) = transform f c := by simp only [transform,normalize_idem]

theorem transform_named (f : Input →. List Word) (c : Input) (l : List Word)
    (h : l ∈ transform f c) : ∀ w ∈ l, Named w ∧ canon w = w := by
  obtain ⟨m,_,rfl⟩ := (Part.mem_map_iff _).mp h
  intro w hw
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
  exact ⟨named_canon z,canon_idem z⟩

theorem transform_correct {f : Input →. List Word}
    (ok : ∀ c R, Interprets.{u,v} c R → ∃ l ∈ f c, R l)
    (c : Input) (R : List Word → Prop) (h : Interprets.{u,v} c R) :
    ∃ l ∈ transform f c, R l ∧ l.Nodup ∧ count (transform f) c = Part.some l.length := by
  obtain ⟨l,hl,hr⟩ := ok _ _ ((interprets_normalize c R).mpr h)
  have hm : l.map canon ∈ transform f c := (Part.mem_map_iff _).mpr ⟨l,hl,rfl⟩
  have hnew : R (l.map canon) ∧ (l.map canon).Nodup := by
    cases h with
    | chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE progress =>
      let := coefficients T
      let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      exact ⟨exactList_canon hr,(exactList_canon hr).distinct⟩
  refine ⟨_,hm,hnew.1,hnew.2,Part.eq_some_iff.mpr ?_⟩
  exact (Part.mem_map_iff tally).mpr ⟨_,hm,by rw [tally,hnew.2.dedup]⟩

open Active Positive.PathGeneration

/-- One program, insensitive to scalar renaming even off the geometric
promise. All successful words use canonical isolating names. -/
theorem partrec_normalized :
    ∃ f : Input →. List Word, Partrec f ∧ Partrec (count f) ∧
      (∀ c, f (normalize c) = f c) ∧ (∀ c, ¬ Readable c → f c = Part.none) ∧
      (∀ c l, l ∈ f c → ∀ w ∈ l, Named w ∧ canon w = w) ∧
      (∀ c R, Interprets.{u,v} c R → ∃ l ∈ f c, R l ∧ l.Nodup ∧ count f c = Part.some l.length) ∧
      Covers.{u,v} f (fun J =>
        (∃ L : RealLocalLift.{i} J, L.cover.SingleModelEstimate) ∨ TheoremSix.Input J) := by
  obtain ⟨f,hf,bad,ok,_⟩ := partrec_guarded.{u,v,i}
  have ht := partrec_transform hf
  have good := transform_correct ok
  refine ⟨transform f,ht,partrec_count ht,transform_fixed f,?_,transform_named f,good,
    covers_of_interprets ?_⟩
  · intro c hc
    rw [transform,bad _ (mt (readable_normalize c).mp hc)]
    exact Part.map_none _
  · intro c R h
    obtain ⟨l,hl,hr,_⟩ := good c R h
    exact ⟨l,hl,hr⟩

/-- Choose a strict, checked input on the original affine atlas before
choosing a stack interpretation or any termination argument. -/
theorem strict_affine_input {K : IntermediateField ℚ ℂ} [NumberField K]
    {rows : List (List (𝓞 K))} {S : Finset (FinPlace K)} (h : Presents S rows)
    (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
    [IsAffine D.U] [LocallyOfFiniteType D.p] :
    ∃ (U A B : Type) (_ : CommRing U) (_ : CommRing A) (_ : CommRing B)
      (_ : Algebra U A) (d w k : ℕ) (T : Chart D U A B d w k) (c : Input),
      Strict c ∧ normalize c = c ∧ check c = true ∧
      ∀ (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
        [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
        [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
        (t : Tests F D), PlaceFiber.NormalStepAt D (affineMap K ℂ ≫ h.generic) →
        Interprets.{u,v} c (ExactList T t.present h.generic) := by
  obtain ⟨U,A,B,_,_,_,_,d,w,k,T,c,hc,hi⟩ := affine_input.{u,v} h D
  refine ⟨U,A,B,_,_,_,_,d,w,k,T,normalize c,strict_normalize c,normalize_idem c,
    (check_normalize c).trans hc,?_⟩
  intro F _ _ t step
  exact (interprets_normalize c _).mpr (hi F t step)

#print axioms exists_isolating
#print axioms eff_name
#print axioms computable_scalarCode
#print axioms computable_strict
#print axioms computable_normalize
#print axioms strict_normalize
#print axioms normalize_idem
#print axioms represents_iff
#print axioms interprets_normalize
#print axioms can_pack_strict
#print axioms read_write
#print axioms computable_canon
#print axioms computable_samePacket
#print axioms exactList_canon
#print axioms partrec_normalized
#print axioms strict_affine_input
end Positive.Output.PlaceNormalize
end
