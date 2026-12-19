import PlaceNormalize

/-!
# Variable ranges for the six lists of equations of Definition 1.1

An out-of-range occurrence is read as zero in `decodePoly`. Its whole
monomial can therefore be removed, including in coefficients. Composition
has two blocks of arrow variables. This preprocessing uses only the lists
of the finite input and is independent of the interpretation.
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
namespace Positive.Output.PlaceSyntax
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize

variable {α : Type}

def Bound (n : ℕ) (p : PolyCode α) : Prop := ∀ a ∈ p, ∀ i ∈ a.1, i < n

def trim (n : ℕ) (p : PolyCode α) : PolyCode α :=
  p.filter fun a => decide (∀ i ∈ a.1, i < n)

theorem bound_trim (n : ℕ) (p : PolyCode α) : Bound n (trim n p) := by
  intro a ha
  exact of_decide_eq_true (List.mem_filter.mp ha).2

theorem trim_of_bound {n : ℕ} {p : PolyCode α} (h : Bound n p) : trim n p = p := by
  exact List.filter_eq_self.mpr fun a ha => decide_eq_true (h a ha)

/-- Removing a monomial with an out-of-range variable preserves the actual
polynomial over an arbitrary commutative semiring. -/
theorem decode_trim {R : Type} [CommSemiring R] (dec : α → R) (n : ℕ) (p : PolyCode α) :
    decodePoly dec n (trim n p) = decodePoly dec n p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : ∀ i ∈ a.1, i < n
    · simp only [trim,List.filter_cons,decide_eq_true h,ite_true] at *
      simp only [decodePoly,List.map_cons,List.sum_cons] at *
      rw [ih]
    · have h' := h
      push Not at h'
      obtain ⟨i,hi,hout⟩ := h'
      have hz : (a.1.map (fun j => if hj : j < n then
          (MvPolynomial.X (⟨j,hj⟩ : Fin n) : MvPolynomial (Fin n) R) else 0)).prod = 0 := by
        apply List.prod_eq_zero
        exact List.mem_map.mpr ⟨i,hi,dite_eq_right (not_lt.mpr hout)⟩
      simp only [trim,List.filter_cons,decide_eq_false h,Bool.false_eq_true,ite_false] at *
      simp only [decodePoly,List.map_cons,List.sum_cons,hz,mul_zero,zero_add] at *
      exact ih

abbrev Op := ZeroJoin.Code

def OpBound (k m : ℕ) (p : Op) : Prop := Bound m p ∧ ∀ a ∈ p, Bound k a.2

def clip (k m : ℕ) (p : Op) : Op := (trim m p).map fun a => (a.1,trim k a.2)

theorem bound_clip (k m : ℕ) (p : Op) : OpBound k m (clip k m p) := by
  simp only [OpBound,Bound,clip,List.forall_mem_map]
  exact ⟨bound_trim _ _,fun _ _ => bound_trim _ _⟩

private theorem map_same {l : List α} {f : α → α} (h : ∀ a ∈ l, f a = a) : l.map f = l :=
  (List.map_congr_left (g := id) h).trans (List.map_id _)

theorem clip_of_bound {k m : ℕ} {p : Op} (h : OpBound k m p) : clip k m p = p := by
  rw [clip,trim_of_bound h.1]
  exact map_same fun a ha => by rw [trim_of_bound (h.2 a ha)]

theorem unpack_clip (k m : ℕ) (p : Op) : unpack k m (clip k m p) = unpack k m p := by
  unfold unpack
  refine Eq.trans ?_ (decode_trim (decodePoly (id : ℤ → ℤ) k) m p)
  simp only [clip,decodePoly,List.map_map,Function.comp_def]
  exact congrArg List.sum (List.map_congr_left fun a _ =>
    congrArg (fun x => MvPolynomial.C x * _) (decode_trim (id : ℤ → ℤ) k a.2))

@[simp] theorem read_clip {U : Type} [CommRing U] {k : ℕ} (l : Fin k → U) (d : ℕ) (p : Op) :
    readPoly l d (clip k d p) = readPoly l d p := by rw [readPoly,readPoly,unpack_clip]

@[simp] theorem join_clip {U : Type} [CommRing U] {k : ℕ} (l : Fin k → U) (d : ℕ) (p : Op) :
    readJoin l d (clip k (d + d) p) = readJoin l d p := by
  simp only [readJoin,unpackSum,unpack_clip]

abbrev objN (c : Input) := c.2.2.1.1.length
abbrev arrN (c : Input) := c.2.1.2.length

def Ranges (c : Input) : Prop :=
  let k := objN c
  let d := arrN c
  (∀ p ∈ c.2.1.1, OpBound k d p) ∧ (∀ p ∈ c.2.1.2, OpBound k (d + d) p) ∧
  (∀ p ∈ c.2.2.1.1, OpBound k d p) ∧ (∀ p ∈ c.2.2.1.2, OpBound k d p) ∧
  (∀ p ∈ c.2.2.2.1, Bound k p) ∧ (∀ p ∈ c.2.2.2.2, Bound k p)

def prune (c : Input) : Input :=
  let k := objN c
  let d := arrN c
  (c.1,(c.2.1.1.map (clip k d),c.2.1.2.map (clip k (d+d))),
    (c.2.2.1.1.map (clip k d),c.2.2.1.2.map (clip k d)),
    (c.2.2.2.1.map (trim k),c.2.2.2.2.map (trim k)))

@[effect] theorem eff_ranges : Eff Ranges := by
  eff_intro c
  unfold Ranges objN arrN OpBound Bound
  eff

theorem computable_prune : Computable prune := by
  apply eff_iff_computable.mp
  eff_intro c
  unfold prune objN arrN clip trim
  eff

theorem ranges_prune (c : Input) : Ranges (prune c) := by
  simp only [Ranges,objN,arrN,prune,List.length_map,List.forall_mem_map]
  exact ⟨fun _ _ => bound_clip _ _ _,fun _ _ => bound_clip _ _ _,
    fun _ _ => bound_clip _ _ _,fun _ _ => bound_clip _ _ _,
    fun _ _ => bound_trim _ _,fun _ _ => bound_trim _ _⟩

theorem prune_of_ranges {c : Input} (h : Ranges c) : prune c = c := by
  obtain ⟨a,b,d,e,f,g⟩ := h
  unfold prune
  dsimp only
  rw [map_same (fun p hp => clip_of_bound (a p hp)),
    map_same (fun p hp => clip_of_bound (b p hp)),
    map_same (fun p hp => clip_of_bound (d p hp)),
    map_same (fun p hp => clip_of_bound (e p hp)),
    map_same (fun p hp => trim_of_bound (f p hp)),
    map_same (fun p hp => trim_of_bound (g p hp))]

@[simp] theorem prune_idem (c : Input) : prune (prune c) = prune c :=
  prune_of_ranges (ranges_prune c)

theorem readable_prune (c : Input) : Readable (prune c) ↔ Readable c := by
  have h : Arity (prune c) ↔ Arity c := by simp only [Arity,prune,List.length_map]
  exact and_congr h Iff.rfl

private theorem liftOps {n k m : ℕ} {a b : List Op} {f : Fin n → Op}
    (ha : a = List.ofFn f) (hb : b.map (clip k m) = a.map (clip k m)) :
    ∃ g : Fin n → Op, b = List.ofFn g ∧ ∀ j, clip k m (g j) = clip k m (f j) := by
  rw [ha] at hb
  have hl := congrArg List.length hb
  simp only [List.length_map,List.length_ofFn] at hl
  have hx : ∃ g : Fin n → Op, b = List.ofFn g := by subst n; exact ⟨b.get,by simp⟩
  obtain ⟨g,hg⟩ := hx
  rw [hg,List.map_ofFn,List.map_ofFn] at hb
  exact ⟨g,hg,congrFun (List.ofFn_injective hb)⟩

private theorem liftEqns (K : IntermediateField ℚ ℂ) [NumberField K] {k : ℕ}
    {a b : List Equation} (h : b.map (trim k) = a.map (trim k)) :
    b.map (decodePoly (integer K) k) = a.map (decodePoly (integer K) k) := by
  have hx := congrArg (List.map (decodePoly (integer K) k)) h
  simp only [List.map_map,Function.comp_def,decode_trim] at hx
  exact hx

/-- A common pruned presentation suffices for transfer in either direction.
The object and arrow rings, stack, tests and progress witness stay fixed. -/
theorem transfer {c z : Input} (he : prune z = prune c)
    {R : List Word → Prop} (hR : Interprets.{u,v} c R) : Interprets.{u,v} z R := by
  cases hR with
  | chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE progress =>
    let := coefficients T
    let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
    have hc : objN c = k := by rw [objN,rep.source,List.length_ofFn]
    have hd : arrN c = d := by rw [arrN,rep.comp,List.length_ofFn]
    have hz : objN z = k := by
      have hx := congrArg objN he
      simp only [objN,prune,List.length_map] at hx
      exact hx.trans hc
    have hw : arrN z = d := by
      have hx := congrArg arrN he
      simp only [arrN,prune,List.length_map] at hx
      exact hx.trans hd
    simp only [prune,hz,hw,hc,hd,Prod.mk.injEq] at he
    obtain ⟨fields,⟨hv',hp'⟩,⟨hq',hi'⟩,he',hu'⟩ := he
    obtain ⟨v',rv,hv'⟩ := liftOps rep.rel hv'
    obtain ⟨p',rp,hp'⟩ := liftOps rep.comp hp'
    obtain ⟨q',rq,hq'⟩ := liftOps rep.source hq'
    obtain ⟨i',ri,hi'⟩ := liftOps rep.inv hi'
    have rz : PlaceRaw.Represents z K rows v' p' q' E unitCode i' :=
      ⟨by rw [fields]; exact rep.field,by rw [fields]; exact rep.places,rv,rp,rq,ri,
        (liftEqns K he').trans rep.eqns,(liftEqns K hu').trans rep.unit⟩
    have rel (j) : readPoly T.l d (v' j) = readPoly T.l d (v j) := by
      simpa only [read_clip] using congrArg (readPoly T.l d) (hv' j)
    have src (j) : readPoly T.l d (q' j) = readPoly T.l d (q j) := by
      simpa only [read_clip] using congrArg (readPoly T.l d) (hq' j)
    have inv (j) : readPoly T.l d (i' j) = readPoly T.l d (invCode j) := by
      simpa only [read_clip] using congrArg (readPoly T.l d) (hi' j)
    have comp (j) : readJoin T.l d (p' j) = readJoin T.l d (p j) := by
      simpa only [join_clip] using congrArg (readJoin T.l d) (hp' j)
    exact .chart K rows d w k r v' p' q' E unitCode i' rz S h D F t U A B T
      ((funext rel).trans hv) (by simp only [inv,comp]; exact H)
      (by simp only [src]; exact hq) hE progress

theorem interprets_prune (c : Input) (R : List Word → Prop) :
    Interprets.{u,v} (prune c) R ↔ Interprets.{u,v} c R :=
  ⟨transfer (prune_idem c).symm,transfer (prune_idem c)⟩

/-- Combine variable pruning and scalar naming. -/
def prepare (c : Input) : Input := normalize (prune c)

theorem computable_prepare : Computable prepare := computable_normalize.comp computable_prune

theorem ranges_prepare (c : Input) : Ranges (prepare c) := by
  obtain ⟨a,b,d,e,f,g⟩ := ranges_prune c
  refine ⟨a,b,d,e,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    simpa only [Bound,eqCode,List.forall_mem_map,prepare,PlaceNormalize.normalize,objN] using f q hq
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    simpa only [Bound,eqCode,List.forall_mem_map,prepare,PlaceNormalize.normalize,objN] using g q hq

theorem strict_prepare (c : Input) : Strict (prepare c) := strict_normalize _

@[simp] theorem prepare_idem (c : Input) : prepare (prepare c) = prepare c := by
  rw [prepare.eq_def (prepare c),prune_of_ranges (ranges_prepare c)]
  exact normalize_idem _

theorem readable_prepare (c : Input) : Readable (prepare c) ↔ Readable c :=
  (readable_normalize _).trans (readable_prune c)

theorem interprets_prepare (c : Input) (R : List Word → Prop) :
    Interprets.{u,v} (prepare c) R ↔ Interprets.{u,v} c R :=
  (interprets_normalize _ R).trans (interprets_prune c R)

/-- This stricter format checks all variable ranges, integers, isolating
intervals, operation arities and the list of distinct prime ideals. -/
def WellFormed (c : Input) : Prop := Ranges c ∧ Strict c ∧ Readable c

theorem computable_wellFormed : ComputablePred WellFormed := by
  apply computablePred_iff_computable_decide.mpr
  apply eff_iff_computable.mp
  eff_intro c
  unfold WellFormed
  eff

theorem wellFormed_prepare (c : Input) : WellFormed (prepare c) ↔ Decodes c :=
  ⟨fun h => (readable_iff c).mp ((readable_prepare c).mp h.2.2),
    fun h => ⟨ranges_prepare c,strict_prepare c,(readable_prepare c).mpr ((readable_iff c).mpr h)⟩⟩

/-- Recover a checked representative of every legacy arithmetic input.
`none` reports failure of arithmetic decoding, never failed geometry. -/
def parse (c : Input) : Option Input := if Readable c then some (prepare c) else none

theorem computable_parse : Computable parse := by
  apply eff_iff_computable.mp
  have hp := eff_iff_computable.mpr computable_prepare
  eff_intro c
  unfold parse
  eff

theorem parse_none (c : Input) : parse c = none ↔ ¬ Decodes c := by
  simp [parse,readable_iff]

theorem parse_some (c z : Input) : parse c = some z ↔ z = prepare c ∧ WellFormed z := by
  by_cases h : Readable c
  · have hz := (wellFormed_prepare c).mpr ((readable_iff c).mp h)
    simp only [parse,ite_eq_left h,Option.some.injEq]
    exact ⟨fun e => e ▸ (show prepare c = prepare c ∧ WellFormed (prepare c) from ⟨rfl,hz⟩),
      fun a => a.1.symm⟩
  · rw [(parse_none c).mpr (mt (readable_iff c).mpr h)]
    exact ⟨fun h => (nomatch h),fun ⟨hz,hw⟩ => (h ((readable_prepare c).mp (hz ▸ hw.2.2))).elim⟩

theorem parse_spec (c : Input) (R : List Word → Prop) :
    Interprets.{u,v} c R ↔ ∃ z, parse c = some z ∧ Interprets.{u,v} z R := by
  constructor
  · intro h
    exact ⟨prepare c,by rw [parse,ite_eq_left (readable_of_interprets h)],(interprets_prepare c R).mpr h⟩
  · rintro ⟨z,hz,hr⟩
    rw [(parse_some c z).mp hz |>.1] at hr
    exact (interprets_prepare c R).mp hr

/-- The transformed arithmetic tuple is explicit. Polynomials for the
relations, composition, source and inverse are changed only in syntax. -/
theorem represents_prepare {c : Input} {K : IntermediateField ℚ ℂ} [NumberField K]
    {rows : List (List (𝓞 K))} {d w k r : ℕ} {v : Fin w → Op} {p : Fin d → Op} {q : Fin k → Op}
    {E : Fin r → MvPolynomial (Fin k) (𝓞 K)} {unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)}
    {invCode : Fin d → Op} (rep : PlaceRaw.Represents c K rows v p q E unitCode invCode) :
    PlaceRaw.Represents (prepare c) K rows (clip k d ∘ v) (clip k (d+d) ∘ p) (clip k d ∘ q)
      E unitCode (clip k d ∘ invCode) := by
  apply (PlaceNormalize.represents_iff _ _ _ _ _ _ _ _ _).mpr
  have hc : objN c = k := by rw [objN,rep.source,List.length_ofFn]
  have hd : arrN c = d := by rw [arrN,rep.comp,List.length_ofFn]
  refine ⟨rep.field,rep.places,?_,?_,?_,?_,?_,?_⟩
  · simp only [prune,hc,hd,rep.rel,List.map_ofFn]
  · simp only [prune,hc,hd,rep.comp,List.map_ofFn]
  · simp only [prune,hc,hd,rep.source,List.map_ofFn]
  · simp only [prune,hc,hd,rep.inv,List.map_ofFn]
  · simp only [prune,hc,List.map_map,Function.comp_def,decode_trim]
    exact rep.eqns
  · simp only [prune,hc,List.map_map,Function.comp_def,decode_trim]
    exact rep.unit

/-- Effective construction of a fixed point of preprocessing, starting
with the ordinary typed arithmetic equations. -/
theorem can_pack_prepared :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT rows : List (List (𝓞 K)), INPUT d w k r : ℕ,
      INPUT v : Fin w → Op, INPUT p : Fin d → Op, INPUT q : Fin k → Op,
      INPUT E : Fin r → MvPolynomial (Fin k) (𝓞 K),
      INPUT unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K), INPUT invCode : Fin d → Op,
      FIND c : Input, prepare c = c ∧ Strict c ∧ Ranges c ∧
        PlaceRaw.Represents c K rows (clip k d ∘ v) (clip k (d+d) ∘ p) (clip k d ∘ q)
          E unitCode (clip k d ∘ invCode) ∧
        ∀ S : Finset (FinPlace K), Presents S rows → WellFormed c) := by
  have hp := eff_iff_computable.mpr computable_prepare
  eff_intro K _ hK rows d w k r v p q E unitCode invCode
  eff_obtain c hc := can_pack_input K rows d w k r v p q E unitCode invCode
  all_goals try eff
  eff_use prepare c
  · eff
  exact ⟨prepare_idem c,strict_prepare c,ranges_prepare c,represents_prepare hc,
    fun _ hs => (wellFormed_prepare c).mpr ((readable_iff c).mp (readable_of_represents hc hs))⟩

/-- For an affine atlas one can choose the actual well-formed equations and
field/places before the stack or proof of termination is supplied. -/
theorem affine_prepared {K : IntermediateField ℚ ℂ} [NumberField K]
    {rows : List (List (𝓞 K))} {S : Finset (FinPlace K)} (h : Presents S rows)
    (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
    [IsAffine D.U] [LocallyOfFiniteType D.p] :
    ∃ (U A B : Type) (_ : CommRing U) (_ : CommRing A) (_ : CommRing B)
      (_ : Algebra U A) (d w k : ℕ) (T : Chart D U A B d w k) (c : Input),
      WellFormed c ∧ parse c = some c ∧
      ∀ (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
        [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
        [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
        (t : Tests F D), PlaceFiber.NormalStepAt D (affineMap K ℂ ≫ h.generic) →
        Interprets.{u,v} c (ExactList T t.present h.generic) := by
  obtain ⟨U,A,B,_,_,_,_,d,w,k,T,c,hc,hi⟩ := affine_input.{u,v} h D
  have hw := (wellFormed_prepare c).mpr ((check_iff c).mp hc)
  refine ⟨U,A,B,_,_,_,_,d,w,k,T,prepare c,hw,(parse_some _ _).mpr ⟨(prepare_idem c).symm,hw⟩,?_⟩
  intro F _ _ t step
  exact (interprets_prepare c _).mpr (hi F t step)

open Active Positive.PathGeneration

/-- A single program factors through `parse` on *all* finite inputs. Every
successful list has canonical scalar names. For each genuine interpretation,
the list is complete and its count is exact. -/
theorem partrec_prepared :
    ∃ f : Input →. List Word, Partrec f ∧ Partrec (count f) ∧
      (∀ c, f c = (Part.ofOption (parse c)).bind f) ∧
      (∀ c, ¬ Decodes c → f c = Part.none) ∧
      (∀ c l, l ∈ f c → ∀ w ∈ l, Named w ∧ canon w = w) ∧
      (∀ c R, Interprets.{u,v} c R → ∃ l ∈ f c, R l ∧ l.Nodup ∧ count f c = Part.some l.length) ∧
      Covers.{u,v} f (fun J =>
        (∃ L : RealLocalLift.{i} J, L.cover.SingleModelEstimate) ∨ TheoremSix.Input J) := by
  obtain ⟨f,hf,_,_,bad,named,ok,_⟩ := partrec_normalized.{u,v,i}
  let g := fun c => f (prepare c)
  have hg : Partrec g := hf.comp computable_prepare
  have no (c) (hc : ¬ Decodes c) : g c = Part.none :=
    bad _ (mt ((readable_prepare c).trans (readable_iff c)).mp hc)
  have good (c R) (h : Interprets.{u,v} c R) :
      ∃ l ∈ g c, R l ∧ l.Nodup ∧ count g c = Part.some l.length :=
    ok _ _ ((interprets_prepare c R).mpr h)
  refine ⟨g,hg,partrec_count hg,?_,no,fun c => named (prepare c),good,covers_of_interprets ?_⟩
  · intro c
    by_cases hc : Readable c
    · rw [parse,ite_eq_left hc]
      change g c = (Part.some (prepare c)).bind g
      rw [Part.bind_some]
      simp only [g,prepare_idem]
    · have h := mt (readable_iff c).mpr hc
      rw [no c h,(parse_none c).mpr h]
      change Part.none = Part.none.bind g
      rw [Part.bind_none]
  · intro c R h
    obtain ⟨l,hl,hr,_⟩ := good c R h
    exact ⟨l,hl,hr⟩

#print axioms decode_trim
#print axioms unpack_clip
#print axioms computable_prune
#print axioms transfer
#print axioms computable_prepare
#print axioms interprets_prepare
#print axioms prepare_idem
#print axioms computable_wellFormed
#print axioms wellFormed_prepare
#print axioms computable_parse
#print axioms parse_none
#print axioms parse_some
#print axioms parse_spec
#print axioms represents_prepare
#print axioms can_pack_prepared
#print axioms affine_prepared
#print axioms partrec_prepared
end Positive.Output.PlaceSyntax
end
