import PlaceDecodeSearch

/-!
# Affine integral inputs and counting the eligible isomorphism classes

The chart uses arrow coordinates relative to the target. The target projection
is then the coefficient map. Operation equations are the ones read by `PlaceRaw`.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
universe u v i
namespace Positive.Output.PlaceCount
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation Active Positive.PathGeneration
open Descent AtlasComparison AtlasYoneda StackTransport

/-- Surjectivity of the finite input format on the typed equations. -/
theorem exists_input (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
    {d w k r : ℕ} (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
    (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
    (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code) :
    ∃ c, PlaceRaw.Represents c K rows v p q E unitCode invCode := by
  obtain ⟨l, hl⟩ := exists_genField K
  obtain ⟨names, hn⟩ := surjective_decodeComplex.list_map l
  have hi : Function.Surjective (integer K) := by
    intro x
    obtain ⟨c,hc⟩ := surjective_decodeComplex (inclQbar K (x : K))
    exact ⟨c,integer_eq hc⟩
  obtain ⟨ps,hps⟩ := hi.list_map.list_map rows
  have hp := (surjective_decodePoly (integer K) k hi).list_map
  obtain ⟨es,he⟩ := hp (List.ofFn E)
  obtain ⟨us,hu⟩ := hp (List.ofFn unitCode)
  exact ⟨((names,ps),(List.ofFn v,List.ofFn p),(List.ofFn q,List.ofFn invCode),(es,us)),
    hl.trans (congrArg genField hn.symm),hps,rfl,rfl,rfl,rfl,he,hu⟩

section Affine
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  (D : Atlas (placeOpen K s).toScheme) [IsAffine D.U]

omit [NumberField K] in
/-- The finite diagonal supplies affineness of the arrow scheme. -/
theorem arrows_affine : IsAffine D.R := by
  have : IsAffineHom (D.p ≫ (placeOpen K s).ι) := inferInstance
  have : IsAffineHom D.p := IsAffineHom.of_comp D.p (placeOpen K s).ι
  have := isAffine_of_isAffineHom (pullback.fst D.p D.p)
  exact isAffine_of_isAffineHom (pullback.lift D.s D.t D.over)

/-- Coordinates on the original affine chart, with the target as structure
map. Neither a presentation of the arrow ring nor one of the double arrows
is required as an extra geometric hypothesis. -/
theorem affine_chart [LocallyOfFiniteType D.p] :
    ∃ (U A B : Type) (_ : CommRing U) (_ : CommRing A) (_ : CommRing B)
      (_ : Algebra U A) (d w k : ℕ), Nonempty (Chart D U A B d w k) := by
  have := arrows_affine D
  have := isAffine_of_isAffineHom (pullback.fst D.t D.s)
  let U : Type := Γ(D.U, ⊤)
  let A : Type := Γ(D.R, ⊤)
  let B : Type := Γ(pullback D.t D.s, ⊤)
  let u : D.U ≅ Spec (CommRingCat.of U) := D.U.isoSpec
  let r : D.R ≅ Spec (CommRingCat.of A) := D.R.isoSpec
  let b : pullback D.t D.s ≅ Spec (CommRingCat.of B) := (pullback D.t D.s).isoSpec
  let : Algebra U A := (ZeroJoin.pull r u D.t).toAlgebra
  have hfp : Algebra.FinitePresentation U A := by
    apply RingHom.finitePresentation_algebraMap.mp
    change (CommRingCat.ofHom (ZeroJoin.pull r u D.t)).hom.FinitePresentation
    rw [← LocallyOfFinitePresentation.SpecMap_iff, ZeroJoin.pull_spec]
    infer_instance
  let j := Iso.refl (Spec (CommRingCat.of (𝓞 K)))
  let : Algebra (𝓞 K) U := (ZeroJoin.pull u j (D.p ≫ (placeOpen K s).ι)).toAlgebra
  have hft : Algebra.FiniteType (𝓞 K) U := by
    apply RingHom.finiteType_algebraMap.mp
    change (CommRingCat.ofHom (ZeroJoin.pull u j (D.p ≫ (placeOpen K s).ι))).hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    rw [ZeroJoin.pull_spec]
    infer_instance
  obtain ⟨z,hz⟩ := (Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ (𝓞 K)) hft).out
  refine ⟨U,A,B,_,_,_,_,_,_,_,⟨u,r,b,rfl,Algebra.Presentation.ofFinitePresentation U A,
    z.toList.get,?_⟩⟩
  have hr : Set.range z.toList.get = (z : Set U) := by
    ext x
    rw [Set.mem_range, ← List.mem_iff_get, Finset.mem_toList, Finset.mem_coe]
  rw [hr]
  rw [Algebra.adjoin_int] at hz
  exact congrArg Subalgebra.toSubring hz
end Affine

/-- Count distinct words on arbitrary finite outputs. -/
def tally (l : List Word) : ℕ := l.dedup.length

theorem computable_tally : Computable tally := by
  apply eff_iff_computable.mp
  eff_intro l
  unfold tally
  eff

/-- The finite graph of the statistic is decidable, even off the promise. -/
theorem computable_tally_graph :
    ComputablePred fun z : List Word × ℕ => tally z.1 = z.2 := by
  apply computablePred_iff_computable_decide.mpr
  apply eff_iff_computable.mp
  have ht := eff_iff_computable.mpr computable_tally
  eff_intro z
  eff

theorem tally_eq_card (l : List Word) : tally l = l.toFinset.card := by
  unfold tally
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup l), List.toFinset_dedup]

/-- Mapping a successful reply leaves divergence untouched. -/
def count (f : Input →. List Word) (c : Input) : Part ℕ := (f c).map tally

variable {f : Input →. List Word}

theorem partrec_count (hf : Partrec f) : Partrec (count f) :=
  hf.map (computable_tally.comp Computable.snd).to₂

theorem count_dom (f : Input →. List Word) (c : Input) :
    (count f c).Dom ↔ (f c).Dom := Iff.rfl

theorem count_graph (f : Input →. List Word) (c : Input) (n : ℕ) :
    n ∈ count f c ↔ ∃ l ∈ f c, l.toFinset.card = n := by
  simp only [count, Part.mem_map_iff, tally_eq_card]

private theorem graph_re {α : Type} [Primcodable α] {g : α →. ℕ} (hg : Partrec g) :
    REPred fun z : α × ℕ => z.2 ∈ g z.1 := by
  have ht : Computable (fun x : (α × ℕ) × ℕ => decide (x.1.2 = x.2)) :=
    (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).computablePred.decide
  have test : Partrec₂ (fun (z : α × ℕ) (n : ℕ) =>
      cond (decide (z.2 = n)) (Part.some ()) Part.none) :=
    Partrec.cond ht (Partrec.const' (Part.some ())) (Partrec.const' Part.none)
  apply ((hg.comp Computable.fst).bind test).dom_re.of_eq
  intro z
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨n,hn,he⟩ := Part.mem_bind_iff.mp hu
    by_cases h : z.2 = n
    · exact h.symm ▸ hn
    · simp [h] at he
  · exact fun h => ⟨(), Part.mem_bind_iff.mpr ⟨z.2,h,by simp⟩⟩

theorem re_count_graph (hf : Partrec f) : REPred fun z : Input × ℕ => z.2 ∈ count f z.1 :=
  graph_re (partrec_count hf)

open Encodable Nat.Partrec.Code in
private theorem bounded {α : Type} [Primcodable α] {g : α →. ℕ} (hg : Partrec g) :
    ∃ p : α × ℕ × ℕ → Prop, PrimrecPred p ∧
      (∀ c n, n ∈ g c ↔ ∃ t, p (c,n,t)) ∧
      (∀ c, (g c).Dom ↔ ∃ n t, p (c,n,t)) ∧
      ∀ c n t t', t ≤ t' → p (c,n,t) → p (c,n,t') := by
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.mp hg
  let p := fun z : α × ℕ × ℕ => evaln z.2.2 e (encode z.1) = some (encode z.2.1)
  have hp : PrimrecPred p := Primrec.eq.comp
    (primrec_evaln.comp (((Primrec.snd.comp Primrec.snd).pair (Primrec.const e)).pair
      (Primrec.encode.comp Primrec.fst)))
    (Primrec.option_some.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)))
  have hm (c : α) (n : ℕ) : n ∈ g c ↔ ∃ t, p (c,n,t) := by
    change n ∈ g c ↔ ∃ t, encode n ∈ evaln t e (encode c)
    rw [← evaln_complete, he]
    simp [Part.mem_map_iff, encodek]
  refine ⟨p,hp,hm,fun c => ?_,fun _ _ _ _ h h' => evaln_mono h h'⟩
  rw [Part.dom_iff_mem]
  exact exists_congr (hm c)

/-- One primitive recursive bounded graph test. Its existential projection
is exactly the partial graph. A successful bound remains successful. -/
theorem bounded_graph (hf : Partrec f) :
    ∃ p : Input × ℕ × ℕ → Prop, PrimrecPred p ∧
      (∀ c n, n ∈ count f c ↔ ∃ t, p (c,n,t)) ∧
      (∀ c, (f c).Dom ↔ ∃ n t, p (c,n,t)) ∧
      ∀ c n t t', t ≤ t' → p (c,n,t) → p (c,n,t') :=
  bounded (partrec_count hf)

section Inputs
variable {K : IntermediateField ℚ ℂ} [NumberField K] {rows : List (List (𝓞 K))}
    {S : Finset (FinPlace K)} (h : Presents S rows)
    {D : Atlas (placeOpen K (products rows)).toScheme} [GroupoidLaws D]
    {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
    {d w k : ℕ} (T : Chart D U A B d w k)

/-- Choose the equations and the code before a stack or any geometric
termination argument is supplied. -/
theorem chart_input :
    ∃ c : Input, check c = true ∧
      ∀ (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
        [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
        [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
        (t : Tests F D), PlaceFiber.NormalStepAt D (affineMap K ℂ ≫ h.generic) →
        Interprets.{u,v} c (ExactList T t.present h.generic) := by
  let := coefficients T
  obtain ⟨r,v,p,q,E,unitCode,invCode,hv,H,hq,hE⟩ := exists_original_codes T
  obtain ⟨c,rep⟩ := exists_input K rows v p q E unitCode invCode
  refine ⟨c,(check_iff c).mpr ((readable_iff c).mp (readable_of_represents rep h)),?_⟩
  intro F _ _ t progress
  exact .chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE progress

/-- Definition 1.1, in target-relative coordinates. The input uses the
original object and arrow schemes, fixed place and marking of the base. -/
theorem affine_input (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
    [IsAffine D.U] [LocallyOfFiniteType D.p] :
    ∃ (U A B : Type) (_ : CommRing U) (_ : CommRing A) (_ : CommRing B)
      (_ : Algebra U A) (d w k : ℕ) (T : Chart D U A B d w k) (c : Input), check c = true ∧
      ∀ (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
        [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
        [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
        (t : Tests F D), PlaceFiber.NormalStepAt D (affineMap K ℂ ≫ h.generic) →
        Interprets.{u,v} c (ExactList T t.present h.generic) := by
  obtain ⟨U,A,B,_,_,_,_,d,w,k,⟨T⟩⟩ := affine_chart D
  exact ⟨U,A,B,_,_,_,_,d,w,k,T,chart_input h T⟩
end Inputs

/-- A genuine answer counts eligible generic isomorphism classes. Finiteness
is explicit so that a zero count unambiguously denotes the empty skeleton. -/
theorem exact_count {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
    {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
    {d w k : ℕ} {T : Chart D U A B d w k}
    {F : Target.{v,u} (placeOpen K s).toScheme} {M : Presentation F D}
    {b : Sp K ⟶ (placeOpen K s).toScheme} {l : List Word} {c : Input}
    (hl : l ∈ f c) (h : ExactList T M b l) :
    Finite (Skeleton (restrictStack F b).EssImageSubcategory) ∧ l.dedup = l ∧
    count f c = Part.some (Nat.card (Skeleton (restrictStack F b).EssImageSubcategory)) := by
  obtain ⟨e,_⟩ := h.classes
  refine ⟨Finite.of_injective e e.injective, h.distinct.dedup, Part.eq_some_iff.mpr ?_⟩
  exact (Part.mem_map_iff tally).mpr ⟨l,hl,by rw [tally,h.distinct.dedup,h.count]⟩

/-- The same guarded search supplies the words and their count. The domain
is recursively enumerable, lies in the readable inputs and includes every
correct interpretation. No termination test on arbitrary inputs is asserted. -/
theorem partrec_exact_count :
    ∃ f : Input →. List Word, Partrec f ∧ Partrec (count f) ∧
      (REPred fun z : Input × ℕ => z.2 ∈ count f z.1) ∧
      (REPred fun c => (count f c).Dom) ∧
      (∀ c, (count f c).Dom → Readable c) ∧
      (∀ c R, Interprets.{u,v} c R → ∃ l ∈ f c, R l ∧ l.Nodup ∧ count f c = Part.some l.length) ∧
      Covers.{u,v} f (fun J =>
        (∃ L : RealLocalLift.{i} J, L.cover.SingleModelEstimate) ∨ TheoremSix.Input J) := by
  obtain ⟨f,hf,bad,ok,cover⟩ := partrec_guarded.{u,v,i}
  refine ⟨f,hf,partrec_count hf,re_count_graph hf,(partrec_count hf).dom_re,?_,?_,cover⟩
  · intro c hc
    rw [count_dom] at hc
    by_contra h
    rw [bad c h] at hc
    exact hc
  · intro c R h
    obtain ⟨l,hl,hr⟩ := ok c R h
    have nd : l.Nodup := by
      cases h with
      | chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE progress =>
        let := coefficients T
        let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
        exact hr.distinct
    refine ⟨l,hl,hr,nd,Part.eq_some_iff.mpr ?_⟩
    exact (Part.mem_map_iff tally).mpr ⟨l,hl,by rw [tally,nd.dedup]⟩

#print axioms exists_input
#print axioms arrows_affine
#print axioms affine_chart
#print axioms chart_input
#print axioms affine_input
#print axioms computable_tally_graph
#print axioms count_graph
#print axioms count_dom
#print axioms re_count_graph
#print axioms bounded_graph
#print axioms exact_count
#print axioms partrec_exact_count
end Positive.Output.PlaceCount
end
