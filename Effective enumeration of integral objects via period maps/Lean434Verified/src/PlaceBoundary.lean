import PlaceDeep
import EmbeddingSearch
import HiggsBoundaryChoice
import HiggsLocalMonodromy

/-!
# Conditional §5.1 on the actual maximal window boundary

The only input to `program` is the finite arithmetic code. The standard SNC
completion is chosen before the lift; the frame, transport group, and divisor
are those of the lift itself. Bigness of its log canonical line is a hypothesis,
not a consequence of the construction. We also allow one good completion per
patch without asking that the standard choice work.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped Classical
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v i
namespace Positive.Output.PlaceBoundary
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open Active Positive.PathGeneration

section Geometry
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Active.LogPullback
open Positive.PathGeneration.FlagIsometry Active.PolarizedCover
attribute [local instance] PolarizedCover.addW PolarizedCover.modW PolarizedCover.normV
  PolarizedCover.modV PolarizedCover.finV PolarizedCover.count PolarizedCover.flagAction
  WindowCompletion.inc WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
variable {S : Scheme.{0}} {D : Atlas S} {J : ComplexAtlas D}

/-- The compactification depends only on the immersed patch. -/
def standardWindow (I : ImmersedPatch J) : WindowCompletion I.patch.O :=
  Classical.choice I.patch.exists_windowCompletion

/-- All data except positivity are obtained from the actual lift. In particular
there is no divisor to provide or disc test to check in the input. -/
theorem standard_data (P : PolarizedCover J) (I : ImmersedPatch J) :
    letI := finiteDimensional_real P.b
    let W := standardWindow I
    let F := P.boundaryFrame I
    let C := P.windowBoundary I W
    SNC W.T.π C ∧ W.tori.divisor ((P.windowRestriction I).selected W.tori) = C ∧
      IsGreatest {E : Set W.T.X | IsClosed E ∧ (boundaryIdeal E).IsCartier ∧
        E ⊆ (Set.range W.j.hom)ᶜ ∧ DiscTest F.B F.C.covering F.C.laws W.j E} C := by
  let := finiteDimensional_real P.b
  obtain ⟨snc,largest⟩ := P.windowBoundary_spec I (standardWindow I)
  exact ⟨snc,P.windowBoundary_from_monodromy I (standardWindow I),largest⟩

/-- The residual question for one internally chosen model per patch. -/
def BigStandard (P : PolarizedCover J) : Prop :=
  ∀ I : ImmersedPatch J, let W := standardWindow I
    Big (logCanonical W.T.π (P.windowBoundary I W))

/-- Weaker version: the completion may be chosen with the proof of bigness. -/
def BigOnSome (P : PolarizedCover J) : Prop :=
  ∀ I : ImmersedPatch J, ∃ W : WindowCompletion I.patch.O,
    Big (logCanonical W.T.π (P.windowBoundary I W))

theorem BigStandard.some {P : PolarizedCover J} (h : BigStandard P) : BigOnSome P :=
  fun I ↦ ⟨standardWindow I,h I⟩

/-- The same concrete question expressed only in terms of transport on tori. -/
theorem bigStandard_iff_monodromy (P : PolarizedCover J) :
    letI := finiteDimensional_real P.b
    BigStandard P ↔ ∀ I : ImmersedPatch J, let W := standardWindow I
      Big (logCanonical W.T.π (W.tori.divisor ((P.windowRestriction I).selected W.tori))) := by
  let := finiteDimensional_real P.b
  apply forall_congr'
  intro I
  dsimp only
  rw [(standard_data P I).2.1]

open Filter Positive.OrderComparison Positive.Resolved
attribute [local instance] FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT

/-- This is an auxiliary ample line on the standard completion. Its positivity
is independent of that of the logarithmic canonical line. -/
def auxiliary (I : ImmersedPatch J) : (standardWindow I).T.X.Line :=
  (IsProjective.exists_isAmple (standardWindow I).T.π).choose

theorem auxiliary_big (I : ImmersedPatch J) : Big (auxiliary I) :=
  (IsProjective.exists_isAmple (standardWindow I).T.π).choose_spec.big

/-- The actual restriction, a common completion and an auxiliary line work at
all prescribed depths. This theorem requires no logarithmic bigness. -/
theorem standard_twists (P : PolarizedCover J) (I : ImmersedPatch J) (l : ℕ) :
    letI := finiteDimensional_real P.b
    let W := standardWindow I
    let H := auxiliary I
    let r := P.windowRestriction I
    Big H ∧ ∃ T : r.Twisted W H l,
      Big (T.B.twist H l) ∧ Big (T.B.twist H l / boundaryLine T.B.boundary.divisor) := by
  let := finiteDimensional_real P.b
  obtain ⟨T⟩ := (P.windowRestriction I).exists_twisted (standardWindow I) (auxiliary_big I) l
  exact ⟨auxiliary_big I,T,T.two_big⟩

/-- Even if the positive completion is not the standard one, its maximal
boundary controls *every* twisted model on the standard completion at every
sufficiently large weight. We do not infer bigness of the standard boundary. -/
theorem eventually_comparison (P : PolarizedCover J) (I : ImmersedPatch J)
    (h : ∃ V : WindowCompletion I.patch.O,
      Big (logCanonical V.T.π (P.windowBoundary I V))) :
    letI := finiteDimensional_real P.b
    let W := standardWindow I
    let H := auxiliary I
    let r := P.windowRestriction I
    ∀ᶠ l : ℕ in atTop, 0 < l ∧ ∀ T : r.Twisted W H l, T.B.Comparison H l := by
  let := finiteDimensional_real P.b
  obtain ⟨V,hV⟩ := h
  have spec := P.windowBoundary_spec I V
  have test := spec.2.1.2.2.2
  apply ((eventually_gt_atTop (0 : ℕ)).and (test.eventually_onModels V.dense spec.1.nc
    spec.2.1.2.2.1 hV (standardWindow I).snc.nc (auxiliary I))).mono
  rintro l ⟨hl,hall⟩
  refine ⟨hl,fun T => ?_⟩
  have := T.B.integral
  have := T.B.smooth
  have := T.B.proj
  have := T.B.rel
  have := T.B.irr
  have := T.B.fin
  have := T.B.et
  have := T.B.inc
  have := dominant_of_etale_point T.B.point
  exact approximable_of_qEff (Eff.qEff (hall T.B.C (T.B.v ≫ T.π) T.B.Z T.B.w T.B.μ T.B.dense
    (SFT.Hom.ext T.B.square.w.symm) T.B.square (Higgs.dim_of_etale_point _ T.B.point) T.B.boundary))

theorem normalStep_of_big_boundary {U A B : Type} [CommRing U] [CommRing A] [CommRing B]
    [Algebra U A] {d w k : ℕ} (T : Chart D U A B d w k) (σ : Sp ℂ ⟶ S)
    [S.IsSeparated] [GroupoidLaws D]
    (lifts : letI := ChartFiniteType.pullback_sft T σ
             ∃ P : PolarizedCover (RelativeDiagonal.J₀ D σ), BigOnSome P) :
    PlaceFiber.NormalStepAt D σ := by
  let := ChartFiniteType.pullback_sft T σ
  obtain ⟨P,big⟩ := lifts
  exact normalStep_of_single_model T σ ⟨P,P.singleModelEstimate_of_big_boundary big⟩
end Geometry

section Semantics
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
    {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
    {d w k : ℕ} {T : Chart D U A B d w k}
    {F : Target.{v,u} (placeOpen K s).toScheme}
    [F.IsStack (Scheme.etaleTopology.over (placeOpen K s).toScheme)]
    {M : Presentation F D} {b : Sp K ⟶ (placeOpen K s).toScheme}
    {l : List Word} {c : Input} {g : Input →. Reply}

/-- A denotation already gives an integral model, independently of the search. -/
theorem denotes_eligible {w : Word} {Y : Value F (Over.mk b)} (h : Denotes T M b w Y) :
    (restrictStack F b).essImage Y := by
  obtain ⟨X,_,e⟩ := h
  exact (AtlasComparison.essImage_iff M b Y).mpr ⟨X,e⟩

omit [F.IsStack (Scheme.etaleTopology.over (placeOpen K s).toScheme)] in
private theorem denotes_iso {w : Word} {Y Z : Value F (Over.mk b)}
    (h : Denotes T M b w Y) (e : Y ≅ Z) : Denotes T M b w Z := by
  obtain ⟨X,hX,⟨a⟩⟩ := h
  exact ⟨X,hX,⟨a ≪≫ (overFibre M b).mapIso e⟩⟩

/-- `complete` and `separates` are inherited from `ExactList`. Finiteness
prevents an infinite skeleton from being reported as cardinality zero. -/
structure Answer (g : Input →. Reply) (c : Input) (T : Chart D U A B d w k)
    (M : Presentation F D) (b : Sp K ⟶ (placeOpen K s).toScheme) (l : List Word) : Prop
    extends ExactList T M b l where
  reply : g c = Part.some (some l)
  normal : Normal l
  finite : Finite (Skeleton (restrictStack F b).EssImageSubcategory)
  computed : PlaceCount.count (answers g) c =
    Part.some (Nat.card (Skeleton (restrictStack F b).EssImageSubcategory))

omit [F.IsStack (Scheme.etaleTopology.over (placeOpen K s).toScheme)] in
/-- The promise for all generic objects explicitly uses extension up to
isomorphism from the given stack, and uniqueness of the actual list index. -/
theorem Answer.once (a : Answer g c T M b l) (Y : Value F (Over.mk b)) :
    (∃ X, Nonempty ((restrictStack F b).obj X ≅ Y)) ↔ ∃! i, Denotes T M b (l.get i) Y :=
  a.complete Y

/-- Each position has an actual integral representative. The equivalence
relation is isomorphism after restriction to K, not equality of packets. -/
theorem Answer.models (h : Answer g c T M b l) :
    ∃ X : Fin l.length → Value F (root (placeOpen K s).toScheme),
      (∀ i Y, Denotes T M b (l.get i) Y ↔ Nonempty ((restrictStack F b).obj (X i) ≅ Y)) ∧
      (∀ i j, i = j ↔ Nonempty ((restrictStack F b).obj (X i) ≅ (restrictStack F b).obj (X j))) ∧
      ∀ Y, (restrictStack F b).essImage Y ↔ ∃! i, Nonempty ((restrictStack F b).obj (X i) ≅ Y) := by
  have model (i : Fin l.length) : ∃ X, Denotes T M b (l.get i) ((restrictStack F b).obj X) := by
    obtain ⟨Y,hY⟩ := h.sound _ (List.get_mem l i)
    obtain ⟨X,⟨e⟩⟩ := denotes_eligible hY
    exact ⟨X,denotes_iso hY e.symm⟩
  choose X hX using model
  have incidence (i : Fin l.length) (Y) :
      Denotes T M b (l.get i) Y ↔ Nonempty ((restrictStack F b).obj (X i) ≅ Y) :=
    ⟨fun hy ↦ (h.separates i i _ _ (hX i) hy).mp rfl,
     fun ⟨e⟩ ↦ denotes_iso (hX i) e⟩
  refine ⟨X,incidence,fun i j ↦ h.separates i j _ _ (hX i) (hX j),?_⟩
  intro Y
  simpa only [incidence] using h.complete Y

omit [F.IsStack (Scheme.etaleTopology.over (placeOpen K s).toScheme)] in
/-- A returned word determines its finite Galois field as well as all its
labelled descent arrows, with no duplicate automorphism keys. -/
theorem Answer.galois (a : Answer g c T M b l) (i : Fin l.length) :
    let z := l.get i
    let E := genField [(PlaceCodes.read z).1]
    ((PlaceCodes.read z).2.2.map Prod.fst).Nodup ∧
      ∃ h : K ≤ E, letI : Algebra K E := (IntermediateField.inclusion h).toRingHom.toAlgebra
        IsGalois K E ∧ ∃ (X : Descent D) (G : X.datum.Frame (affineMap K E ≫ b)),
          Records T z G.anchor G.galoisArrow := by
  obtain ⟨Y,X,⟨E,hE,le,gal,G,r⟩,_⟩ := a.sound _ (List.get_mem l i)
  let : Algebra K E := (IntermediateField.inclusion le).toRingHom.toAlgebra
  dsimp only
  refine ⟨r.keys,?_⟩
  have he := r.field
  subst E
  exact ⟨le,gal,X,G,r⟩

theorem Answer.empty_iff (a : Answer g c T M b l) :
    l = [] ↔ ∀ Y, ¬ (restrictStack F b).essImage Y := by
  constructor
  · rintro rfl Y hY
    obtain ⟨i,_⟩ := (a.complete Y).mp hY
    exact Fin.elim0 i
  · intro no
    cases l with
    | nil => rfl
    | cons z l =>
      obtain ⟨Y,hY⟩ := a.sound z (by simp)
      exact (no Y (denotes_eligible hY)).elim
end Semantics

/-- Fix the partial recursive witness before any input, interpretation, period
lift or bigness proof. The universe parameters concern only the target stack. -/
def program : Input →. Reply := PlaceDeep.run (PlaceRaw.partrec_enumerate.{u,v}).choose

theorem partrec_program : Partrec program.{u,v} :=
  partrec_run (PlaceRaw.partrec_enumerate.{u,v}).choose_spec.1

theorem program_reject (c : Input) : program.{u,v} c = Part.some none ↔ ¬ Decodes c :=
  run_reject _ c

theorem program_prepare (c : Input) : program.{u,v} (prepare c) = program.{u,v} c :=
  run_prepare _ c

theorem program_correct (c : Input) (R : List Word → Prop) (h : Interprets.{u,v} c R) :
    ∃ l, program.{u,v} c = Part.some (some l) ∧ R l :=
  run_correct (PlaceRaw.partrec_enumerate.{u,v}).choose_spec.2 c R h

/-- Even outside the geometric promise, successful outputs are normal lists.
This does not assert termination on every arithmetically decodable input. -/
theorem program_success {c : Input} {l : List Word}
    (hl : program.{u,v} c = Part.some (some l)) :
    Normal l ∧ (l.map PlaceCodes.read).Nodup ∧
      count (answers program.{u,v}) c = Part.some l.length := by
  obtain ⟨hn,hc⟩ := run_success hl
  exact ⟨hn,hn.packets,hc⟩

theorem answer_of_exact {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
    {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
    {d w k : ℕ} {T : Chart D U A B d w k}
    {F : Target.{v,u} (placeOpen K s).toScheme} {M : Presentation F D}
    {b : Sp K ⟶ (placeOpen K s).toScheme} {c : Input}
    {l : List Word} (hl : program.{u,v} c = Part.some (some l))
    (exactL : ExactList T M b l) :
    ∃! m, Answer program.{u,v} c T M b m := by
  obtain ⟨fin,_,hc⟩ := exact_count (mem_answers.mpr hl) exactL
  refine ⟨l,⟨exactL,hl,(program_success hl).1,fin,hc⟩,?_⟩
  exact fun m hm ↦ Part.mem_unique (mem_answers.mpr hm.reply) (mem_answers.mpr hl)

/-- The successful branch runs the search only on the unique prepared code.
In particular, failing the test and returning an empty answer are different. -/
theorem program_parse (c : Input) :
    program.{u,v} c = match PlaceSyntax.parse c with
      | none => Part.some none
      | some z => (((PlaceRaw.partrec_enumerate.{u,v}).choose z).map finish).map Option.some :=
  run_parse _ c

theorem program_diverges (c : Input) :
    program.{u,v} c = Part.none ↔ Decodes c ∧
      (PlaceRaw.partrec_enumerate.{u,v}).choose (prepare c) = Part.none :=
  run_diverges _ c

/-- A completion witnessing bigness may depend on the patch. The same program
also retains the independent §6 route. Only the algebraic normalization step,
not any analytic datum, is transported between the embeddings. -/
theorem covers_boundary :
    CoversSomeEmbedding.{u,v} program.{u,v} (fun J =>
      (∃ P : PolarizedCover J, BigOnSome P) ∨ TheoremSix.Input J) := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  rintro ⟨ρ,route⟩
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have progress : PlaceFiber.NormalStepAt D (Sp.map ρ ≫ h.generic) := by
    rcases route with big | six
    · exact normalStep_of_big_boundary T _ big
    · exact TheoremSix.normal_step T _ openQuotients six
  obtain ⟨l,hl,exactL⟩ := program_correct.{u,v} c _
    (.chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
      hv H hq hE (PlaceFiber.normal_of_embedding K h.generic ρ progress))
  obtain ⟨hn,_,hc⟩ := program_success hl
  exact ⟨l,hl,exactL,hn,hc⟩

/-- A single prepared program, with a partial recursive count. No geometric
witness (not even a choice of embedding) is an argument to this program. -/
theorem partrec_boundary_prepared :
    ∃ g : Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      (∀ c, g c = Part.some none ↔ ¬ Decodes c) ∧
      (∀ c, g (prepare c) = g c) ∧
      (∀ c l, g c = Part.some (some l) → Normal l ∧ (l.map PlaceCodes.read).Nodup ∧
        count (answers g) c = Part.some l.length) ∧
      CoversSomeEmbedding.{u,v} g (fun J =>
        (∃ P : PolarizedCover J, BigOnSome P) ∨ TheoremSix.Input J) :=
  ⟨program.{u,v},partrec_program,partrec_count (partrec_answers partrec_program),
    program_reject,program_prepare,fun _ _ => program_success,covers_boundary⟩

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc

/-- Conditional Theorem 5.1 with the raw equations of §1.1. At one complex
embedding, use the §1.2 lift and just bigness for its actual maximal boundary
on the internally chosen completions. `Answer.once` is the exact-once statement
for all objects extending over the given integral stack; `Answer.galois` reads
back the finite Galois representatives. Bigness is not asserted here. -/
theorem theorem_5_1 :
  ∀ (c : Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
      (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
      (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
      (_ : PlaceRaw.Represents c K rows v p q E unitCode invCode)
      (S : Finset (FinPlace K)) (h : Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme)
      (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
      [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
      [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
      (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (T : Chart D U A B d w k),
      letI := coefficients T
      ∀ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
      (∃ ρ : K →+* ℂ,
        letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
        ∃ L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)),
          ∀ I : ImmersedPatch _, let W := standardWindow I
            Big (logCanonical W.T.π (L.cover.windowBoundary I W))) →
      ∃! l, Answer program.{u,v} c T t.present h.generic l := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  rintro ⟨ρ,L,big⟩
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  obtain ⟨l,hl,exactL,_⟩ := covers_boundary.{u,v} c K rows d w k r v p q E unitCode invCode
    rep S h D F t U A B T hv H hq hE ⟨ρ,.inl ⟨L.cover,BigStandard.some big⟩⟩
  exact answer_of_exact hl exactL

/-- For an affine atlas one may first choose a prepared code and only then
supply the stack, its presentation tests, a complex place and the geometric
proof. This is existence of an encoding, not a decision test for stackhood. -/
theorem affine_boundary {K : IntermediateField ℚ ℂ} [NumberField K]
    {rows : List (List (𝓞 K))} {S : Finset (FinPlace K)} (h : Presents S rows)
    (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
    [IsAffine D.U] [LocallyOfFiniteType D.p] :
    ∃ (U A B : Type) (_ : CommRing U) (_ : CommRing A) (_ : CommRing B)
      (_ : Algebra U A) (d w k : ℕ) (T : Chart D U A B d w k) (c : Input),
      WellFormed c ∧ PlaceSyntax.parse c = some c ∧
      ∀ (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
        [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
        [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
        (t : Tests F D),
        (∃ ρ : K →+* ℂ,
          letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
          ∃ L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)),
            BigOnSome L.cover) →
        ∃! l, Answer program.{u,v} c T t.present h.generic l := by
  obtain ⟨U,A,B,_,_,_,_,d,w,k,T,c,hw,hp,hi⟩ := affine_prepared.{u,v} h D
  refine ⟨U,A,B,_,_,_,_,d,w,k,T,c,hw,hp,?_⟩
  rintro F _ _ t ⟨ρ,L,big⟩
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have step := normalStep_of_big_boundary T (Sp.map ρ ≫ h.generic) ⟨L.cover,big⟩
  obtain ⟨l,hl,exactL⟩ := program_correct c _ (hi F t
    (PlaceFiber.normal_of_embedding K h.generic ρ step))
  exact answer_of_exact hl exactL

#print axioms standard_data
#print axioms standard_twists
#print axioms eventually_comparison
#print axioms bigStandard_iff_monodromy
#print axioms normalStep_of_big_boundary
#print axioms Answer.models
#print axioms Answer.once
#print axioms Answer.galois
#print axioms Answer.empty_iff
#print axioms partrec_program
#print axioms program_parse
#print axioms program_reject
#print axioms program_diverges
#print axioms answer_of_exact
#print axioms covers_boundary
#print axioms partrec_boundary_prepared
#print axioms theorem_5_1
#print axioms affine_boundary
end Positive.Output.PlaceBoundary
end
