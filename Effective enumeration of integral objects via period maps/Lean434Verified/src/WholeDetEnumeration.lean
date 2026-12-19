import WholeDetWindow
import WholeArcEnumeration
import ArithmeticInput

/-! # Conditional §5 enumeration using one determinant per K-node

`DetLift` fixes the place and period data once per presentation. Only the
K-nodes are quantified universally. The analytic/algebraic determinant test
is a promise, not part of either the input word or the arithmetic cut rule.
The parametric version below uses the supplied equation algorithm both to
exclude rational vectors and to exhibit progress on every infinite node.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped Classical
set_option maxHeartbeats 15500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v i
namespace Positive.Whole
open Positive.Output
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open Active Positive.PathGeneration

section Geometry
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-- The extra `NodeDeterminants` conjunct is not implied here by Definition 1.2. -/
def DetLift : Prop :=
  ∃ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
    ∃ L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)), NodeDeterminants ρ L

theorem patches_of_det_lift (h : DetLift.{i} T b) : ComplexPatches D b := by
  obtain ⟨ρ,L,hL⟩ := h
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  exact complex_patches_of_node_determinants ρ L hL

theorem certificates_of_det_lift (h : DetLift.{i} T b) : Certificates T b :=
  certificates_of_complex T (patches_of_det_lift T b h)

theorem condition_of_det_lift (h : DetLift.{i} T b) : CertificateCondition D b :=
  chart_condition_of_complex T (patches_of_det_lift T b h)
end Geometry

/-- Exactly the arithmetic codes, equations, stack interpretation, and unique
answer of `EnumeratesWithCertificates`; only the geometric promise changes. -/
def EnumeratesWithNodeDeterminants (g : Input →. Reply) : Prop :=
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
      DetLift.{i} T h.generic → ∃! l, PlaceBoundary.Answer g c T t.present h.generic l

theorem enumerates_of_node_determinants {g : Input →. Reply}
    (hg : EnumeratesWithCertificates.{u,v} g) : EnumeratesWithNodeDeterminants.{u,v,i} g := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE hn
  exact hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
    (condition_of_det_lift T h.generic hn)

/-- In particular the pre-existing program need not be changed. -/
theorem program_of_node_determinants : EnumeratesWithNodeDeterminants.{u,v,i} program.{u,v} :=
  enumerates_of_node_determinants program_of_condition

section Arithmetic
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open scoped TensorProduct

/-- Re-open the search at `can_section_enumeration` so the selected arithmetic
algorithm is actually used, not just added as a parameter to Theorem 3.2. -/
theorem can_enumerate_with_cut (cut : Coeff × EqProjective →. Poly)
    (hrec : Partrec cut) (hcut : CutsTarget cut) :
    Can (INPUT c : PlaceRaw.Input, ALL (R : List Word → Prop) (_ : Admits.{u,v} c R),
      FIND l : List Word, R l) := by
  have search := can_section_enumeration cut hrec (cuts_exclude hcut) SectionTest section_test_sound
  eff_intro c R hR
  cases hR with
  | chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE cover =>
    eff_have data := PlaceRaw.can_unpack_input c K rows d w k r v p q E unitCode invCode rep
    · eff
    let := coefficients T
    let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
    let Q := ofEquations T.l T.generate E hE
    eff_have gQ : getE Q.relation
    · eff_change getE E
      eff
    eff_have gs : getE (products rows)
    · eff_apply can_products K rows <;> eff
    eff_obtain a z m g L result (out) := search K (products rows) d w k D U A B T h.generic
      (coefficients_over T) h.generic_over h.nonzero v p q hv H.multiply hq r Q rfl (by
        intro u hu hs ht hi
        obtain ⟨F,hF,n,m,l,t,P,H,C,hn,hm,targets⟩ := search_witness T h.generic Q cover u hu hs ht hi
        refine ⟨F,hF,n,m,l,t,P,H,C,hn,hm,open_of_geometric T hcut ?_⟩
        intro M hM hFM
        obtain ⟨X,π,hp,hsm,hint,hgi,e,he,hd,hsec,hdom⟩ := targets M hFM
        exact ⟨X,π,hp,hsm,hint,hgi,e,he,hd,hsec,hdom,
          fun α c q hc hq => (section_test_iff hc hq e.n).mpr hsec⟩)
    all_goals try first | eff_apply section_test_task | eff
    have cat := ((exact_of_complete g h.generic_over result.1 result.2).generic
      h.generic_over).categorical h.generic_over
    eff_apply PlaceCodes.can_of_classes K (products rows) D F t.present h.generic U A B d k w T
      a m z g L result.2 cat
    all_goals eff

/-- Pass the same algorithm through the original parser, normalizer and
counter. The cut is fixed before the input code and its interpretation. -/
theorem certificate_enumeration_of_cut (cut : Coeff × EqProjective →. Poly)
    (hrec : Partrec cut) (hcut : CutsTarget cut) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g := by
  let P := fun c : PlaceRaw.Input => {R : List Word → Prop // Admits.{u,v} c R}
  have alg := can_enumerate_with_cut.{u,v} cut hrec hcut
  have search : Can (INPUT c : PlaceRaw.Input, ALL h : P c, FIND l : List Word, h.val l) := by
    eff_intro c h
    eff_apply alg c h.val h.property
    eff
  obtain ⟨f,hf,good⟩ := (can_param_iff_partrec P (fun _ h l => h.val l)).mp search
  have hr := partrec_run hf
  refine ⟨PlaceDeep.run f,hr,partrec_count (partrec_answers hr),?_⟩
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE cond
  have hR : Admits.{u,v} c (ExactList T t.present h.generic) :=
    .chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
      hv H hq hE (certificates_of_condition T h.generic cond)
  obtain ⟨hz,hi⟩ := hR.prepared
  obtain ⟨m,hm,hm'⟩ := good (prepare c) ⟨_,hi⟩
  have hl := (run_accept f c (PlaceDeep.finish m)).mpr ⟨_,hz,m,hm,rfl⟩
  have exactL := (hi.finish hm').2
  obtain ⟨fin,_,hc⟩ := exact_count (mem_answers.mpr hl) exactL
  refine ⟨_,⟨exactL,hl,(run_success hl).1,fin,hc⟩,?_⟩
  exact fun m h => Part.mem_unique (mem_answers.mpr h.reply) (mem_answers.mpr hl)

/-- The equation-code cut is independent of the determinant promise. Either
geometric route, not both, suffices for the very same enumeration program. -/
theorem node_det_enumeration_of_cut (cut : Coeff × EqProjective →. Poly)
    (hrec : Partrec cut) (hcut : CutsTarget cut) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithNodeKernels.{u,v,i} g ∧
      EnumeratesWithNodeDeterminants.{u,v,i} g := by
  obtain ⟨g,hg,hc,he⟩ := certificate_enumeration_of_cut.{u,v} cut hrec hcut
  exact ⟨g,hg,hc,he,enumerates_of_node_kernels he,enumerates_of_node_determinants he⟩

/-- Instantiate with the checked §2 arithmetic result. The residual geometric
premise inside `EnumeratesWithNodeDeterminants` is not discharged. -/
theorem node_det_enumeration :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithNodeKernels.{u,v,i} g ∧
      EnumeratesWithNodeDeterminants.{u,v,i} g := by
  obtain ⟨cut,hrec,hcut,_,_⟩ := equation_cut_hyperplane
  exact node_det_enumeration_of_cut cut hrec hcut
end Arithmetic

#print axioms patches_of_det_lift
#print axioms certificates_of_det_lift
#print axioms condition_of_det_lift
#print axioms enumerates_of_node_determinants
#print axioms program_of_node_determinants
#print axioms can_enumerate_with_cut
#print axioms certificate_enumeration_of_cut
#print axioms node_det_enumeration_of_cut
#print axioms node_det_enumeration
end Positive.Whole
end
