import WholeArcWindow
import WholeLiftEnumeration

/-! # Arithmetic search using one terminal kernel on each positive node

This is a conditional route to §5. The kernel test is in the promise of the
specification, not in the input alphabet, and concerns the given local lifts.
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

def KernelLift : Prop :=
  ∃ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
    ∃ L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)), NodeKernels ρ L

theorem patches_of_kernel_lift (h : KernelLift.{i} T b) : ComplexPatches D b := by
  obtain ⟨ρ,L,hn⟩ := h
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  exact complex_patches_of_node_kernels ρ L hn

theorem certificates_of_kernel_lift (h : KernelLift.{i} T b) : Certificates T b :=
  certificates_of_complex T (patches_of_kernel_lift T b h)

theorem condition_of_kernel_lift (h : KernelLift.{i} T b) : CertificateCondition D b :=
  chart_condition_of_complex T (patches_of_kernel_lift T b h)
end Geometry

def EnumeratesWithNodeKernels (g : Input →. Reply) : Prop :=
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
      KernelLift.{i} T h.generic → ∃! l, PlaceBoundary.Answer g c T t.present h.generic l

theorem enumerates_of_node_kernels {g : Input →. Reply}
    (hg : EnumeratesWithCertificates.{u,v} g) : EnumeratesWithNodeKernels.{u,v,i} g := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE hn
  exact hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
    (condition_of_kernel_lift T h.generic hn)

/-- A single partial recursive program on arithmetic codes, simultaneously for
ordinary certificates, the older sheet estimate and the one-kernel route. -/
theorem node_kernel_enumeration :
    ∃ g : Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧
      EnumeratesWithLift.{u,v,i} g (fun L => L.cover.SheetEstimate) ∧
      EnumeratesWithNodeKernels.{u,v,i} g := by
  obtain ⟨g,hg,hc,he⟩ := theorem_3_2.{u,v}
  exact ⟨g,hg,hc,he,enumerates_of_lift he (fun _ h => h),enumerates_of_node_kernels he⟩

#print axioms patches_of_kernel_lift
#print axioms certificates_of_kernel_lift
#print axioms condition_of_kernel_lift
#print axioms enumerates_of_node_kernels
#print axioms node_kernel_enumeration
end Positive.Whole
end
