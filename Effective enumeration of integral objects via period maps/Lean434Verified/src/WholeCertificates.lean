import WholeDenseModification
import WholeCoordinates
import WholeOverField
import WholeInfinite
import PlaceFiber

/-! # Geometric covers supply the certificates for the whole-cover search

All changes to the modification and the étale cover preserve the original open
and its map to the node.  Only the target of the invariant map is descended;
neither the open nor the arrow lift has to descend to a prescribed number field.
-/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
namespace Positive.Whole
open Positive.PlaceFiber
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-- The construction is pointwise and needs no saturation or equation hypothesis. -/
theorem certificate_of_algebraic {Z : Scheme.{0}} [AlgebraicGeometry.IsReduced Z]
    {ι : Z ⟶ Sp (qbar ⊗[ℤ] U)} [IsClosedImmersion ι] (hc : AlgebraicCover T ι) :
    Certificate T ι := by
  obtain ⟨X,V,N,hV,hN,j,hj,q,hq,het,p,hp,O,hO,hr,W,hs,hpr,hgi,hint,g,hdom,a,h,
    hd,hbig,hbase,ha,ha',hπ,hg⟩ := hc
  obtain ⟨N',p',hp',O',hdense,hiso,V',q',hq',het',hsurj,j',hj',hr',eq⟩ :=
    dense_modification p O q j hr
  have : IsAffine Z := isAffine_of_isAffineHom ι
  obtain ⟨m,hm,c,hc⟩ := finite_coordinates p'
  obtain ⟨F,hF,hKF,Y,hsm,hprop,hgY,hY,e,r,hrY,heq,hdy,hsec⟩ := descend_target_over K W hd hbig
  refine ⟨N',p',m,hm,c,hc,O',hdense,hiso,V',q',hq',het',hsurj,X,j',hj',hr',F,hF,hKF,
    Y.X,Y.π,hsm,hY,hgY,e,g ≫ r,by infer_instance,a,h,hdy,hsec,?_,?_,ha',?_,?_⟩
  · rw [eq,Category.assoc,heq,← Category.assoc,hbase]
    simp only [Category.assoc]
  · rw [eq,ha]
    simp only [Category.assoc]
  · rw [eq]
    simpa only [Category.assoc] using hπ
  · rw [← Category.assoc,hg,Category.assoc]

/-- Infinite geometric points are provided by positive dimension; the construction
works even when the selected node has several irreducible components. -/
theorem certificates_of_algebraic (step : PlaceFiber.CoversAlgebraicAt T b) :
    Certificates T b := by
  intro Z ι hι hred hz hd hs _
  exact certificate_of_algebraic T (step Z ι hz (chart_dimension_infinite T ι hd) hs)

variable [GroupoidLaws D] [Algebra (𝓞 K) U] {m : ℕ}
    (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin m))

include Q in
theorem certificates_of_period (step : PeriodStepAt D (jointBase K ≫ b)) :
    Certificates T b :=
  certificates_of_algebraic T b (PlaceFiber.algebraic_of_period T b Q step)

include Q in
theorem certificates_of_normal (step : NormalStepAt D (affineMap K ℂ ≫ b)) :
    Certificates T b :=
  certificates_of_algebraic T b (PlaceFiber.algebraic_of_normal T b Q step)

#print axioms certificate_of_algebraic
#print axioms certificates_of_algebraic
#print axioms certificates_of_period
#print axioms certificates_of_normal
end
end Positive.Whole
