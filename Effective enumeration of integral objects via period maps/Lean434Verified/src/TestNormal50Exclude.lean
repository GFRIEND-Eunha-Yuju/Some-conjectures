import TestNormal50Component

/-! # Prime-by-prime exclusion on one resolution at each singular point

The comparison kernel need not vanish. A prime factor of the *finite image*
of the fibre loops both obstructs extraction of roots in the comparison
kernel and forces a bad local branch for that very prime. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS OAI.NumberTheory.Vojta.Geometry
open Q478.External Q478.Cover Q478.Res Q478.Res.Glue Positive Positive.Active Positive.PathGeneration
open Positive.ResolutionGerms Positive.ResolutionFinite Positive.ResolutionArrows Positive.ResolutionAnalytic
open Positive.Whole Positive.Whole.ConnectedCurve Positive.Whole.Seven44 Positive.TransportAdapter
open NumberField ZeroJoin
open scoped Classical TensorProduct ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v

namespace Positive.TheoremSix.Isolated.Normal50
open Normal46 FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut
local notation "s₀" => Sp.pt (RingHom.id ℂ)
open KltTopology KltGerm KltPrime KltFixed KltLocalFixed

section Kernel
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of the actual comparison kernel (not the kernel of a map
between two unrelated finite quotients). -/
def kernelImage (f : C(Y,X)) (y : Y) (Q : FiniteImage (FundamentalGroup Y y)) :=
  (FundamentalGroup.map f y).ker.map Q.map

theorem restricted_dvd_kernel (f : C(Y,X)) {x : X} (a : ↥(f ⁻¹' {x}))
    (Q : FiniteImage (FundamentalGroup Y a.val)) :
    Nat.card (restricted a Q).range ∣ Nat.card (kernelImage f a.val Q) := by
  have le : (restricted a Q).range ≤ kernelImage f a.val Q := by
    rintro _ ⟨γ,rfl⟩
    exact ⟨_,fibre_map_eq_one f a γ,rfl⟩
  exact Subgroup.card_dvd_of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)

/-- No finite generation, commutativity or torsion-freeness is needed.
The power map, considered as a function, descends to the finite image. -/
theorem no_roots_of_dvd {G B : Type} [Group G] [Group B] [Finite B]
    (K : Subgroup G) (φ : G →* B) (n : ℕ) (hn : n.Prime) (hd : n ∣ Nat.card (K.map φ)) :
    ¬ Function.Surjective (fun g : K ↦ g ^ n) := by
  intro roots
  have sur : Function.Surjective (fun b : K.map φ ↦ b ^ n) := by
    rintro ⟨b,g,hg,rfl⟩
    obtain ⟨u,hu⟩ := roots ⟨g,hg⟩
    refine ⟨⟨φ u, u, u.property, rfl⟩,Subtype.ext ?_⟩
    change (φ u.val) ^ n = φ g
    rw [← map_pow]
    exact congrArg φ (congrArg Subtype.val hu)
  let := Fintype.ofFinite (K.map φ)
  let : Fact n.Prime := ⟨hn⟩
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card n hd
  obtain ⟨pow,ne⟩ := orderOf_eq_prime_iff.mp hb
  exact ne ((Finite.injective_iff_surjective.mpr sur) (pow.trans (one_pow n).symm))
end Kernel

section Points
variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {x : J.reduced.obj.ratPt}
    {Y : Scheme.{0}} {j : Y ⟶ J.reduced.obj.X} [IsOpenImmersion j]
    {N : Resolution.Model (j ≫ J.reduced.obj.π)} {q : N.Y ⟶ J.reduced.obj.X}

/-- The prime may depend on the resolution and basepoint. Within each
such test the same prime occurs in both the kernel and the branch. -/
theorem joint_prime (det : DetectedAt J x) (hq : N.Resolves j J.reduced.obj.π q)
    (hj : DenseRange j) (a : ↥(q.an hq.over ⁻¹' {x})) :
    let f : C(N.π.An s₀,J.reduced.obj.ratPt) := ⟨q.an hq.over,q.continuous_an hq.over⟩
    ∃ (Q : FiniteImage (FundamentalGroup (N.π.An s₀) a.val)) (n : ℕ), n.Prime ∧
      n ∣ Nat.card (restricted a Q).range ∧ n ∣ Nat.card (kernelImage f a.val Q) ∧
      (¬ Function.Surjective (fun g : (FundamentalGroup.map f a.val).ker ↦ g ^ n)) ∧
      LargePrime j J.reduced.obj.π x n := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  let f : C(N.π.An s₀,J.reduced.obj.ratPt) := ⟨q.an hq.over,q.continuous_an hq.over⟩
  obtain ⟨Q,γ,hγ⟩ := det hq hj a
  obtain ⟨n,hp,div⟩ := prime_factor a Q γ hγ
  have kd := div.trans (restricted_dvd_kernel f (x := x) a Q)
  exact ⟨Q,n,hp,div,kd,no_roots_of_dvd (FundamentalGroup.map f a.val).ker Q.map n hp kd,
    large_of_factor hq hj x a Q n hp div⟩

/-- A geometric test for prime-order fixed points on finite maps whose
image is a whole surface component. It involves neither period data nor
a finite quotient of a fundamental group. -/
def MildAt {I X : Scheme.{0}} (i : I ⟶ X) (π : X ⟶ Sp ℂ) (x : π.An s₀) (n : ℕ) : Prop :=
  ∀ (A : Scheme.{0}) (r : A ⟶ X) (D : End A) (t : r.An x.val),
    AlgebraicGeometry.IsIntegral A → nnNormal A → IsFinite r → Etale (pullback.snd r i) →
    topologicalKrullDim A = 2 → range r ∈ irreducibleComponents X →
    topologicalKrullDim ↥(range r) = 2 → (∀ y : A, Order.coheight y ≤ 1 → r.EtaleAt y) →
    D ≫ r = r → orderOf D = n →
    (∀ y : (r ≫ π).An s₀, (r.pt y.val).support ∈ range i → D.pt y.val ≠ y.val) →
    D.pt t.val = t.val → ¬ _root_.IsReduced (BranchRing r t.val.support) →
    ¬ IsRegularLocalRing (A.Os t.val.support) →
    (r.mapOs t.val.support).Flat ∨ fibreEDim (r.mapOs t.val.support) ≤ 1 ∨
    Module.length (BranchRing r t.val.support) (BranchRing r t.val.support) ≤ 2 ∨
    QuotientChart (r.mapOs t.val.support) ∨ LocalDouble (A.Os t.val.support) ∨
    SNCVanish (r ≫ π) t.val

theorem LargePrime.not_mild {I X : Scheme.{0}} {i : I ⟶ X} {π : X ⟶ Sp ℂ}
    [LocallyOfFiniteType π] {z : π.An s₀} {n : ℕ} (h : LargePrime i π z n)
    (hn : nnNormal X) (hd : topologicalKrullDim X ≤ 2) : ¬ MildAt i π z n := by
  intro test
  obtain ⟨A,r,D,t,hi,ha,hf,he,base,ord,free,fix,ram,_,sing,large,len,nq,nd,nf,qe,ex⟩ := h
  obtain ⟨dim,comp,dimg⟩ := covers_component π r ha _ sing hd
  rcases test A r D t hi ha hf he dim comp dimg (fun y ↦ (qe hn y).2) base ord free fix ram sing
    with flat | small | short | chart | dbl | van
  · exact nf hn flat
  · exact large.not_ge small
  · exact len.not_ge short
  · exact nq chart
  · exact nd dbl
  · exact ex.not_vanish van

/-- Choose just one resolution of a dense open and one basepoint. For each
prime one can use a different side of the disjunction. -/
def SplitAt (J : ComplexAtlas R) (x : J.reduced.obj.ratPt) : Prop :=
  ∃ (Y : Scheme.{0}) (j : Y ⟶ J.reduced.obj.X) (_ : IsOpenImmersion j)
    (N : Resolution.Model (j ≫ J.reduced.obj.π)) (q : N.Y ⟶ J.reduced.obj.X)
    (hq : N.Resolves j J.reduced.obj.π q) (_ : DenseRange j) (a : ↥(q.an hq.over ⁻¹' {x})),
    let f : C(N.π.An s₀,J.reduced.obj.ratPt) := ⟨q.an hq.over,q.continuous_an hq.over⟩
    ∀ n : ℕ, n.Prime → Function.Surjective (fun g : (FundamentalGroup.map f a.val).ker ↦ g ^ n) ∨
      MildAt j J.reduced.obj.π x n

theorem DetectedAt.not_split (det : DetectedAt J x) (hn : nnNormal J.reduced.obj.X)
    (hd : topologicalKrullDim J.reduced.obj.X ≤ 2) : ¬ SplitAt J x := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  rintro ⟨Y,j,hi,N,q,hq,hj,a,test⟩
  obtain ⟨Q,n,hp,_,_,nr,large⟩ := joint_prime det hq hj a
  exact (test n hp).elim nr (large.not_mild hn hd)

/-- A purely local test on the full smooth locus also works without
specifying any resolution. These alternatives may vary with the point. -/
def LocalTests (J : ComplexAtlas R) : Prop :=
  ∀ x : J.reduced.obj.ratPt, x.val.support ∉ J.reduced.obj.π.smoothLocus →
    SplitAt J x ∨ ∀ n : ℕ, n.Prime → MildAt J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π x n

theorem RamifiedCurve.not_localTests (h : RamifiedCurve J) (hn : nnNormal J.reduced.obj.X) :
    ¬ LocalTests J := by
  intro htest
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  obtain ⟨_,dim,_,x,hx,_,det,n,hp,bad⟩ := h
  rcases htest x hx with split | mild
  · exact det.not_split hn dim.le split
  · exact bad.not_mild hn dim.le (mild n hp)
end Points

section Seven
variable {K : IntermediateField ℚ ℂ} [NumberField K] {rows : List (List (𝓞 K))}
    {S : Finset (FinPlace K)} (h : Presents S rows)
    (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
    [IsAffine D.U] [LocallyOfFiniteType D.p]
    (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
    [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
    [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
    (t : Tests F D)
include t

/-- Finiteness of the original generic essential image. The *additional*
hypothesis of this corollary is a test at singular points only. -/
theorem finite_of_localTests (ρ : K →+* ℂ)
    (hn : nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U)
    (hd : topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U ≤ 2) :
    letI := affine_sft D (Sp.map ρ ≫ h.generic)
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
    LocalTests (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
    Finite (Skeleton (restrictStack F h.generic).EssImageSubcategory) := by
  let := affine_sft D (Sp.map ρ ≫ h.generic)
  intro hp tests
  by_contra nfin
  have bad := infinite_forces_ramified h D F t ρ hn hd hp (not_finite_iff_infinite.mp nfin)
  exact bad.not_localTests (normal_reduction hn) tests
end Seven
end Positive.TheoremSix.Isolated.Normal50
end
