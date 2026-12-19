import HiggsDiscTest
import SingleModelSearch

/-! # §4.3. The largest boundary on the chosen window admitting the disc test

Split the given boundary into prime divisors. For each one use tori for the
full SNC pair at points of that divisor, retaining every axis of a crossing.
The resulting divisor dominates every closed Cartier support satisfying the
analytic test on this compactification.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech Filter Topology Metric Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection Resolved
namespace LogPullback
variable {T O : SchFT ℂ} {j : O ⟶ T}

/-- Geometric data independent of the chosen frame cover. Each torus family
uses the full collection `I` of local branches. -/
structure BoundaryTori (j : O ⟶ T) where
  n : ℕ
  I : Fin n → T.X.IdealSheafData
  hs : T.π.SNC I
  irred : ∀ i, IsIrreducible ((I i).support : Set T.X)
  support : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support
  tori : ∀ i, TorusFamily j I (I i).support

namespace BoundaryTori
/-- A finite family for each prime component exists on every SNC completion. -/
def of_snc [IsOpenImmersion j.hom] (h : SNC T.π (Set.range j.hom)ᶜ) : BoundaryTori j := by
  have := QuasiCompact.compactSpace_of_compactSpace T.π
  apply Classical.choice
  obtain ⟨ι,D,hs,he⟩ := h
  obtain ⟨n,I,p,hs',hi,split⟩ := hs.split
  have hI (x) : x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support := by
    rw [he x]
    constructor
    · rintro ⟨i,hx⟩
      obtain ⟨a,_,ha⟩ := (split.mem_iff i x).mp hx
      exact ⟨a,ha⟩
    · rintro ⟨a,ha⟩
      exact ⟨p a,(split.mem_iff (p a) x).mpr ⟨a,rfl,ha⟩⟩
  exact ⟨⟨n,I,hs',hi,hI,fun i => Classical.choice
    (TorusFamily.exists_of_snc hs' hI (I i).support)⟩⟩

variable (A : BoundaryTori j)

def divisor (s : Set (Fin A.n)) : Set T.X := locus A.I (Function.Embedding.subtype s)

theorem crossings (s : Set (Fin A.n)) : SNC T.π (A.divisor s) := snc A.hs _

theorem off (s : Set (Fin A.n)) : A.divisor s ⊆ (Set.range j.hom)ᶜ := by
  rintro x ⟨i,hx⟩
  exact (A.support x).mpr ⟨i.val,hx⟩

/-- A closed Cartier support inside this boundary is a union of whole prime
components. This applies even when no SNC presentation of `D` is supplied. -/
theorem component_through {D : Set T.X} (hc : IsClosed D) (hd : (boundaryIdeal D).IsCartier)
    (off : D ⊆ (Set.range j.hom)ᶜ) {x : T.X} (hx : x ∈ D) :
    ∃ i, x ∈ (A.I i).support ∧ ((A.I i).support : Set T.X) ⊆ D := by
  have := LocallyOfFiniteType.isLocallyNoetherian T.π
  obtain ⟨y,hxy,hy⟩ := Scheme.IdealSheafData.exists_maximal_ge
    ((mem_support_boundaryIdeal hc).mpr hx)
  have hyD := (mem_support_boundaryIdeal hc).mp hy.1
  obtain ⟨i,hi⟩ := (A.support y).mp (off hyD)
  have labels := A.hs.cartierLabels A.irred
  have eq := labels.eq_of_mem (hd.coheight hy) hi
  refine ⟨i,(show y ⤳ x from hxy).mem_closed (A.I i).support.isClosed hi,?_⟩
  intro z hz
  rw [eq] at hyD
  exact ((labels.generic i).specializes hz).mem_closed hc hyD

end BoundaryTori

section Relations
variable {G : Type} [Group G] {n : ℕ}

private theorem word_head (g : Fin (n+1) → G) (a : Fin (n+1) → ℕ) :
    word g a = g 0 ^ a 0 * word (fun i : Fin n => g i.succ) (fun i => a i.succ) := by
  simp only [word, List.ofFn_succ, List.prod_cons]

private theorem word_coord (g : Fin n → G) (i : Fin n) :
    word g (fun j => if i = j then 1 else 0) = g i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [word, List.ofFn_succ, Ne.symm (Fin.succ_ne_zero _)]
    · simpa [word, List.ofFn_succ] using ih (fun j => g j.succ) k

private theorem word_add (g : Fin n → G) (comm : ∀ i j, Commute (g i) (g j))
    (a b : Fin n → ℕ) : word g (fun i => a i + b i) = word g a * word g b := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    let t := fun i : Fin n => g i.succ
    have c : Commute (g 0 ^ b 0) (word t (fun i => a i.succ)) := by
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact ((comm 0 i.succ).pow_left _).pow_right _
    rw [word_head, word_head g a, word_head g b, pow_add,
      ih t (fun i j => comm i.succ j.succ) (fun i => a i.succ) (fun i => b i.succ),
      mul_assoc, mul_assoc, c.left_comm]

/-- A commuting tuple in an arbitrary group has a strictly positive integer
relation precisely when the inverse product lies in the generated submonoid.
The monoid here is algebraic and does not use a topology. -/
theorem positive_relation_iff (g : Fin n → G) (comm : ∀ i j, Commute (g i) (g j)) :
    (∃ k : Fin n → ℕ, (∀ i, 0 < k i) ∧ word g k = 1) ↔
      (word g (fun _ => 1))⁻¹ ∈ Submonoid.closure (Set.range g) := by
  constructor
  · rintro ⟨k,hk,e⟩
    let a := fun i => k i - 1
    have eq : word g a = (word g (fun _ => 1))⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← word_add g comm, show (fun i => 1 + a i) = k from funext fun i =>
        Nat.add_sub_of_le (hk i), e]
    rw [← eq]
    apply Submonoid.list_prod_mem
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (Submonoid.closure (Set.range g)).pow_mem
      (Submonoid.subset_closure (Set.mem_range_self i)) (a i)
  · intro h
    have repr {x : G} (hx : x ∈ Submonoid.closure (Set.range g)) :
        ∃ a : Fin n → ℕ, word g a = x := by
      induction hx using Submonoid.closure_induction with
      | mem x hm =>
        obtain ⟨i,rfl⟩ := hm
        exact ⟨_,word_coord g i⟩
      | one => exact ⟨fun _ => 0,by simp [word]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨a,rfl⟩ := hx
        obtain ⟨b,rfl⟩ := hy
        exact ⟨_,word_add g comm a b⟩
    obtain ⟨a,ha⟩ := repr h
    exact ⟨fun i => 1 + a i,fun i => Nat.add_pos_left Nat.one_pos _,by
      rw [word_add g comm,ha,mul_inv_cancel]⟩
end Relations

/-- Enlarging a reduced Cartier boundary preserves bigness, by the quotient
of its two canonical boundary sections. -/
theorem big_log_mono [IsIntegral T.X] {D C : Set T.X}
    (hD : NC T.π D) (hC : SNC T.π C) (sub : D ⊆ C)
    (big : Big (logCanonical T.π D)) : Big (logCanonical T.π C) := by
  obtain ⟨u,hu,eq,_⟩ := (cuts_boundary hD.isCartier).exists_quotient
    (cuts_boundary hC.nc.isCartier) hD.isCartier (boundaryIdeal_antitone sub)
  obtain ⟨x,hx⟩ := exists_off_snc hC
  have eff : Eff (boundaryLine C / boundaryLine D) := by
    refine ⟨u,hu,x,?_⟩
    have ht := (isUnit_boundarySection hC.nc.isClosed hC.nc.isCartier).mpr hx
    rw [← eq,Pi.mul_apply] at ht
    exact (IsUnit.mul_iff.mp ht).2
  simpa only [logCanonical,mul_assoc,mul_div_cancel] using big.mul_eff eff

end LogPullback
open LogPullback Resolved Q478.Twelve.PeriodFrames Q478.Hodge
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
attribute [local instance] discreteGL discreteGL_spec

namespace SelectedFrame
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀} {J : ComplexAtlas R}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x} (F : SelectedFrame G H L f P)
    {T : SchFT ℂ} {j : P.O ⟶ T} [IsOpenImmersion j.hom]
    {ι : Type} {I : ι → T.X.IdealSheafData} {D : Set T.X}

/-- One starting frame per genuine torus suffices. -/
def NoTorusRelation (A : TorusFamily j I D) : Prop :=
  ∀ c, ∃ (u : F.B.base ⁻¹' {A.torus c 1}) (z : F.C.Z.proj ⁻¹' {F.B.obj u.val}),
    let g := F.meridianReturns (A.torus c) u z
    (word g (fun _ => 1))⁻¹ ∉ Submonoid.closure (Set.range g)

theorem discTest_iff_noTorusRelation (hs : T.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    (A : TorusFamily j I D) : DiscTest F.B F.C.covering F.C.laws j D ↔
      F.NoTorusRelation A := by
  obtain ⟨Y,tY,v,hv,⟨Δ⟩⟩ := F.C.originalDescent F.B F.op F.respect
  rw [discTest_iff_torus_words hv Δ hs he A]
  constructor
  · intro test c
    obtain ⟨x,hx⟩ := F.B.onto (A.torus c 1)
    obtain ⟨b,hb⟩ := F.C.surj (F.B.obj x)
    let u : F.B.base ⁻¹' {A.torus c 1} := ⟨x,hx⟩
    let z : F.C.Z.proj ⁻¹' {F.B.obj u.val} := ⟨b,hb⟩
    refine ⟨u,z,fun h => ?_⟩
    obtain ⟨k,hk,e⟩ := (positive_relation_iff _ (F.meridianReturns_commute _ u z)).mpr h
    exact test c k hk ((F.meridianReturns_word _ u z k).mp e)
  · intro test c k hk fix
    obtain ⟨u,z,h⟩ := test c
    exact h ((positive_relation_iff _ (F.meridianReturns_commute _ u z)).mp
      ⟨k,hk,(F.meridianReturns_word _ u z k).mpr fix⟩)

variable (A : BoundaryTori j)

/-- Retention is defined solely by the return matrices on the full strata
meeting the specified component, including crossings with omitted components. -/
def retained : Set (Fin A.n) := {i | F.NoTorusRelation (A.tori i)}

def maxBoundary : Set T.X := A.divisor (F.retained A)

theorem mem_retained_iff (i : Fin A.n) : i ∈ F.retained A ↔
    DiscTest F.B F.C.covering F.C.laws j (A.I i).support :=
  (F.discTest_iff_noTorusRelation A.hs A.support (A.tori i)).symm

/-- Every excluded prime admits a genuine torus with a positive relation
in the original commutant. Conversely one such relation excludes the prime. -/
theorem omitted_iff_relation (i : Fin A.n) : i ∉ F.retained A ↔
    ∃ (c : (A.tori i).L) (u : F.B.base ⁻¹' {(A.tori i).torus c 1})
      (z : F.C.Z.proj ⁻¹' {F.B.obj u.val}) (k : Fin ((A.tori i).k c) → ℕ),
      (∀ a, 0 < k a) ∧ word (F.meridianReturns ((A.tori i).torus c) u z) k = 1 := by
  obtain ⟨Y,tY,v,hv,⟨Δ⟩⟩ := F.C.originalDescent F.B F.op F.respect
  rw [F.mem_retained_iff A, discTest_iff_torus_words hv Δ A.hs A.support (A.tori i)]
  constructor
  · intro h
    obtain ⟨c,hc⟩ := not_forall.mp h
    obtain ⟨k,hk⟩ := not_forall.mp hc
    obtain ⟨hp,hf⟩ := not_imp.mp hk
    have fix := not_not.mp hf
    obtain ⟨x,hx⟩ := F.B.onto ((A.tori i).torus c 1)
    obtain ⟨b,hb⟩ := F.C.surj (F.B.obj x)
    let u : F.B.base ⁻¹' {(A.tori i).torus c 1} := ⟨x,hx⟩
    let z : F.C.Z.proj ⁻¹' {F.B.obj u.val} := ⟨b,hb⟩
    exact ⟨c,u,z,k,hp,(F.meridianReturns_word _ u z k).mpr fix⟩
  · rintro ⟨c,u,z,k,hk,e⟩ test
    exact test c k hk ((F.meridianReturns_word _ u z k).mp e)

/-- Independent linear certificates are needed only on the component at hand. -/
theorem mem_retained_of_shifts (i : Fin A.n) (sh : F.BoundaryShifts (A.tori i)) :
    i ∈ F.retained A :=
  (F.mem_retained_iff A i).mpr (F.discTest_of_boundaryShifts A.hs A.support (A.tori i) sh)

/-- An arbitrary subfamily may be used, with no restriction on the other primes. -/
theorem discTest_divisor_iff (s : Set (Fin A.n)) :
    DiscTest F.B F.C.covering F.C.laws j (A.divisor s) ↔ s ⊆ F.retained A := by
  constructor
  · intro test i hi
    apply (F.mem_retained_iff A i).mpr
    intro r l t hl hp hpr fix d hd hg hx
    exact test r l t hl hp hpr fix d hd hg ⟨⟨i,hi⟩,hx⟩
  · rintro sub r l t hl hp hpr fix d hd hg ⟨i,hx⟩
    exact (F.mem_retained_iff A i.val).mp (sub i.property) r l t hl hp hpr fix d hd hg hx

omit [IsOpenImmersion j.hom] in
theorem maxBoundary_snc : SNC T.π (F.maxBoundary A) := A.crossings _

omit [IsOpenImmersion j.hom] in
theorem maxBoundary_off : F.maxBoundary A ⊆ (Set.range j.hom)ᶜ := A.off _

theorem maxBoundary_discTest : DiscTest F.B F.C.covering F.C.laws j (F.maxBoundary A) :=
  (F.discTest_divisor_iff A _).mpr Set.Subset.rfl

/-- Maximality for all closed Cartier supports, with no subfamily as input. -/
theorem discTest_iff_subset_maxBoundary (hc : IsClosed D) (hd : (boundaryIdeal D).IsCartier)
    (off : D ⊆ (Set.range j.hom)ᶜ) :
    DiscTest F.B F.C.covering F.C.laws j D ↔ D ⊆ F.maxBoundary A := by
  constructor
  · intro test x hx
    obtain ⟨i,hi,sub⟩ := A.component_through hc hd off hx
    refine ⟨⟨i,(F.mem_retained_iff A i).mpr ?_⟩,hi⟩
    intro r l t hl hp hpr fix d h hg hit
    exact test r l t hl hp hpr fix d h hg (sub hit)
  · intro sub r l t hl hp hpr fix d h hg hit
    exact F.maxBoundary_discTest A r l t hl hp hpr fix d h hg (sub hit)

theorem maxBoundary_isGreatest : IsGreatest
    {D : Set T.X | IsClosed D ∧ (boundaryIdeal D).IsCartier ∧
      D ⊆ (Set.range j.hom)ᶜ ∧ DiscTest F.B F.C.covering F.C.laws j D}
    (F.maxBoundary A) := by
  have h := (F.maxBoundary_snc A).nc
  refine ⟨⟨h.isClosed,h.isCartier,F.maxBoundary_off A,F.maxBoundary_discTest A⟩,?_⟩
  rintro D ⟨hc,hd,off,test⟩
  exact (F.discTest_iff_subset_maxBoundary A hc hd off).mp test

/-- Neither the splitting into irreducible labels nor the representatives of
normal tori affect the maximal reduced divisor on this completion. -/
theorem maxBoundary_independent (A' : BoundaryTori j) : F.maxBoundary A = F.maxBoundary A' :=
  (F.maxBoundary_isGreatest A).unique (F.maxBoundary_isGreatest A')

theorem big_maxBoundary_iff [IsIntegral T.X] : Big (logCanonical T.π (F.maxBoundary A)) ↔
    ∃ D : Set T.X, NC T.π D ∧ D ⊆ (Set.range j.hom)ᶜ ∧
      DiscTest F.B F.C.covering F.C.laws j D ∧ Big (logCanonical T.π D) := by
  constructor
  · intro h
    exact ⟨_,(F.maxBoundary_snc A).nc,F.maxBoundary_off A,F.maxBoundary_discTest A,h⟩
  · rintro ⟨D,hD,off,test,big⟩
    exact big_log_mono hD (F.maxBoundary_snc A)
      ((F.discTest_iff_subset_maxBoundary A hD.isClosed hD.isCartier off).mp test) big

theorem singleModel_of_maxBoundary [Smooth T.π] [IsIntegral T.X] [IsProjective T.π]
    (hd : DenseRange j.hom) (big : Big (logCanonical T.π (F.maxBoundary A))) : F.SingleModel := by
  obtain ⟨D,hD,off,test,h⟩ := (F.big_maxBoundary_iff A).mp big
  exact ⟨T,inferInstance,inferInstance,inferInstance,j,inferInstance,D,hd,hD,off,test,h⟩

/-- Every rejected component has a genuine holomorphic obstruction. Its centre
lies outside the entire selected divisor, even if the centre is a crossing. -/
theorem omitted_disc (i : Fin A.n) (hi : i ∉ F.retained A) :
    ∃ (r : ℝ) (l : ℂ → P.O.ratPt) (s : ℝ) (hl : ContinuousOn l (punctured r))
      (hp : 0 < s) (hpr : s < r) (d : ℂ → T.ratPt),
      F.B.FixedLoop F.C.covering F.C.laws (.mk (transverseCircle hl hp hpr)) ∧
      HolAt d 0 ∧ (j.pt ∘ l) =ᶠ[𝓝[≠] (0 : ℂ)] d ∧
      (d 0).val.support ∈ (A.I i).support ∧ (d 0).val.support ∉ F.maxBoundary A := by
  obtain ⟨c,u,z,k,hk,e⟩ := (F.omitted_iff_relation A i).mp hi
  obtain ⟨y,hy,a,ht⟩ := (A.tori i).genuine c
  obtain ⟨r,l,s,hl,hp,hpr,d,hd,hd0,hg,tr⟩ := disc_of_orders (A.hs.sncAt _) A.support a ht k hk
  obtain ⟨Y,tY,v,hv,⟨Δ⟩⟩ := F.C.originalDescent F.B F.op F.respect
  have fix := (fixed_transport hv Δ tr).mpr ((F.meridianReturns_word _ u z k).mp e)
  exact ⟨r,l,s,hl,hp,hpr,d,fix,hd,hg,hd0.symm ▸ hy,
    F.maxBoundary_discTest A r l s hl hp hpr fix d hd hg⟩

theorem mem_retained_iff_subset (i : Fin A.n) : i ∈ F.retained A ↔
    ((A.I i).support : Set T.X) ⊆ F.maxBoundary A := by
  constructor
  · exact fun hi _ hx => ⟨⟨i,hi⟩,hx⟩
  · intro sub
    by_contra hi
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hit,miss⟩ := F.omitted_disc A i hi
    exact miss (sub hit)

/-- It suffices to produce a big subfamily and check its components only. -/
theorem big_maxBoundary_of_shifts [IsIntegral T.X] (s : Set (Fin A.n))
    (sh : ∀ i ∈ s, F.BoundaryShifts (A.tori i))
    (big : Big (logCanonical T.π (A.divisor s))) : Big (logCanonical T.π (F.maxBoundary A)) :=
  (F.big_maxBoundary_iff A).mpr ⟨_,(A.crossings s).nc,A.off s,
    (F.discTest_divisor_iff A s).mpr (fun i hi => F.mem_retained_of_shifts A i (sh i hi)),big⟩

/-- Direct test for inclusion of a Cartier support. One can supply any finite
family of genuine tori on it, independent of the choices defining `A`. -/
theorem subset_maxBoundary_iff_noTorusRelation (hc : IsClosed D)
    (hd : (boundaryIdeal D).IsCartier) (off : D ⊆ (Set.range j.hom)ᶜ)
    (V : TorusFamily j A.I D) : D ⊆ F.maxBoundary A ↔ F.NoTorusRelation V :=
  (F.discTest_iff_subset_maxBoundary A hc hd off).symm.trans
    (F.discTest_iff_noTorusRelation A.hs A.support V)

/-- Any positive relation at a crossing simultaneously rules out every prime
through it. The torus need not be a representative in any chosen family. -/
theorem omitted_at_relation {n : ℕ} {y : T.ratPt}
    (a : Fin n ≃ Scheme.Hom.active y.val.support A.I)
    {t : C(Fin n → Circle,P.O.ratPt)}
    (ht : IsNormalTorus j A.I y (fun i => (a i).val) t)
    (u : F.B.base ⁻¹' {t 1}) (z : F.C.Z.proj ⁻¹' {F.B.obj u.val})
    (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) (e : word (F.meridianReturns t u z) k = 1) :
    y.val.support ∉ F.maxBoundary A ∧ ∀ i, y.val.support ∈ (A.I i).support → i ∉ F.retained A := by
  obtain ⟨r,l,s,hl,hp,hpr,d,hd,hd0,hg,tr⟩ := disc_of_orders (A.hs.sncAt _) A.support a ht k hk
  obtain ⟨Y,tY,v,hv,⟨Δ⟩⟩ := F.C.originalDescent F.B F.op F.respect
  have fix := (fixed_transport hv Δ tr).mpr ((F.meridianReturns_word _ u z k).mp e)
  have miss := F.maxBoundary_discTest A r l s hl hp hpr fix d hd hg
  rw [hd0] at miss
  exact ⟨miss,fun i hit hi => miss ((F.mem_retained_iff_subset A i).mp hi hit)⟩

end SelectedFrame

/-- An arbitrary projective SNC compactification of the actual window base. -/
structure WindowCompletion (O : SchFT ℂ) where
  T : SchFT ℂ
  j : O ⟶ T
  [sm : Smooth T.π]
  [integral : IsIntegral T.X]
  [proj : IsProjective T.π]
  [inc : IsOpenImmersion j.hom]
  dense : DenseRange j.hom
  snc : SNC T.π (Set.range j.hom)ᶜ

attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.irr FinitePatch.sm FinitePatch.qp

def WindowCompletion.tori {O : SchFT ℂ} (W : WindowCompletion O) : BoundaryTori W.j :=
  BoundaryTori.of_snc W.snc

variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R}

/-- No choice of a good model or of a frame is required to obtain the geometric pair. -/
theorem FinitePatch.exists_windowCompletion (P : FinitePatch J) : Nonempty (WindowCompletion P.O) := by
  obtain ⟨T,j,ho,hd,hs,hp,hi,h⟩ := base_pair P.O
  exact ⟨⟨T,j,hd,h⟩⟩

namespace PolarizedCover
open FlagIsometry
attribute [local instance] addW modW normV modV finV count flagAction
variable (P : PolarizedCover J)

/-- Fix the actual system once per immersed patch, prior to compactification. -/
def boundaryFrame (I : ImmersedPatch J) :
    letI := finiteDimensional_real P.b
    SelectedFrame P.Γ P.W (J.liftReduced P.selected) I.f I.patch := by
  letI := finiteDimensional_real P.b
  exact Classical.choice (I.frames (H := P.W) (J.germOrbits_liftReduced P.orbits)
    (holAt_subgroupAction P.b P.Q P.c P.form P.Γ P.pres)
    (J.branchHorizontal_liftReduced P.horizontal))

/-- Actual maximal divisor on any specified model, with all choices of tori internal. -/
def windowBoundary (I : ImmersedPatch J) (W : WindowCompletion I.patch.O) : Set W.T.X :=
  letI := finiteDimensional_real P.b
  (P.boundaryFrame I).maxBoundary W.tori

theorem windowBoundary_spec (I : ImmersedPatch J) (W : WindowCompletion I.patch.O) :
    letI := finiteDimensional_real P.b
    let F := P.boundaryFrame I
    SNC W.T.π (P.windowBoundary I W) ∧ IsGreatest
      {D : Set W.T.X | IsClosed D ∧ (boundaryIdeal D).IsCartier ∧
        D ⊆ (Set.range W.j.hom)ᶜ ∧ DiscTest F.B F.C.covering F.C.laws W.j D}
      (P.windowBoundary I W) := by
  let := finiteDimensional_real P.b
  exact ⟨(P.boundaryFrame I).maxBoundary_snc W.tori,
    (P.boundaryFrame I).maxBoundary_isGreatest W.tori⟩

/-- The only estimate left for this choice of frames is bigness on one
completion per patch. Neither the disc test nor a divisor is an input. -/
theorem singleModelEstimate_of_big_boundary
    (h : ∀ I : ImmersedPatch J, ∃ W : WindowCompletion I.patch.O,
      Big (logCanonical W.T.π (P.windowBoundary I W))) : P.SingleModelEstimate := by
  let := finiteDimensional_real P.b
  intro I
  obtain ⟨W,big⟩ := h I
  exact ⟨P.boundaryFrame I,(P.boundaryFrame I).singleModel_of_maxBoundary W.tori W.dense big⟩
end PolarizedCover

#print axioms LogPullback.positive_relation_iff
#print axioms SelectedFrame.omitted_iff_relation
#print axioms SelectedFrame.omitted_disc
#print axioms SelectedFrame.omitted_at_relation
#print axioms SelectedFrame.subset_maxBoundary_iff_noTorusRelation
#print axioms SelectedFrame.maxBoundary_isGreatest
#print axioms SelectedFrame.big_maxBoundary_iff
#print axioms SelectedFrame.big_maxBoundary_of_shifts
#print axioms SelectedFrame.maxBoundary_independent
#print axioms FinitePatch.exists_windowCompletion
#print axioms PolarizedCover.windowBoundary_spec
#print axioms PolarizedCover.singleModelEstimate_of_big_boundary
end Positive.Active
