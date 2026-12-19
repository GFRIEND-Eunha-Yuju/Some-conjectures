import ActiveMeridian

/-! # Selecting a reduced divisor by meridian tests

Every omitted irreducible component admits genuine transverse discs and
every such disc on its smooth stratum has a trivial marked word. Components
with a nontrivial test are retained. No bound is required for omitted ones.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter Topology OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData
open Q478.Cover Q478.Cover.BoundaryInertia
open scoped ENat
namespace Positive.Active
open TransverseOrders OrderComparison BoundaryDetection Resolved
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens} {Y O : SchFT ℂ} {j : O ⟶ Y}
    {L G : Type} [Group G] {k : L → ℕ} {T : (c : L) → Fin (k c) → G} {Q : FiniteImage G}
    {ι : Type} [Fintype ι] {I : ι → Y.X.IdealSheafData} {m : ℕ}
    {Z : SchFT ℂ} {μ : Z ⟶ Y} {E : Set Y.X} {n : ℕ} {J : Fin n → Z.X.IdealSheafData}

/-- A transverse test away from all crossings upstairs. -/
def Single (J : Fin n → Z.X.IdealSheafData) (i : Fin n) (b : Arc μ E) : Prop :=
  (b.p 0).support ∈ (J i).support ∧ ∀ l, l ≠ i → (b.p 0).support ∉ (J l).support

theorem single_order (hs : (μ.hom ≫ Y.π).SNC J)
    (hu : ∀ x, μ.hom x ∈ E ↔ ∃ i, x ∈ (J i).support)
    {r : Fin n → ℕ} (eq : (boundaryIdeal E).comap μ.hom = ∏ i, J i ^ r i)
    {i : Fin n} {b : Arc μ E} (hsing : Single J i b) :
    analyticOrderAt b.trace 0 = (r i : ℕ∞) := by
  apply b.order
  apply pullback_span eq hsing.2
  have hd : boundaryIdeal (μ.hom ⁻¹' E) = ∏ l, J l := boundaryIdeal_eq_prod hs hu
  rw [← b.upstairs, hd, stalk_prod, Finset.prod_eq_single i]
  · intro l _ hl
    rw [Ideal.one_eq_top]
    exact not_ne_iff.mp fun hn => hsing.2 l hl ((mem_support_iff_stalk_ne_top _).mpr hn)
  · simp

theorem single_exists (h : NC Y.π E) (hs : (μ.hom ≫ Y.π).SNC J)
    (hir : ∀ i, IsIrreducible ((J i).support : Set Z.X))
    (hu : ∀ x, μ.hom x ∈ E ↔ ∃ i, x ∈ (J i).support) (i : Fin n) :
    ∃ b : Arc μ E, Single J i b := by
  obtain ⟨x,hx,hV⟩ := exists_single_point hs hir i
  have hZ : Z.π.SNC J := μ.over ▸ hs
  obtain ⟨p,t,hp,h0,ho,ht,ht',heq⟩ := coordinate_arc hZ i hx
  have hd : boundaryIdeal (μ.hom ⁻¹' E) = ∏ l, J l := boundaryIdeal_eq_prod hs hu
  have hd' : (boundaryIdeal (μ.hom ⁻¹' E)).stalk x.val.support = Ideal.span {t x.val.support} := by
    rw [hd, stalk_prod, Finset.prod_eq_single i]
    · exact ht'
    · intro l _ hl
      rw [Ideal.one_eq_top]
      exact not_ne_iff.mp fun hn => hV l hl ((mem_support_iff_stalk_ne_top _).mpr hn)
    · simp
  obtain ⟨g,_,hg⟩ := h.isCartier.exists_stalk (μ.hom x.val.support)
  obtain ⟨f,hf,hfg⟩ := Y.X.exists_regAt g
  rw [← hfg] at hg
  have hbase : ∀ᶠ z in 𝓝 (0 : ℂ), Z.π.pt (p z) = Sp.pt (RingHom.id ℂ) :=
    ho.mono fun z hz => hz.trans x.property
  have hit := (hu _).mpr ⟨i,hx⟩
  rw [← h0] at ht hd' hit hf hg hx hV
  exact ⟨⟨p,hp,hbase,hit,t,ht,hd',heq,f,hf,hg⟩,hx,hV⟩

/-- Output of the splitting: no reference to a lower bound for the
multiplicities in the definition of this decomposition. -/
structure Split (μ : Z ⟶ Y) (E : Set Y.X) (test : Arc μ E → Prop) where
  n : ℕ
  J : Fin n → Z.X.IdealSheafData
  hs : (μ.hom ≫ Y.π).SNC J
  irred : ∀ i, IsIrreducible ((J i).support : Set Z.X)
  support : ∀ x, μ.hom x ∈ E ↔ ∃ i, x ∈ (J i).support
  selected : Set (Fin n)
  active : ∀ i, i ∈ selected ↔ ∃ b : Arc μ E, Single J i b ∧ ¬test b
  realized : ∀ i, ∃ b : Arc μ E, Single J i b

namespace Split
variable {test : Arc μ E → Prop}

def divisor (P : Split μ E test) := locus P.J (Function.Embedding.subtype P.selected)

theorem crossings (P : Split μ E test) : SNC (μ.hom ≫ Y.π) P.divisor :=
  snc P.hs _

theorem subset (P : Split μ E test) : P.divisor ⊆ μ.hom ⁻¹' E := by
  rintro x ⟨i,hi⟩
  exact (P.support x).mpr ⟨i.val,hi⟩

theorem omitted (P : Split μ E test) (i : Fin P.n) (hi : i ∉ P.selected) :
    (∃ b : Arc μ E, Single P.J i b) ∧ (∀ b : Arc μ E, Single P.J i b → test b) := by
  refine ⟨P.realized i,fun b hb => ?_⟩
  by_contra hn
  exact hi ((P.active i).mpr ⟨b,hb,hn⟩)
end Split

theorem split_of_low (h : NC Y.π E) (hs : SNC (μ.hom ≫ Y.π) (μ.hom ⁻¹' E))
    (test : Arc μ E → Prop) (low : ∀ b : Arc μ E, ∀ t : ℕ,
      analyticOrderAt b.trace 0 = (t : ℕ∞) → t < m → test b) :
    ∃ P : Split μ E test, (boundaryIdeal E).comap μ.hom ≤ boundaryIdeal P.divisor ^ m := by
  classical
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  obtain ⟨n,J,r,hJ,ir,hu,_,he⟩ := boundary_multiplicities μ.hom h hs
  let A : Set (Fin n) := {i | ∃ b : Arc μ E, Single J i b ∧ ¬test b}
  let P : Split μ E test := ⟨n,J,hJ,ir,hu,A,fun _ => Iff.rfl,single_exists h hJ ir hu⟩
  refine ⟨P,ideal_le μ.hom hJ he (Function.Embedding.subtype A) ?_⟩
  intro i
  obtain ⟨b,hb,hn⟩ := i.property
  exact le_of_not_gt fun hlt => hn (low b _ (single_order hJ hu he hb) hlt)

variable [IsOpenImmersion j.hom]

theorem split_meridians (hs : Y.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    (M : BoundaryModel (D := D) p a U Y (Set.range j.hom)ᶜ)
    (ρ : M.A ⟶ O) [IsFinite ρ.hom] [Etale ρ.hom]
    (hc : M.v ≫ ρ ≫ j = M.w ≫ M.μ)
    (hb : M.μ.hom ⁻¹' (Set.range j.hom)ᶜ = (Set.range M.w.hom)ᶜ)
    (sep : AvoidsLightWords T m Q) (labels : Markings hs he ρ T Q) :
    ∃ P : Split M.μ (Set.range j.hom)ᶜ (Trivial hs he ρ T Q),
      Eff (M.μ.hom.lineMap (boundaryLine (Set.range j.hom)ᶜ) / boundaryLine P.divisor ^ m) := by
  have h := SNC.nc (show SNC Y.π (Set.range j.hom)ᶜ from ⟨ι,I,hs,he⟩)
  obtain ⟨P,hle⟩ := split_of_low (μ := M.μ) (m := m) h M.snc (Trivial hs he ρ T Q)
    (fun b _ => low_trivial hs he M ρ hc hb sep labels b)
  have := M.integral
  exact ⟨P,effective_of_ideal M.μ.hom h P.crossings (exists_off_snc M.snc) hle⟩

#print axioms single_order
#print axioms single_exists
#print axioms Split.omitted
#print axioms split_of_low
#print axioms split_meridians
end
end Positive.Active
