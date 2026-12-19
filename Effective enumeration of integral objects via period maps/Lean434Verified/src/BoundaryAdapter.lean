import Q478.BoundaryInertia
import PositiveWordOpen
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
import PositiveRETBundleDiscrete
import PositiveRETBundleModel

/-!
# From geometric boundary inertia to the word criterion of §4.3

The divisorial orders of the pullback are intrinsic. One SNC presentation
computes the entire set of orders, even when a second presentation has other
labels. The witness in `FixedBoundary` only depends on the component through
an upper bound on the weight of the word. Consequently a transverse loop at
a component of *least* order suffices for all presentations. An empty boundary
requires no loop.
-/

open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Q478.Cover Q478.Cover.BoundaryInertia

namespace Positive
noncomputable section

set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4200
set_option backward.isDefEq.respectTransparency false

variable {L G : Type} [Group G] {k : L → ℕ} {T : (c : L) → Fin (k c) → G}
    {Q : FiniteImage G}

section Divisors

open Scheme.IdealSheafData

variable {X Y : Scheme.{0}} {μ : X ⟶ Y} {π : Y ⟶ Sp ℂ} {E : Set Y}

/-- Finite lengths of the pullback at codimension-one points over the boundary. -/
def boundaryOrders (μ : X ⟶ Y) (E : Set Y) : Set ℕ :=
  {r | ∃ x : X, μ x ∈ E ∧ Order.coheight x = 1 ∧
    ((boundaryIdeal E).comap μ).colength x = r}

/-- Generic points of the labels give every codimension-one point over `E`.
In particular, reindexing or choosing a different splitting cannot alter the
set of multiplicities. -/
theorem boundaryOrders_eq_range {ι : Type} [Fintype ι] {I : ι → X.IdealSheafData} {b : ι → ℕ}
    (hs : (μ ≫ π).SNC I) (hir : ∀ i, IsIrreducible ((I i).support : Set X))
    (hu : ∀ x, μ x ∈ E ↔ ∃ i, x ∈ (I i).support)
    (he : (boundaryIdeal E).comap μ = ∏ i, I i ^ b i) :
    boundaryOrders μ E = Set.range b := by
  have := hs.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian (μ ≫ π)
  have lab := hs.cartierLabels hir
  ext r
  constructor
  · rintro ⟨x, hx, hd, hr⟩
    obtain ⟨i, hi⟩ := (hu x).mp hx
    rw [lab.eq_of_mem hd hi, he, lab.colength_prod_pow b i] at hr
    exact ⟨i, by exact_mod_cast hr⟩
  · rintro ⟨i, rfl⟩
    refine ⟨(hir i).genericPoint, (hu _).mpr ⟨i, (lab.generic i).mem⟩, lab.coheight i, ?_⟩
    rw [he, lab.colength_prod_pow b i]

/-- It suffices to test the least intrinsic order. Conversely, given NC below
and SNC above, that test is necessary. No component or positivity assumption
is needed if the inverse image is empty. -/
theorem fixedBoundary_iff_least [CompactSpace X] (h : NC π E)
    (hs : SNC (μ ≫ π) (μ ⁻¹' E)) :
    FixedBoundary T Q μ π E ↔ ∀ r, IsLeast (boundaryOrders μ E) r → FixedWord T Q r := by
  constructor
  · intro hf r hr
    obtain ⟨n, I, b, hI, hir, hu, hb, he⟩ := boundary_multiplicities μ h hs
    obtain ⟨i, rfl⟩ := (boundaryOrders_eq_range hI hir hu he).le hr.1
    exact hf n I b hI hir hu hb he i
  · intro hf n I b hI hir hu _ he i
    have horders := boundaryOrders_eq_range hI hir hu he
    have hne : (boundaryOrders μ E).Nonempty := ⟨b i, horders.ge ⟨i, rfl⟩⟩
    have hr : IsLeast (boundaryOrders μ E) (sInf (boundaryOrders μ E)) :=
      ⟨Nat.sInf_mem hne, fun _ hr ↦ Nat.sInf_le hr⟩
    obtain ⟨c, a, g, x, hn, hle, hx⟩ := hf _ hr
    exact ⟨c, a, g, x, hn, hle.trans (hr.2 (horders.ge ⟨i, rfl⟩)), hx⟩

end Divisors

section LocalLoop

variable {X Y : Scheme.{0}} {μ : X ⟶ Y} {π : Y ⟶ Sp ℂ} {E : Set Y}
  {R P H : Type} [TopologicalSpace R] [TopologicalSpace P] [Group H] [MulAction H P]
  {p : P → R} {hp : IsQuotientCoveringMap p H}

/-- A single transverse loop at the least order, when there is one. In particular
there is no demand for an identification of the labels in all SNC splittings. -/
def LeastBoundaryLoop (T : (c : L) → Fin (k c) → G) (Q : FiniteImage G)
    (hp : IsQuotientCoveringMap p H) (μ : X ⟶ Y) (E : Set Y) : Prop :=
  ∀ r, IsLeast (boundaryOrders μ E) r →
    ∃ d : MonomialData.{0,0,0,0,0,0,0} T Q hp r, d.Positive

/-- One may use any single geometric factorization. It suffices to supply the
local data on just one minimizer. This includes the empty-label case. -/
theorem leastBoundaryLoop_of_presentation {ι : Type} [Fintype ι]
    {I : ι → X.IdealSheafData} {b : ι → ℕ}
    (hs : (μ ≫ π).SNC I) (hir : ∀ i, IsIrreducible ((I i).support : Set X))
    (hu : ∀ x, μ x ∈ E ↔ ∃ i, x ∈ (I i).support)
    (he : (boundaryIdeal E).comap μ = ∏ i, I i ^ b i)
    (hloop : Nonempty ι → ∃ i, (∀ j, b i ≤ b j) ∧
      ∃ d : MonomialData.{0,0,0,0,0,0,0} T Q hp (b i), d.Positive) :
    LeastBoundaryLoop T Q hp μ E := by
  intro r hr
  rw [boundaryOrders_eq_range hs hir hu he] at hr
  obtain ⟨i, rfl⟩ := hr.1
  obtain ⟨j, hmin, hw⟩ := hloop ⟨i⟩
  rwa [le_antisymm (hr.2 (Set.mem_range_self j)) (hmin i)]

/-- The fixed point, its nontrivial word and its weight bound are all derived
from the least-order transverse loop and the local positive character. -/
theorem fixedBoundary_of_least_loop [CompactSpace X] (h : NC π E)
    (hs : SNC (μ ≫ π) (μ ⁻¹' E)) (hl : LeastBoundaryLoop T Q hp μ E) :
    FixedBoundary T Q μ π E := by
  apply (fixedBoundary_iff_least h hs).mpr
  intro r hr
  obtain ⟨d, hd⟩ := hl r hr
  exact fixedWord_family_of_monomial (b := fun _ : Unit ↦ r) (fun _ ↦ d) (fun _ ↦ hd) ()

end LocalLoop

section RegularBundle

variable {I X A : Type} [TopologicalSpace X] [Group A] [TopologicalSpace A]
    [DiscreteTopology A] (Z : FiberBundleCore I X A)

/-- The deck action used in `ret_bundle_discrete` acts on the right by the inverse. -/
@[instance_reducible] def boundaryDeckAction : MulAction A Z.TotalSpace where
  smul := retDeck Z
  one_smul := (ret_deck_laws Z).1
  mul_smul := (ret_deck_laws Z).2.1

/-- A regular discrete bundle in the upstream RET construction is a quotient
cover in the sense needed for the meridian calculation. -/
theorem boundaryQuotientCover
    (he : ∀ i j x (v g : A), Z.coordChange i j x (v * g) = Z.coordChange i j x v * g) :
    letI := boundaryDeckAction Z
    IsQuotientCoveringMap Z.proj A := by
  let _ := boundaryDeckAction Z
  obtain ⟨h, hf, hc, hover, hinj, htrans, _, _⟩ := ret_bundle_discrete Z he
  apply (isQuotientCoveringMap_iff_isCoveringMap_and ..).mpr
  refine ⟨h, hf, ⟨hc⟩, ⟨fun _ _ x h ↦ hinj x h⟩, ?_⟩
  intro x y
  constructor
  · intro hxy
    exact htrans y x hxy.symm
  · rintro ⟨g, rfl⟩
    exact hover g y

end RegularBundle

section RETModel

open OAI.NumberTheory.Transcendence.Geo

variable {I : Type} {M V : SchFT ℂ} (Q : FiniteImage G)
    [TopologicalSpace Q.carrier] [DiscreteTopology Q.carrier]
    (Z : FiberBundleCore I M.ratPt Q.carrier)
    (he : ∀ i j x (v g : Q.carrier), Z.coordChange i j x (v * g) = Z.coordChange i j x v * g)

/-- Use the comparison homeomorphism from `ret_bundle_model`. The transverse
loop lives in the algebraic model, and the lifted coordinate paths only start
on one chosen sheet. Their endpoints compute the action. Right deck translation
by the inverse corresponds to left monodromy through the opposite group. -/
theorem monomialWitness_of_ret_paths (ρ : V ⟶ M) (cmp : Z.TotalSpace ≃ₜ V.ratPt)
    (hcmp : ∀ z, ρ.pt (cmp z) = Z.proj z)
    {B U : Type} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [TopologicalSpace U] [SimplyConnectedSpace U]
    (c : L) (a : Fin (k c) → ℕ) {e r : ℕ} (hpos : 0 < e) (hle : (∑ i, a i) * e ≤ r)
    (f : C(U × (Fin (k c) → B), M.ratPt)) {u : U} (η : Path u u) (γ : Path (1 : B) 1)
    {z : V.ratPt} (δ : Path z z)
    (hδ : ∀ t, ρ.pt (δ t) = f (η t, fun j ↦ γ t ^ (a j * e)))
    (g : G) (z₀ : Z.proj ⁻¹' {f (u, 1)})
    (lift : ∀ i, Path z₀.val (retDeck Z (Q.map (g * T c i * g⁻¹))⁻¹ z₀.val))
    (hlift : ∀ i t, Z.proj (lift i t) = f (u, fun j ↦ if j = i then γ t else 1))
    (χ : Subgroup.closure (Set.range (T c)) →* Multiplicative ℤ)
    (hs : ∀ i, 0 ≤ (χ (localGenerator (T c) i)).toAdd)
    (ht : ∃ i, 0 < a i ∧ 0 < (χ (localGenerator (T c) i)).toAdd) :
    letI := boundaryDeckAction Z
    ∃ d : MonomialData.{0,0,0,0,0,0,0} T Q (boundaryQuotientCover Z he) r, d.Positive := by
  let _ := boundaryDeckAction Z
  let hp := boundaryQuotientCover Z he
  let φ := (MulEquiv.inv' Q.carrier).symm.toMonoidHom
  have hact (i : Fin (k c)) : φ (hp.fundamentalGroupToMulOpposite z₀ (meridians f u γ i)) =
      Q.map (g * T c i * g⁻¹) := by
    let d := Q.map (g * T c i * g⁻¹)
    let y : Z.proj ⁻¹' {f (u, 1)} := ⟨retDeck Z d⁻¹ z₀.val, z₀.property⟩
    have hy : hp.isCoveringMap.monodromy (meridians f u γ i).toPath z₀ = y := by
      apply hp.isCoveringMap.monodromy_eq_of_map_eq (.mk (lift i))
      let F : C((Fin (k c) → B), M.ratPt) := f.comp ⟨fun v ↦ (u, v), by fun_prop⟩
      have eq : (lift i).map hp.continuous =
          ((loopPath (axisLoop γ i)).map F.continuous).cast z₀.property y.property :=
        Path.ext (funext (hlift i))
      exact congrArg Path.Homotopic.Quotient.mk eq
    have hpath : hp.fundamentalGroupToMulOpposite z₀ (meridians f u γ i) =
        MulOpposite.op d⁻¹ := by
      rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff, hy]
      rfl
    rw [hpath]
    exact inv_inv d
  have hform (t) : Z.proj ((δ.map cmp.symm.continuous) t) = f (η t, fun i ↦ γ t ^ (a i * e)) := by
    change Z.proj (cmp.symm (δ t)) = _
    rw [← hcmp, cmp.apply_symm_apply, hδ]
  exact ⟨{ B := B, U := U, c := c, a := a, e := e, pos := hpos, le := hle,
           f := f, u := u, η := η, γ := γ, z := cmp.symm z, δ := δ.map cmp.symm.continuous,
           formula := hform, z₀ := z₀, g := g, φ := φ, action := hact }, χ, hs, ht⟩

end RETModel

section Models

open Bridge434.Cech

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ}
    (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens)
    {Y : SchFT ℂ} [IsIntegral Y.X] {E : Set Y.X}

/-- A nonempty smooth model with SNC boundary has a point away from it. -/
theorem exists_off_snc {Z : Scheme.{0}} [Nonempty Z] {π : Z ⟶ Sp ℂ} {B : Set Z}
    (hs : SNC π B) : ∃ x : Z, x ∉ B := by
  obtain ⟨x, hx⟩ := hs.nc.isCartier.dense_compl.nonempty
  exact ⟨x, fun hx' ↦ hx ((mem_support_boundaryIdeal hs.nc.isClosed).mpr hx')⟩

/-- The usual common-open data together with a single local calculation give
`WordOpen`. Neither an off-boundary point nor any fixed-point data are inputs. -/
theorem wordOpen_of_least_loop (h : NC Y.π E)
    {V B A C Z : SchFT ℂ} (q : V ⟶ N) (i : B ⟶ V) (f : B ⟶ A)
    (v : C ⟶ A) (w : C ⟶ Z) (μ : Z ⟶ Y)
    [IsIntegral Z.X] [IsDominant μ.hom] [IsFinite q.hom] [Etale q.hom]
    [IsOpenImmersion i.hom] [Surjective f.hom] [IsOpenImmersion v.hom]
    [IsOpenImmersion w.hom] [IsDominant w.hom] [IsProjective Z.π]
    (hu : Set.range (i ≫ q ≫ p).hom ⊆ Set.range U.ι)
    (ha : HasAction D ((i ≫ q ≫ p).hom ≫ a) f.hom)
    (hd : 0 < topologicalKrullDim Z.X)
    (halg : letI := μ.hom.mapFn.toAlgebra; Algebra.IsAlgebraic Y.X.Fn Z.X.Fn)
    (hs : SNC (μ.hom ≫ Y.π) (μ.hom ⁻¹' E)) (het : ∃ x, μ.hom.EtaleAt x)
    {R P H : Type} [TopologicalSpace R] [TopologicalSpace P] [Group H] [MulAction H P]
    {ρ : P → R} {hp : IsQuotientCoveringMap ρ H}
    (hl : LeastBoundaryLoop T Q hp μ.hom E) :
    WordOpen (D := D) p a U Y E T Q := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  exact ⟨V, B, A, C, Z, q, i, f, v, w, μ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hu, inferInstance, ha, inferInstance,
    inferInstance, inferInstance, inferInstance, hd, halg, hs, het, exists_off_snc hs,
    fixedBoundary_of_least_loop h hs hl⟩

variable [Smooth Y.π] [Fintype L] {I A : Type} {J : I → Type} {K n : Type}
    [Field K] [Fintype n] [DecidableEq n] [Finite I] [∀ i, Finite (J i)] [Finite A]

/-- The required depth is chosen using the base pair alone, before the
upstairs model, its boundary components and its meridians are known. -/
def boundaryDepth (h : NC Y.π E) (hb : Big (logCanonical Y.π E)) : ℕ := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  exact (eventually_big_ram h hb).exists.choose

variable (gen : ∀ i : I, J i → (Matrix n n K)ˣ) (arrow : A → (Matrix n n K)ˣ)
    (T₀ : (c : L) → Fin (k c) → transportSubgroup gen arrow)

/-- A single quotient at the depth required for bigness. -/
def boundaryImage (h : NC Y.π E) (hb : Big (logCanonical Y.π E)) :
    FiniteImage (transportSubgroup gen arrow) :=
  (transport_inertia gen arrow T₀ (boundaryDepth h hb) (MonoidHom.id _)).choose

theorem boundaryImage_preserves (h : NC Y.π E) (hb : Big (logCanonical Y.π E)) :
    PreservesInertia T₀ (boundaryDepth h hb) (boundaryImage gen arrow T₀ h hb) :=
  (transport_inertia gen arrow T₀ (boundaryDepth h hb) (MonoidHom.id _)).choose_spec.1

/-- `cover_of_word` only needs a model for the selected quotient. Apply the
uniform bigness theorem directly at the chosen depth, with no quantification
over other finite quotients or other upstairs models. -/
theorem cover_of_selected_word (h : NC Y.π E) (hb : Big (logCanonical Y.π E))
    (ho : WordOpen (D := D) p a U Y E T₀ (boundaryImage gen arrow T₀ h hb)) :
    CoverOnNormal (D := D) W N p a U := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  have sep : SeparatesShortWords T₀ (boundaryDepth h hb) (boundaryImage gen arrow T₀ h hb) :=
    (boundaryImage_preserves gen arrow T₀ h hb).separates
  obtain ⟨V,B,F,C,Z,q,i,f,v,w,μ,hz,hμ,_,hq,he,hi,hu,hf,ha,hv,hw,hd,hp,
    hpos,halg,hs,het,hx,hram⟩ := ramified_of_word (D := D) p a U Y h sep ho
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := quasiSeparatedSpace_of_quasiSeparated Z.π
  have hbig := (eventually_big_ram h hb).exists.choose_spec.2 μ.hom halg hs het hx hram
  have hsm := hs.smooth
  have hzsm : Smooth Z.π := μ.over ▸ hsm
  have hbZ : Big (canonical Z.π) := by
    have aux (π : Z.X ⟶ Sp ℂ) [Smooth π] (e : π = Z.π) (b : Big (canonical π)) :
        Big (canonical Z.π) := by subst π; exact b
    exact aux _ μ.over hbig
  exact common_open (D := D) p a U q i hu f ha v w hpos hbZ

end Models

#print axioms boundaryOrders_eq_range
#print axioms fixedBoundary_iff_least
#print axioms leastBoundaryLoop_of_presentation
#print axioms fixedBoundary_of_least_loop
#print axioms boundaryQuotientCover
#print axioms monomialWitness_of_ret_paths
#print axioms wordOpen_of_least_loop
#print axioms boundaryImage_preserves
#print axioms cover_of_selected_word

end
end Positive
