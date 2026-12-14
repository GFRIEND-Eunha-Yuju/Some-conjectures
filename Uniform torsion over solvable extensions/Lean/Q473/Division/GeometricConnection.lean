import Q473.CountBridge.SmoothReduced
import Q473.CountBridge.ClosedFibre
import Q473.CountBridge.BaseChange
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! A connected scheme locally of finite type over a field with a rational
point remains connected after every field extension. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.CountBridge
namespace Q473.Division

variable {k L : Type} [Field k] [Field L] {X : Scheme.{0}}

/-- Two complementary clopens cannot both meet the fibre of a rational point. -/
private theorem connected_of_common_section (f : X ⟶ Spec (.of k))
    (g : Spec (.of L) ⟶ Spec (.of k)) [ConnectedSpace X]
    (common : ∀ U : Set ↥(pullback f g), IsClopen U → U.Nonempty → Uᶜ.Nonempty →
      ∃ s : Spec (.of k) ⟶ X, s ≫ f = 𝟙 _ ∧
        (pullback.fst f g '' U ∩ pullback.fst f g '' Uᶜ ∩ Set.range s).Nonempty) :
    ConnectedSpace ↥(pullback f g) := by
  obtain ⟨z, _⟩ := (pullback.fst f g).surjective (Classical.arbitrary X)
  refine connectedSpace_iff_clopen.mpr ⟨⟨z⟩, ?_⟩
  intro U hU
  by_cases he : U = ∅
  · exact Or.inl he
  right
  by_contra hne
  obtain ⟨s, hs, x, ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩, hx⟩ :=
    common U hU (Set.nonempty_iff_ne_empty.mpr he) (Set.nonempty_compl.mpr hne)
  obtain ⟨u, eu⟩ := preimage_section_range f g s hs
    (show a ∈ pullback.fst f g ⁻¹' Set.range s by rw [Set.mem_preimage, ea]; exact hx)
  obtain ⟨v, ev⟩ := preimage_section_range f g s hs
    (show b ∈ pullback.fst f g ⁻¹' Set.range s by rw [Set.mem_preimage, eb]; exact hx)
  apply hb
  rw [← ev, Subsingleton.elim v u, eu]
  exact ha

/-- For an algebraic extension the projection is also closed, so the image
of each nonempty clopen contains the prescribed rational point. -/
private theorem connected_of_integral_extension (f : X ⟶ Spec (.of k))
    (g : Spec (.of L) ⟶ Spec (.of k)) [IsIntegralHom g] [ConnectedSpace X]
    (s : Spec (.of k) ⟶ X) (hs : s ≫ f = 𝟙 _) :
    ConnectedSpace ↥(pullback f g) := by
  apply connected_of_common_section f g
  intro U hU hu hv
  have full (V : Set ↥(pullback f g)) (hV : IsClopen V) (h : V.Nonempty) :
      pullback.fst f g '' V = Set.univ := by
    apply IsClopen.eq_univ _ (h.image _)
    exact ⟨(pullback.fst f g).isClosedMap _ hV.1, (pullback.fst f g).isOpenMap _ hV.2⟩
  refine ⟨s, hs, ?_⟩
  rw [full U hU hu, full Uᶜ hU.compl hv, Set.univ_inter, Set.univ_inter]
  exact Set.range_nonempty _

/-- Over an algebraically closed field, the open images must meet at a
closed point. Every such point is rational. -/
private theorem connected_over_alg_closed [IsAlgClosed k] (f : X ⟶ Spec (.of k))
    (g : Spec (.of L) ⟶ Spec (.of k)) [LocallyOfFiniteType f] [ConnectedSpace X] :
    ConnectedSpace ↥(pullback f g) := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  apply connected_of_common_section f g
  intro U hU hu hv
  let p := pullback.fst f g
  have ho := p.isOpenMap U hU.2
  have hc := p.isOpenMap Uᶜ hU.compl.2
  have hcov : (Set.univ : Set X) ⊆ p '' U ∪ p '' Uᶜ := by
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ, p.surjective.range_eq]
  have hi : (p '' U ∩ p '' Uᶜ).Nonempty := by
    obtain ⟨x, _, hx⟩ := isPreconnected_univ _ _ ho hc hcov
      (by rw [Set.univ_inter]; exact hu.image p)
      (by rw [Set.univ_inter]; exact hv.image p)
    exact ⟨x, hx⟩
  obtain ⟨x, hx, hclosed⟩ := nonempty_inter_closedPoints hi (ho.inter hc).isLocallyClosed
  exact ⟨pointOfClosedPoint f x hclosed, pointOfClosedPoint_comp f x hclosed,
    x, hx, IsLocalRing.closedPoint k, pointOfClosedPoint_apply f x hclosed _⟩

/-- Compare the two base changes over an algebraic closure of the larger
field, then use surjectivity of the projection to descend connectedness. -/
theorem geometrically_connected_of_section (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [ConnectedSpace X]
    (s : Spec (.of k) ⟶ X) (hs : s ≫ f = 𝟙 _) : GeometricallyConnected f := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro E _ _
  let a := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  have : IsIntegralHom a := by
    apply IsIntegralHom.SpecMap_iff.mpr
    intro x
    exact (show IsAlgebraic k x from Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have := connected_of_integral_extension f a s hs
  let g := Spec.map (CommRingCat.ofHom (algebraMap k E))
  let b := Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure E)))
  let : Algebra k (AlgebraicClosure E) :=
    ((algebraMap E (AlgebraicClosure E)).comp (algebraMap k E)).toAlgebra
  let e : AlgebraicClosure k →ₐ[k] AlgebraicClosure E := IsAlgClosed.lift
  let c := Spec.map (CommRingCat.ofHom e.toRingHom)
  have he : b ≫ g = c ≫ a := by
    unfold b g c a
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (e.commutes x).symm
  have : ConnectedSpace ↥(pullback (pullback.snd f g) b) := by
    let i := pullbackLeftPullbackSndIso f g b ≪≫ pullback.congrHom (Eq.refl f) he ≪≫
      (pullbackLeftPullbackSndIso f a c).symm
    exact i.hom.homeomorph.connectedSpace_iff.mpr (connected_over_alg_closed (pullback.snd f a) c)
  exact (pullback.fst (pullback.snd f g) b).surjective.connectedSpace
    (pullback.fst (pullback.snd f g) b).continuous

/-- The connected proper smooth scheme with a rational point considered
in the closed subgroup construction is geometrically connected. -/
theorem connected_at_point {k : Type} [Field k] [NumberField k]
    (Y : Over (Spec (.of k))) (hp : IsProper Y.hom) (_hs : Smooth Y.hom)
    (h : ConnectedSpace Y.left) (y : Over.mk (𝟙 (Spec (.of k))) ⟶ Y) :
    GeometricallyConnected Y.hom :=
  geometrically_connected_of_section Y.hom y.left y.w

end Q473.Division
