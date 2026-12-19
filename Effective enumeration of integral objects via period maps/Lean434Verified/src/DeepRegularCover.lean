import RegularCover

/-! # One regular reduction for the entire exponent box of §4.3

The reduction works on the group of all transports, including the arrows of
the atlas. The same quotient controls every chart and every base path. Its
kernel is torsion free and any algebraic realization spreads to the entire
normalization. No positivity assumptions enter this construction.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec
open TransverseOrders BoundaryDetection
section Reduction
variable {B : Type} [Group B] {w : B} {q q₀ : FiniteImage B} {m : ℕ}

/-- A refinement cannot shorten the return time. -/
theorem inertia_of_refinement (le : q.map.ker ≤ q₀.map.ker) (h : InertiaBound q₀ m w) :
    InertiaBound q m w := by
  have hpow : q₀.map w ^ orderOf (q.map w) = 1 := by
    rw [← map_pow]
    apply le (show w ^ orderOf (q.map w) ∈ q.map.ker from ?_)
    rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
  have hle := orderOf_le_of_pow_eq_one (orderOf_pos (q.map w)) hpow
  constructor
  · intro hw
    exact le_antisymm (Nat.le_of_dvd hw.orderOf_pos (orderOf_map_dvd q.map w))
      ((h.1 hw).symm.le.trans hle)
  · exact fun hw => (h.2 hw).trans_le hle

/-- Simultaneously prescribe a finite quotient to refine, a box of inertia
products and a torsion-free kernel. In particular this can be iterated. -/
theorem reduce_box_refining {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Γ : Subgroup (V ≃ₗ[ℝ] V)) (fg : Γ.FG)
    {C : Type} {k : C → ℕ} (T : (c : C) → Fin (k c) → Γ) (m : ℕ)
    (hc : (classes T m).Finite) (start : FiniteImage Γ) :
    ∃ q : FiniteImage Γ, q.map.ker ≤ start.map.ker ∧ PreservesInertia T m q ∧
      TorsionFreeKernel q := by
  obtain ⟨a,ha⟩ := reduce_classes Γ fg T m hc ∅ Set.finite_empty
  have : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr fg
  let h := a.map.prod start.map
  obtain ⟨q,le,hfree⟩ := torsionFree_refinement ((complexMatrix V).comp Γ.subtype)
    ((complexMatrix_injective V).comp Subtype.coe_injective) (ofHom h)
  have proj (g : Γ) (hg : g ∈ q.map.ker) : h g = 1 :=
    congrArg (fun z : h.range => z.val) (show (ofHom h).map g = 1 from le hg)
  have l : q.map.ker ≤ a.map.ker := fun g hg => congrArg Prod.fst (proj g hg)
  exact ⟨q,fun g hg => congrArg Prod.snd (proj g hg),
    fun c t ht => inertia_of_refinement l (ha.inertia c t ht),hfree⟩
end Reduction

variable {S S' S₀ : Scheme.{0}} {D : Atlas S} {R : Atlas S'} {R₀ : Atlas S₀}
    {N W O Z A : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}

attribute [local instance] FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT
namespace SelectedFrame

namespace Restriction
variable {F : SelectedFrame G H L f P} (r : F.Restriction)
variable {Y : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {ι : Type} {I : ι → Y.X.IdealSheafData}
    (hs : Y.π.SNC I) (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)

/-- For every choice of depth and starting quotient, an algebraic covering
with the required bounds exists on the window. The action on its restriction
can have more than one orbit. -/
theorem deep (m : ℕ) (start : FiniteImage (F.C.loopGroup r.b)) :
    ∃ (q : FiniteImage (F.C.loopGroup r.b)) (A : SchFT ℂ) (π : A ⟶ P.O),
      q.map.ker ≤ start.map.ker ∧ PreservesInertia (matrices hs he r.monodromy) m q ∧
      TorsionFreeKernel q ∧ Realizes r.monodromy q π ∧ TorsionFreeOn r.monodromy π := by
  obtain ⟨q,le,hq,free⟩ := reduce_box_refining _ r.fg (matrices hs he r.monodromy) m
    (matrices_finite hs he r.monodromy m) start
  obtain ⟨A,π,real⟩ := realization r.monodromy q
  exact ⟨q,A,π,le,hq,free,real,torsionFreeOn_of_realizes real free (𝟙 A) (Category.id_comp π)⟩

/-- Both the compactification and the arbitrarily deep realizations over
it are available without geometric bounds. Each realization extends over
the given open and closed part of the normalization. -/
theorem compactification_and_covers [IsAffine R.U] (hn : nnNormal R.U)
    (e : J.obj ⟶ N) [IsOpenImmersion e.hom] [IsClosedImmersion e.hom] :
    ∃ (Y : SchFT ℂ) (j : P.O ⟶ Y) (_ : IsOpenImmersion j.hom) (_ : DenseRange j.hom)
      (_ : Smooth Y.π) (_ : IsProjective Y.π) (_ : IsIntegral Y.X)
      (ι : Type) (_ : Fintype ι) (I : ι → Y.X.IdealSheafData) (hs : Y.π.SNC I)
      (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support),
      ∀ (m : ℕ) (start : FiniteImage (F.C.loopGroup r.b)),
      ∃ (q : FiniteImage (F.C.loopGroup r.b)) (A : SchFT ℂ) (π : A ⟶ P.O),
        q.map.ker ≤ start.map.ker ∧ PreservesInertia (matrices hs he r.monodromy) m q ∧
        TorsionFreeKernel q ∧ Realizes r.monodromy q π ∧ TorsionFreeOn r.monodromy π ∧
        Spreads (P.v ≫ e) P.g π := by
  obtain ⟨Y,j,ho,hd,hsm,hp,hY,ι,I,hs,he⟩ := base_pair P.O
  have := hs.finite
  let hι := Fintype.ofFinite ι
  refine ⟨Y,j,ho,hd,hsm,hp,hY,ι,hι,I,hs,he,?_⟩
  intro m start
  obtain ⟨q,A,π,le,hq,free,real,onA⟩ := r.deep hs he m start
  exact ⟨q,A,π,le,hq,free,real,onA,r.spreads hn e real⟩

#print axioms inertia_of_refinement
#print axioms reduce_box_refining
#print axioms deep
#print axioms compactification_and_covers
end Restriction
end SelectedFrame
end Positive.Active
end
