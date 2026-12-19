import TestSplit53Cartier

/-! # The remaining test uses ordinary generators on bad closed fibres only

In a smooth scheme an ideal that is Cartier on a dense open is nowhere
zero in the stalks.  Whether it is locally a Cartier divisor can thus be
checked by plain principal generation at the remaining closed points.
We apply this on the target pullback, not on the singular node. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace Topology
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive Positive.Active Positive.Whole Positive.TheoremSix Q478.Res.Glue
open Positive.Whole.IsolatedCentre
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
variable {X Z M S : Scheme.{0}}

/-- No non-zero-divisor condition at the bad points is needed. -/
theorem cartier_iff_closed_generators {k : Type} [Field k] (f : X ⟶ Sp k) [Smooth f]
    {U : X.Opens} (d : Dense (U : Set X)) {I : X.IdealSheafData} (c : (I.comap U.ι).IsCartier) :
    I.IsCartier ↔ ∀ x ∈ closedPoints X, x ∉ U → ∃ a : X.Os x, I.stalk x = Ideal.span {a} := by
  have := LocallyOfFiniteType.jacobsonSpace f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have good (x : X) (hx : x ∈ U) : PrincipalCartier (I.stalk x) := by
    let y : U.toScheme := ⟨x,hx⟩
    have hy := c.principal y
    rw [stalk_comap] at hy
    exact PrincipalCartier.of_map _ (U.ι.bijective_mapOs y) hy
  constructor
  · intro h x _ _
    obtain ⟨a,_,e⟩ := h.principal x
    exact ⟨a,e⟩
  intro h
  refine ⟨fg I,fun x ↦ ?_⟩
  have nz : I.stalk x ≠ ⊥ := by
    intro he
    have eq := ((fg I).fgAt x).eventually_eq (fg_bot.fgAt x) (he.trans (stalk_bot x).symm)
    obtain ⟨G,hG,op,hx⟩ := mem_nhds_iff.mp eq
    obtain ⟨y,hy,gy⟩ := d.exists_mem_open op ⟨x,hx⟩
    have y0 : I.stalk y = ⊥ := (show I.stalk y = (⊥ : X.IdealSheafData).stalk y from hG gy).trans (stalk_bot y)
    obtain ⟨a,ha,ea⟩ := good y hy
    have := (f.smoothAt y).isDomain
    exact mem_nonZeroDivisors_iff_ne_zero.mp ha (Ideal.span_singleton_eq_bot.mp (ea.symm.trans y0))
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
  obtain ⟨a,ha⟩ : ∃ a : X.Os y, I.stalk y = Ideal.span {a} := by
    by_cases hU : y ∈ U
    · obtain ⟨b,_,e⟩ := good y hU
      exact ⟨b,e⟩
    · exact h y hc hU
  obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
  have eq := ((fg I).fgAt y).eventually_eq (fgAt_span_singleton hs) ha
  obtain ⟨G,hG,op,gy⟩ := mem_nhds_iff.mp eq
  have hx : I.stalk x = Ideal.span {s x} := hG ((specializes_iff_mem_closure.mpr hy).mem_open op gy)
  have := (f.smoothAt x).isDomain
  exact ⟨s x,mem_nonZeroDivisors_iff_ne_zero.mpr (fun e ↦ nz (hx.trans (Ideal.span_singleton_eq_bot.mpr e))),hx⟩

variable {D : Atlas S} [GroupoidLaws D] {a : Z ⟶ D.U} {k : Type} [Field k] {z : Z ⟶ Sp k}
  {p : M ⟶ Z} {O : Z.Opens}
open AtlasAction

/-- Over any saturated open on which the modification is unchanged, the
    source ideal becomes Cartier on the target pullback without any lift. -/
theorem cartier_on_arrows [IsIso (p ∣_ O)] (A : AtlasAction D a z) (sat : A.Saturated O)
    {I : Z.IdealSheafData} (h : (I.comap O.ι).IsCartier) :
    ((I.comap (actionPullbackMap D.t a p rfl ≫ A.act)).comap
      ((pullback.snd D.t (p ≫ a) ≫ p) ⁻¹ᵁ O).ι).IsCartier := by
  have := A.source_etale
  let f := actionPullbackMap D.t a p rfl
  let V := pullback.snd D.t a ⁻¹ᵁ O
  have hd : IsIso (f ∣_ V) := modification_isIso_baseChange (actionPullbackMap_square D.t a p rfl).flip
    (inferInstance : IsIso (p ∣_ O))
  have hv : ((I.comap A.act).comap V.ι).IsCartier := by
    rw [← comap_comp,show V = A.act ⁻¹ᵁ O from sat.symm,← morphismRestrict_ι,comap_comp]
    exact h.comap _
  rw [← actionPullbackMap_snd D.t a p rfl,Scheme.Hom.comp_preimage,comap_comp,
    ← comap_comp,← morphismRestrict_ι,comap_comp]
  exact hv.comap (f ∣_ V)

/-- Necessary and sufficient, for a fixed smooth model, at the bad closed
    points of the arrow space. No regularity condition on the generators is required. -/
theorem action_iff_closed_generators [IsSeparated p] [IsIso (p ∣_ O)] [Smooth (p ≫ z)]
    (A : AtlasAction D a z) (sat : A.Saturated O) (dp : Dense ((p ⁻¹ᵁ O : M.Opens) : Set M))
    {I : Z.IdealSheafData} (h : (I.comap O.ι).IsCartier) (b : I.IsBlowup p) :
    (∃! B : AtlasAction D (p ≫ a) (p ≫ z), B.Equivariant A p) ↔
      ∀ x ∈ closedPoints (pullback D.t (p ≫ a) : Scheme.{0}), (pullback.snd D.t (p ≫ a) ≫ p) x ∉ O →
        ∃ t, (I.comap (actionPullbackMap D.t a p rfl ≫ A.act)).stalk x = Ideal.span {t} := by
  have := Smooth.isReduced (p ≫ z)
  let q := pullback.snd D.t (p ≫ a)
  have d : Dense (((q ≫ p) ⁻¹ᵁ O : (pullback D.t (p ≫ a)).Opens) : Set (pullback D.t (p ≫ a) : Scheme.{0})) :=
    dp.preimage q.isOpenMap
  exact (action_iff_cartier A sat dp b).trans
    (cartier_iff_closed_generators (q ≫ p ≫ z) d (cartier_on_arrows A sat h))

end Positive.Whole.Split53
end
