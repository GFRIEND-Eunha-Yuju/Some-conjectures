import WholeConnectedCurve
import OAI.NumberTheory.Transcendence.Geo.An.SmoothUniversal

/-! # Refining a RET component inside a quotient of the original group

The second cover is chosen on the original window, not just on the first sheet.
The test on its compactification is the restriction of original monodromy.
For curves this yields a log degree obstruction. We exclude it on rational
sheets and over group-curve bases, then apply the original certificate search.
In particular a single invariant, locally quasi-finite map from the complex
atlas to a smooth projective group curve suffices with a real local lift.
The general low-degree classification remains an explicit separate premise.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.EffectiveVojta Q478.External Q478.Cover Q478.Cover.BoundaryInertia
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open scoped Classical ENat TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v i
namespace Positive.Whole.ConnectedCurve
open OrderComparison TransverseOrders PathGeneration.LocalSystem BoundaryDetection Resolved
open LogPullback CurvePeriod

section Refine
variable {O A₀ A C V Y Z : SchFT ℂ} {π₀ : A₀ ⟶ O} {π : A ⟶ O}
  {G : Type} [Group G] {o : O.ratPt} {σ : FundamentalGroup O.ratPt o →* G}
  {q₀ q : FiniteImage G}

/-- A refinement of the full quotient dominates the indicated component,
even when neither RET realization is connected. -/
theorem refine_component [ConnectedSpace O.X] [Smooth O.π]
    (real₀ : Realizes σ q₀ π₀) (real : Realizes σ q π) (le : q.map.ker ≤ q₀.map.ker)
    (v : C ⟶ A₀) [IsOpenImmersion v.hom] [IsClosedImmersion v.hom]
    [IsFinite (v ≫ π₀).hom] [Etale (v ≫ π₀).hom] (a : C.ratPt) :
    ∃ (V : SchFT ℂ) (i : V ⟶ A) (β : V ⟶ C), IrreducibleSpace V.X ∧
      IsOpenImmersion i.hom ∧ IsClosedImmersion i.hom ∧ IsFinite (i ≫ π).hom ∧
      Etale (i ≫ π).hom ∧ IsFinite β.hom ∧ Etale β.hom ∧ β ≫ v ≫ π₀ = i ≫ π := by
  obtain ⟨hfin₀,het₀,_,hp₀,⟨B₀⟩⟩ := real₀
  obtain ⟨hfin,het,hsur,hp,⟨B⟩⟩ := real
  obtain ⟨x,hx⟩ := (π.ratPt_mem_range ((v ≫ π₀).pt a)).mpr (hsur.surj _)
  obtain ⟨V,i,hir,hi,hcl,hfi,he,mem⟩ := SheetModel.component (π := π) x.val.support
  obtain ⟨y,hy⟩ := (i.ratPt_mem_range x).mpr mem
  have := ret_ratPt_connected V
  have := ret_ratPt_locallyPathConnected V
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := V.ratPt)
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := O.ratPt)
  let f : C(V.ratPt,O.ratPt) := ⟨(i ≫ π).pt,(i ≫ π).continuous_pt _⟩
  let u : π₀.pt ⁻¹' {f y} := ⟨v.pt a, by
    change π₀.pt (v.pt a) = π.pt (i.pt y)
    rw [hy,hx]; rfl⟩
  have fixed (γ : FundamentalGroup V.ratPt y) :
      hp₀.monodromy (FundamentalGroup.map f y γ).toPath u = u := by
    let p := PathConnectedSpace.somePath o (f y)
    obtain ⟨z,hz⟩ := (B₀.along p).surjective u
    change hp₀.monodromyPerm (f y) (FundamentalGroup.map f y γ) u = u
    rw [← hz,B₀.along_follow]
    have eq : q₀.map (σ ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
        (FundamentalGroup.map f y γ))) = 1 := by
      obtain ⟨δ,rfl⟩ : ∃ δ : Path y y, FundamentalGroup.fromPath (.mk δ) = γ :=
        Quotient.exists_rep γ.toPath
      exact le (show σ _ ∈ q.map.ker from quotient_of_closed_path B (z := i.pt y) p
        (δ.map (i.continuous_pt _)))
    rw [eq,one_mul]
  obtain ⟨F,hF,hf⟩ := (fixed_iff_based_lift hp₀ f u).mp fixed
  obtain ⟨g,hg,hpt⟩ := ret_full (i ≫ π) π₀ _ F.continuous (fun z ↦ (hf z).symm)
  have sub : Set.range g.hom ⊆ Set.range v.hom := by
    have hc : IsClopen (g.hom ⁻¹' Set.range v.hom) :=
      ⟨(v.hom.isClosedEmbedding.isClosed_range).preimage g.hom.continuous,
       (v.hom.isOpenEmbedding.isOpen_range).preimage g.hom.continuous⟩
    have hgy : g.pt y = v.pt a := (hpt y).trans hF
    have mem : y.val.support ∈ g.hom ⁻¹' Set.range v.hom :=
      ⟨a.val.support,congrArg (fun t : A₀.ratPt ↦ t.val.support) hgy.symm⟩
    rintro _ ⟨z,rfl⟩
    exact show z ∈ g.hom ⁻¹' Set.range v.hom by rw [hc.eq_univ ⟨_,mem⟩]; trivial
  let β : V ⟶ C := ⟨IsOpenImmersion.lift v.hom g.hom sub,by
    rw [← v.over,← Category.assoc,IsOpenImmersion.lift_fac,g.over]⟩
  have e : β ≫ v ≫ π₀ = i ≫ π := by
    rw [← Category.assoc,show β ≫ v = g from SFT.Hom.ext (IsOpenImmersion.lift_fac ..),hg]
  have ef : β.hom ≫ (v ≫ π₀).hom = (i ≫ π).hom := congrArg SFT.Hom.hom e
  have : IsFinite (β.hom ≫ (v ≫ π₀).hom) := ef.symm ▸ hfi
  have : Etale (β.hom ≫ (v ≫ π₀).hom) := ef.symm ▸ he
  exact ⟨V,i,β,hir,hi,hcl,hfi,he,IsFinite.of_comp β.hom (v ≫ π₀).hom,
    Etale.of_comp β.hom (v ≫ π₀).hom,e⟩

/-- Kill the projected disc with the quotient on `O`. Its realization need
not be the regular realization of the restricted system on `C`. -/
theorem restricted_reduced [ConnectedSpace C.X] (real : Realizes σ q π)
    (ρ : C ⟶ O) (a : C.ratPt) (p : Path o (ρ.pt a)) (i : V ⟶ A) (β : V ⟶ C)
    (eq : β ≫ ρ = i ≫ π) {w : C ⟶ Y} [IsOpenImmersion w.hom] {w' : V ⟶ Z} {μ : Z ⟶ Y}
    (sq : IsPullback β.hom w'.hom w.hom μ.hom) (c : Arc μ (Set.range w.hom)ᶜ) :
    ArcTrivial w (q.map.comp (restrictRep σ ⟨ρ.pt,ρ.continuous_pt _⟩ (a := a) p)) c := by
  obtain ⟨_,_,_,hp,⟨B⟩⟩ := real
  have : IsOpenImmersion w'.hom := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq
    inferInstance
  have hc : w' ≫ μ = β ≫ w := SFT.Hom.ext sq.w.symm
  obtain ⟨R,L,hR,hl,hL⟩ := c.punctured_lift w' (complement_of_square sq)
  obtain ⟨s,hs,hsR⟩ := exists_between hR
  have := ret_ratPt_connected C
  have := ret_ratPt_locallyPathConnected C
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := C.ratPt)
  let r := PathConnectedSpace.somePath a (β.pt (L s))
  let f : C(C.ratPt,O.ratPt) := ⟨ρ.pt,ρ.continuous_pt _⟩
  have kill (z : V.ratPt) (u : Path z z) (t : Path o ((β ≫ ρ).pt z)) :
      (q.map.comp σ) ((FundamentalGroup.fundamentalGroupMulEquivOfPath t).symm
        (FundamentalGroup.fromPath (.mk (u.map ((β ≫ ρ).continuous_pt _))))) = 1 := by
    revert t
    rw [eq]
    exact fun t ↦ quotient_of_closed_path B (z := i.pt z) t (u.map (i.continuous_pt _))
  refine ⟨R,β.pt ∘ L,s,(β.continuous_pt _).comp_continuousOn hl,hs,hsR,r,?_,?_⟩
  · intro z hz
    change ((β ≫ w).pt (L z)).val = _
    rw [← hc]
    exact congrArg μ.hom.pt (hL z hz)
  · change Disc.monodromy (restrictRep (q.map.comp σ) f (a := a) p)
      ((β.continuous_pt _).comp_continuousOn hl) hs hsR r = 1
    rw [Disc.monodromy_restrict,Disc.monodromy_eq_one_iff]
    exact kill (L s) (transverseCircle hl hs hsR) (p.trans (r.map f.continuous))

/-- On a curve, *any* contact order of a trivial arc forces finite order
of the corresponding primitive meridian. We do not compose transverse arcs
with a possibly ramified morphism and claim they remain transverse. -/
theorem finite_meridian [ConnectedSpace C.X] {w : C ⟶ Y} [IsOpenImmersion w.hom]
    {μ : Z ⟶ Y} {n : ℕ} {I : Fin n → Y.X.IdealSheafData} (hs : Y.π.SNC I)
    (he : ∀ y, y ∈ (Set.range w.hom)ᶜ ↔ ∃ i, y ∈ (I i).support)
    (hd : topologicalKrullDim Y.X = 1) {a : C.ratPt} (τ : FundamentalGroup C.ratPt a →* G)
    (c : Arc μ (Set.range w.hom)ᶜ) (ht : ArcTrivial w τ c) (i : Fin n)
    (hi : c.center ∈ (I i).support) :
    ∃ (d : Fin 1 ≃ Scheme.Hom.active c.center I) (T : C(Fin 1 → Circle,C.ratPt))
      (r : Path a (T 1)), (d 0).val = i ∧ IsNormalTorus w I (arcCentre c) (fun k ↦ (d k).val) T ∧
      IsOfFinOrder (τ (basedAxes T r 0)) := by
  have hc := (Scheme.coheight_le_dim c.center).trans hd.le
  have hh := (hs.card_active_le c.center).trans (WithBot.coe_le_coe.mp hc)
  have : Subsingleton (Scheme.Hom.active c.center I) :=
    Finite.card_le_one_iff_subsingleton.mp (by exact_mod_cast hh)
  let d : Fin 1 ≃ Scheme.Hom.active c.center I :=
    ⟨fun _ ↦ ⟨i,hi⟩,fun _ ↦ 0,fun _ ↦ Subsingleton.elim ..,fun _ ↦ Subsingleton.elim ..⟩
  let F := normalSlice hs he c d
  let v := PathGeneration.LocalSystem.inner 1 F.pos
  let T := normalTorus F.cont v.property
  have := ret_ratPt_connected C
  have := ret_ratPt_locallyPathConnected C
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := C.ratPt)
  let r := PathConnectedSpace.somePath a (T 1)
  refine ⟨d,T,r,rfl,⟨F.χ,F.R,F.cont,v,v.property,normalSlice_germ hs he c d,rfl⟩,?_⟩
  have hword := (clean_iff_slice_word hs he F v.property r).mp (ht.clean hs he)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨analyticOrderNatAt (F.φ 0) 0,?_,?_⟩
  · apply Nat.pos_of_ne_zero
    rw [← (Nat.cast_ne_zero (R := ℕ∞)),Nat.cast_analyticOrderNatAt (F.finite_orders hs he 0)]
    exact (F.analytic 0).analyticOrderAt_ne_zero.mpr (F.zero 0)
  · simpa [word,List.ofFn_succ,T] using hword
end Refine

section SheetCurve
variable {O Y A : SchFT ℂ} {π : A ⟶ O} {j : O ⟶ Y} {m : ℕ}
    {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop}
    (B : SheetModel π j test m)

/-- Each irreducible boundary branch of the smooth compactified curve
is supported at only one scheme point. -/
theorem branch_point (hz : topologicalKrullDim B.Z.X = 1)
    (i : Fin B.boundary.n) {x : B.Z.X} (hx : x ∈ (B.boundary.J i).support) :
    x = (B.boundary.irred i).genericPoint := by
  have := B.integral
  let D := B.boundary
  obtain ⟨y,hy⟩ := exists_off_snc B.snc
  have hg := (D.irred i).isGenericPoint_genericPoint (D.J i).support.isClosed
  have hm : IsMin (D.irred i).genericPoint := by
    refine ((curve_order B.Z.X).mp hz.le _).resolve_right fun h ↦ ?_
    have h' := h (Scheme.le_iff_specializes.mpr (genericPoint_specializes _))
    have hy' := (Scheme.le_iff_specializes.mp h').trans (genericPoint_specializes y)
    exact hy ((D.support y).mpr ⟨i,hy'.mem_closed (D.J i).support.isClosed hg.mem⟩)
  have hx' := Scheme.le_iff_specializes.mpr (hg.specializes hx)
  exact ((Scheme.le_iff_specializes.mp (hm hx')).antisymm (hg.specializes hx)).eq

/-- Subsets on the sheet itself, not necessarily inverse images. -/
theorem residual_snc (hz : topologicalKrullDim B.Z.X = 1)
    {E : Set B.Z.X} (he : E ⊆ (Set.range B.w.hom)ᶜ) : SNC B.Z.π E := by
  have := B.inc
  rw [← complement_of_square B.square] at he
  let s := {i : Fin B.boundary.n | (B.boundary.irred i).genericPoint ∈ E}
  have eq : locus B.boundary.J (Function.Embedding.subtype s) = E := by
    ext x
    constructor
    · rintro ⟨i,hi⟩
      rw [branch_point B hz i.val hi]
      exact i.property
    · intro hx
      obtain ⟨i,hi⟩ := (B.boundary.support _).mp (he hx)
      exact ⟨⟨i,show (B.boundary.irred i).genericPoint ∈ E by rwa [← branch_point B hz i hi]⟩,hi⟩
  rw [← eq,← B.μ.over]
  exact snc B.boundary.hs _

/-- If no test through a point of `E` passes, the entire inverse image
is selected. The test in the application is the *actual* restricted system. -/
theorem full_inverse (hz : topologicalKrullDim B.Z.X = 1)
    {E : Set Y.X} (he : E ⊆ (Set.range j.hom)ᶜ)
    (avoid : ∀ c : Arc B.μ (Set.range j.hom)ᶜ, test c → c.center ∉ E) :
    B.μ.hom ⁻¹' E ⊆ B.boundary.divisor := by
  intro x hx
  obtain ⟨i,hi⟩ := (B.boundary.support x).mp (he hx)
  obtain ⟨c,hc⟩ := B.boundary.realized i
  have ex : (c.p 0).support = x := (branch_point B hz i hc.1).trans (branch_point B hz i hi).symm
  refine ⟨⟨i,(B.boundary.active i).mpr ⟨c,hc,fun h ↦ avoid c h ?_⟩⟩,hi⟩
  change B.μ.hom (c.p 0).support ∈ E
  rw [ex]; exact hx
end SheetCurve

section RetCurve
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
attribute [local instance] WindowCompletion.sm WindowCompletion.proj WindowCompletion.inc
  WindowCompletion.integral SheetModel.integral SheetModel.proj SheetModel.smooth
  FinitePatch.irr FinitePatch.sm
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel l)

attribute [local instance] SheetModel.inc SheetModel.irr SheetModel.op SheetModel.cl
  SheetModel.fin SheetModel.et SelectedFrame.Restriction.top

/-- The completion can be specified *before* choosing the first cover. -/
theorem section_model_over (F : SelectedFrame G H L f P) (W : WindowCompletion P.O) (l : ℕ) :
    ∃ X : F.SectionModel l, X.W = W := by
  obtain ⟨r⟩ := F.has_restriction
  obtain ⟨D₀,hD⟩ := IsProjective.exists_isAmple W.T.π
  obtain ⟨R⟩ := r.exists_twisted W hD.big l
  obtain ⟨ι,hι,g,hg⟩ := R.B.proj.embedding
  let _ := Fintype.ofFinite ι
  let X : F.SectionModel l := ⟨r,W,D₀,R,⟨ι,_,(Fintype.equivFin ι).symm,g,hg⟩⟩
  exact ⟨X,rfl⟩

local notation "ρ₁" => (X.T.B.v ≫ X.T.π)
local notation "w₁" => X.T.B.w

/-- A trivial test after the second cover cannot meet a selected point
of the first compactification. Compare an actual primitive circle on
that component with the possibly multiple circle of the new arc. -/
theorem avoids_active (hd : topologicalKrullDim P.O.X = 1)
    (a : X.T.B.C.ratPt) (p : Path X.r.o ((ρ₁).pt a))
    {Z : SchFT ℂ} {μ : Z ⟶ X.T.B.Z} (c : Arc μ (Set.range (w₁).hom)ᶜ)
    (ht : ArcTrivial w₁ (restrictRep X.r.monodromy ⟨(ρ₁).pt,(ρ₁).continuous_pt _⟩ (a := a) p) c) :
    c.center ∉ X.T.B.boundary.divisor := by
  rintro ⟨i,hi⟩
  let B := X.T.B
  have hs : B.Z.π.SNC B.boundary.J := by rw [← B.μ.over]; exact B.boundary.hs
  have he : ∀ y, y ∈ (Set.range B.w.hom)ᶜ ↔ ∃ j, y ∈ (B.boundary.J j).support := by
    rw [← complement_of_square B.square]; exact B.boundary.support
  let f₁ : C(B.C.ratPt,P.O.ratPt) := ⟨(ρ₁).pt,(ρ₁).continuous_pt _⟩
  let τ := restrictRep X.r.monodromy f₁ (a := a) p
  obtain ⟨d,T,r,eq,hT,hfin⟩ := finite_meridian hs he (X.curve_geometry hd).1 τ c ht i.val hi
  obtain ⟨b,hb⟩ := B.boundary.realized (d 0).val
  have act : (b.p 0).support ∈ B.boundary.divisor :=
    ⟨⟨(d 0).val,eq.symm ▸ i.property⟩,hb.1⟩
  apply (X.active_iff_infinite hd b).mp act
  obtain ⟨R,l,hR,hl,hp⟩ := b.punctured_lift B.w (complement_of_square B.square)
  obtain ⟨s,hs₀,hsR⟩ := exists_between hR
  have tr := SheetTest.axis_to_single_lift B.boundary (complement_of_square B.square)
    (y := arcCentre c) d hT 0 hb hl hp hs₀ hsR
  have := ret_ratPt_connected B.C
  have := ret_ratPt_locallyPathConnected B.C
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := B.C.ratPt)
  let t := PathConnectedSpace.somePath a (l s)
  have hmono : Finite (Disc.monodromy τ hl hs₀ hsR t).range :=
    (Disc.finite_iff_circle τ hl hs₀ hsR t).mpr ((τ.map_isConj (tr.isConj r t)).isOfFinOrder hfin)
  unfold τ at hmono
  rw [Disc.monodromy_restrict] at hmono
  refine ⟨R,f₁ ∘ l,s,f₁.continuous.comp_continuousOn hl,hs₀,hsR,p.trans (t.map f₁.continuous),?_,hmono⟩
  intro z hz
  change ((ρ₁ ≫ X.W.j).pt (l z)).val = _
  rw [show ρ₁ ≫ X.W.j = B.w ≫ B.μ from SFT.Hom.ext B.square.w]
  exact congrArg B.μ.hom.pt (hp z hz)

open HypothesisCut
/-- For **any** depth, on a refinement of the original group, the entire
inverse image of the selected locus of the first curve is selected. The
cover of the new model is linked to an open of the actual realization. -/
theorem second_sheet (hd : topologicalKrullDim P.O.X = 1) (m : ℕ) :
    ∃ (q : FiniteImage (F.C.loopGroup X.r.b)) (A : SchFT ℂ) (π : A ⟶ P.O)
      (V : SchFT ℂ) (i : V ⟶ A) (β : V ⟶ X.T.B.C) (a : X.T.B.C.ratPt)
      (p : Path X.r.o ((ρ₁).pt a)) (D : SheetModel β w₁
        (ArcTrivial w₁ (restrictRep X.r.monodromy ⟨(ρ₁).pt,(ρ₁).continuous_pt _⟩ (a := a) p)) m),
      q.map.ker ≤ X.T.q.map.ker ∧ Realizes X.r.monodromy q π ∧ IsOpenImmersion i.hom ∧
      β ≫ ρ₁ = i ≫ π ∧ topologicalKrullDim D.Z.X = 1 ∧
      D.μ.hom ⁻¹' X.T.B.boundary.divisor ⊆ D.boundary.divisor := by
  let B := X.T.B
  have hs : B.Z.π.SNC B.boundary.J := by rw [← B.μ.over]; exact B.boundary.hs
  have he : ∀ y, y ∈ (Set.range B.w.hom)ᶜ ↔ ∃ j, y ∈ (B.boundary.J j).support := by
    rw [← complement_of_square B.square]; exact B.boundary.support
  have := ret_ratPt_connected B.C
  have := ret_ratPt_connected P.O
  have := ret_ratPt_locallyPathConnected P.O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := P.O.ratPt)
  let a : B.C.ratPt := Classical.arbitrary _
  let p := PathConnectedSpace.somePath X.r.o ((ρ₁).pt a)
  let τ := restrictRep X.r.monodromy ⟨(ρ₁).pt,(ρ₁).continuous_pt _⟩ (a := a) p
  obtain ⟨q,le,inertia,free⟩ := reduce_box_refining _ X.r.fg (matrices hs he τ) m
    (matrices_finite hs he τ m) X.T.q
  obtain ⟨A,π,real⟩ := realization X.r.monodromy q
  obtain ⟨V,i,β,hir,hi,_,_,_,hf,het,eq⟩ := refine_component X.T.real real le B.v a
  obtain ⟨Z,w,μ,_,hw,dense,integral,sm,proj,rel,sq,_,hsnc,dim,point⟩ := covering_pair β B.w
  have low (c : Arc μ (Set.range B.w.hom)ᶜ) (t : ℕ) (ho : analyticOrderAt c.trace 0 = (t : ℕ∞))
      (ht : t < m) : ArcTrivial B.w τ c := by
    have short := RegularLift.shortAt_of_avoids hs he (avoidsLightPowers_of_inertia inertia).light c
    exact RegularLift.trivial_of_short hs he free short
      (restricted_reduced real ρ₁ a p i β eq sq c) ho ht
  obtain ⟨E,ram⟩ := split_of_low (μ := μ) (m := m) (residual_snc B (X.curve_geometry hd).1
    (Set.Subset.refl _)).nc hsnc (ArcTrivial B.w τ) low
  let D : SheetModel β B.w (ArcTrivial B.w τ) m :=
    ⟨V,𝟙 V,Z,w,μ,hir,by rw [SFT.id_hom]; infer_instance,by rw [SFT.id_hom]; infer_instance,
      by rw [Category.id_comp]; exact hf,by rw [Category.id_comp]; exact het,
      hw,dense,integral,sm,proj,rel,by rw [Category.id_comp]; exact sq,hsnc,point,E,ram⟩
  have hz : topologicalKrullDim D.Z.X = 1 := dim.trans (X.curve_geometry hd).1
  exact ⟨q,A,π,V,i,β,a,p,D,le,real,hi,eq,hz,full_inverse D hz X.active_subset
    (fun c hc ↦ avoids_active X hd a p c hc)⟩

/-- Failure forces nonpositive *log* degree on the first sheet, without
any control of its finite-image centres. Use depth `#active + 2` on the
second sheet; the old depth `l` can even be zero. -/
theorem log_bound_of_no_target (hd : topologicalKrullDim P.O.X = 1)
    (bad : ¬ QuotientTarget X.r) :
    degree (canonical X.T.B.Z.π) + (X.T.B.boundary.divisor.ncard : ℤ) ≤ 0 := by
  let S := X.T.B.boundary.divisor
  let n := S.ncard
  change degree (canonical X.T.B.Z.π) + (n : ℤ) ≤ 0
  have base := (nonpositive_of_no_target X hd bad).2
  by_contra! pos
  have hn : 0 < n := by omega
  obtain ⟨dy,fin⟩ := X.curve_geometry hd
  have fS : S.Finite := fin.subset X.active_subset
  have sS : SNC X.T.B.Z.π S := residual_snc X.T.B dy X.active_subset
  obtain ⟨q,A,π,V,i,β,a,p,D,_,real,hi,_,dz,full⟩ := second_sheet X hd (n + 2)
  have nonpos : degree (canonical D.Z.π) ≤ 0 := by
    refine le_of_not_gt fun hp ↦ bad (quotient_of_sheet ?_)
    have hop : IsOpenImmersion (D.v ≫ i).hom := inferInstanceAs (IsOpenImmersion (D.v.hom ≫ i.hom))
    exact ⟨q,A,π,real,D.C,D.Z,D.irr,D.smooth,D.integral,D.proj,D.v ≫ i,D.w,hop,D.inc,D.dense,
      big_of_degree D.Z.π dz hp⟩
  have := D.rel
  have := IsProjective.isProper D.μ.hom
  have := dominant_of_etale_point D.point
  have fD : D.boundary.divisor.Finite := by
    refine Set.Finite.subset ?_ D.boundary.subset
    rw [complement_of_square D.square]
    have := QuasiCompact.compactSpace_of_compactSpace D.Z.π
    have := LocallyOfFiniteType.isLocallyNoetherian D.Z.π
    exact Modification.finite_complement dz.le D.w.hom.isOpenEmbedding.isOpen_range D.dense
  have hD : 0 < D.boundary.divisor.ncard := by
    obtain ⟨y,hy⟩ := (Set.ncard_pos fS).mp hn
    obtain ⟨x,hx⟩ := D.μ.hom.isClosedMap.isClosed_range.closure_subset (D.μ.hom.denseRange y)
    exact (Set.ncard_pos fD).mpr ⟨x,full (show D.μ.hom x ∈ S by rwa [hx])⟩
  have h : 0 ≤ degree (canonical X.T.B.Z.π * logCanonical X.T.B.Z.π S ^ n) := by
    rw [degree_mul X.T.B.Z.π dy,Higgs.curve_degree_pow X.T.B.Z.π dy,logCanonical,
      degree_mul X.T.B.Z.π dy,boundary_degree X.T.B.Z.π dy sS fS]
    change 0 ≤ degree (canonical X.T.B.Z.π) + (n : ℤ) * (degree (canonical X.T.B.Z.π) + (n : ℤ))
    have h1 : (1 : ℤ) ≤ degree (canonical X.T.B.Z.π) + (n : ℤ) := by omega
    have hm := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg n)
    linarith only [pos,hm]
  have hw := pull_nonnegative D.Z.π dz (β := X.T.B.Z.π) dy D.μ.hom h
  rw [map_mul,map_pow,degree_mul D.Z.π dz,Higgs.curve_degree_pow D.Z.π dz] at hw
  have hl := (D.curve_ramification (residual_snc X.T.B dy (Set.Subset.refl _)).nc dz).trans nonpos
  rw [show n + 2 - 1 = n + 1 by omega,Nat.cast_add,Nat.cast_one] at hl
  have hr := (partial_log_cost D dz X.active_subset sS).trans (add_le_of_nonpos_left nonpos)
  have hh := mul_le_mul_of_nonneg_left (hr.trans (Int.ofNat_le.mpr (Set.ncard_le_ncard full fD)))
    (Int.natCast_nonneg n)
  linarith only [hw,hl,hh,Int.natCast_pos.mpr hD]

variable {u₀ : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (hc : PureFrameGrading.Compatible u₀ G F.A F.q)
include hc in
/-- Rationality of the *first RET compactification* suffices. No condition
on the base curve, retained fibres, exceptional centres or depth. -/
theorem target_of_rational_sheet (hd : topologicalKrullDim P.O.X = 1)
    (e : X.T.B.Z ≅ projectiveLine) : QuotientTarget X.r := by
  by_contra bad
  have h := log_bound_of_no_target X hd bad
  rw [RationalLine.canonical_degree e (X.curve_geometry hd).1] at h
  have := X.rational_active hc hd e
  omega

/-- Nor is any information required on the *base* canonical degree if
the first sheet has nonnegative degree and one infinite local image. -/
theorem target_of_infinite_arc (hd : topologicalKrullDim P.O.X = 1)
    (hk : 0 ≤ degree (canonical X.T.B.Z.π))
    (c : Arc X.T.B.μ (Set.range X.W.j.hom)ᶜ) (inf : ¬ ArcFinite X.W.j X.r.monodromy c) :
    QuotientTarget X.r := by
  by_contra bad
  have h := log_bound_of_no_target X hd bad
  have ht := (Set.ncard_pos ((X.curve_geometry hd).2.subset X.active_subset)).mpr
    ⟨_,(X.active_iff_infinite hd c).mpr inf⟩
  omega

/-- A condition on pointed complex curves only. The parametrization need
not be a covering, immersive, or even nonconstant at every point. -/
def EntireThrough (Y : SchFT ℂ) (x : Y.ratPt) : Prop :=
  ∃ p : ℂ → Y.ratPt, (∀ z, HolAt p z) ∧ x ∈ Set.range p ∧ ∃ i j, p i ≠ p j

/-- Only the low-degree consequences of classification are used. This is
not a theorem of classification or an assumption on the period map. -/
def LowShapes (Y : SchFT ℂ) : Prop :=
  (degree (canonical Y.π) < 0 → Nonempty (Y ≅ projectiveLine)) ∧
  (degree (canonical Y.π) = 0 → ∀ x : Y.ratPt, EntireThrough Y x)

theorem lowShapes_of_rational {Y : SchFT ℂ} [AlgebraicGeometry.IsIntegral Y.X]
    [IsProjective Y.π] [Smooth Y.π] (hd : topologicalKrullDim Y.X = 1)
    (e : Y ≅ projectiveLine) : LowShapes Y := by
  refine ⟨fun _ ↦ ⟨e⟩,fun hz ↦ ?_⟩
  rw [RationalLine.canonical_degree e hd] at hz
  norm_num at hz

include hc in
/-- Two precise residual cases. In the degree-zero case *all* the active
points disappear, and the obstructed point lies on the actual open sheet. -/
theorem no_target_low_obstruction (hd : topologicalKrullDim P.O.X = 1)
    (bad : ¬ QuotientTarget X.r) :
    (degree (canonical X.T.B.Z.π) < 0 ∧ ¬ Nonempty (X.T.B.Z ≅ projectiveLine)) ∨
    (degree (canonical X.T.B.Z.π) = 0 ∧ X.T.B.boundary.divisor = ∅ ∧
      ∃ x : X.T.B.C.ratPt, ¬ EntireThrough X.T.B.Z (X.T.B.w.pt x)) := by
  have h := log_bound_of_no_target X hd bad
  by_cases neg : degree (canonical X.T.B.Z.π) < 0
  · exact Or.inl ⟨neg,fun ⟨e⟩ ↦ bad (target_of_rational_sheet X hc hd e)⟩
  have he : X.T.B.boundary.divisor = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro y hy
    have hp := (Set.ncard_pos ((X.curve_geometry hd).2.subset X.active_subset)).mpr ⟨y,hy⟩
    omega
  obtain ⟨x,rigid⟩ := X.active_entire hc hd
  refine Or.inr ⟨by omega,he,x,?_⟩
  rintro ⟨p,hp,hit,i,j,ne⟩
  exact ne (rigid p hp hit (fun z ↦ by rw [he]; simp) i j)

include hc in
theorem target_of_low_shapes (hd : topologicalKrullDim P.O.X = 1)
    (shape : LowShapes X.T.B.Z) : QuotientTarget X.r := by
  by_contra bad
  rcases no_target_low_obstruction X hc hd bad with ⟨hn,fail⟩ | ⟨hz,_,x,fail⟩
  · exact fail (shape.1 hn)
  · exact fail (shape.2 hz _)
end RetCurve

/-! ## A holomorphic group law suffices in degree zero -/
section Addition
open Filter Set Topology Metric

/-- Integrate the invariant differential in a single coordinate. The local
law is only used via its two unit germs and compatibility with doubling. -/
private theorem local_logarithm (m : ℂ × ℂ → ℂ) (hm : HolAt m (0,0))
    (h₁ : ∀ᶠ z in 𝓝 (0 : ℂ), m (z,0) = z) (h₂ : ∀ᶠ z in 𝓝 (0 : ℂ), m (0,z) = z)
    (d : ℂ → ℂ) (hd : ∀ z, d z = m (z,z))
    (hadd : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ᶠ t in 𝓝 (0 : ℂ), d (m (z,t)) = m (d z,d t)) :
    ∃ f : ℂ → ℂ, HolIsoAt f 0 ∧ f 0 = 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), f (d z) = 2 * f z := by
  have d0 : d 0 = 0 := (hd 0).trans h₁.self_of_nhds
  have hdhol : HolAt d 0 := (hm.comp (f := fun z : ℂ ↦ (z,z)) (regAt_id.prodMk regAt_id)).congr
    (Eventually.of_forall fun z ↦ (hd z).symm)
  let a (z : ℂ) := fderiv ℂ m (z,0) (0,1)
  have a0 : a 0 = 1 := by
    have h := hm.analyticAt.differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).prodMk (hasDerivAt_id' _))
    exact h.unique ((hasDerivAt_id' _).congr_of_eventuallyEq h₂)
  have d2 : HasDerivAt d 2 0 := by
    have h := hm.analyticAt.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun t : ℂ ↦ (t,(0 : ℂ))) (0 : ℂ)
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ)))
    have h10 : fderiv ℂ m (0,0) (1,0) = 1 := h.unique ((hasDerivAt_id' _).congr_of_eventuallyEq h₁)
    have he : fderiv ℂ m (0,0) (1,1) = 2 := by
      rw [show ((1,1) : ℂ × ℂ) = (1,0) + (0,1) by simp,map_add,h10,show fderiv ℂ m (0,0) (0,1) = 1 from a0]
      norm_num
    rw [← he]
    exact (hm.analyticAt.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun z : ℂ ↦ (z,z)) (0 : ℂ)
      ((hasDerivAt_id' _).prodMk (hasDerivAt_id' _))).congr_of_eventuallyEq (Eventually.of_forall hd)
  have ha : AnalyticAt ℂ a 0 := by
    let ev := ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)
    exact (ev.analyticAt _).comp (hm.analyticAt.fderiv.comp (f := fun z : ℂ ↦ (z,(0 : ℂ)))
      (show HolAt (fun z : ℂ ↦ (z,(0 : ℂ))) 0 from regAt_id.prodMk regAt_const).analyticAt)
  have da : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t ↦ m (z,t)) (a z) 0 := by
    have hc : ContinuousAt (fun z : ℂ ↦ (z,(0 : ℂ))) 0 := by fun_prop
    filter_upwards [hc.tendsto.eventually hm.eventually] with z hz
    exact hz.analyticAt.differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      ((hasDerivAt_const (0 : ℂ) z).prodMk (hasDerivAt_id' _))
  have td : Tendsto d (𝓝 0) (𝓝 0) := by simpa only [d0] using hdhol.continuousAt.tendsto
  have tr : ∀ᶠ z in 𝓝 (0 : ℂ), deriv d z * a z = a (d z) * 2 := by
    filter_upwards [hadd,h₁,da,td.eventually da,hdhol.eventually] with z hz uz az ad dz
    have h : HasDerivAt d (deriv d z) (m (z,0)) := by rw [uz]; exact dz.analyticAt.differentiableAt.hasDerivAt
    have k : HasDerivAt (fun t ↦ m (d z,t)) (a (d z)) (d 0) := by rw [d0]; exact ad
    exact (h.comp (0 : ℂ) (h := fun t ↦ m (z,t)) az).unique ((k.comp (0 : ℂ) d2).congr_of_eventuallyEq hz)
  have nz := ha.continuousAt.eventually_ne (show a 0 ≠ 0 by rw [a0]; simp)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (ha.inv (show a 0 ≠ 0 by rw [a0]; simp)).eventually_analyticAt
  have di : DifferentiableOn ℂ (fun z ↦ (a z)⁻¹) (ball 0 r) := fun z hz ↦
    (show AnalyticAt ℂ (fun z ↦ (a z)⁻¹) z from sub hz).differentiableAt.differentiableWithinAt
  obtain ⟨f,f0,df⟩ := di.isExactOn_ball.with_val_at 0 0
  have ef : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (a z)⁻¹ z := (eventually_mem_set.mpr (ball_mem_nhds _ hr)).mono df
  have h0 := ef.self_of_nhds
  rw [a0,inv_one] at h0
  have hf : HolIsoAt f 0 := by
    refine HolIsoAt.of_fderiv_bijective (holAt_of_analyticAt (DifferentiableOn.analyticAt
      (fun z hz ↦ (df z hz).differentiableAt.differentiableWithinAt) (ball_mem_nhds _ hr))) ?_
    rw [h0.hasFDerivAt.fderiv]
    simp [Function.Bijective,Function.Injective,Function.Surjective]
  let g := fun z ↦ f (d z) - 2 * f z
  have dg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g 0 z := by
    filter_upwards [tr,nz,td.eventually nz,ef,td.eventually ef,hdhol.eventually] with z h nz nd u v dz
    have e : (a (d z))⁻¹ * deriv d z - 2 * (a z)⁻¹ = 0 := by
      field_simp
      linear_combination h
    rw [← e]
    exact (v.comp z dz.analyticAt.differentiableAt.hasDerivAt).sub (u.const_mul 2)
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp dg
  have der (z) (hz : z ∈ ball (0 : ℂ) s) : HasDerivAt g 0 z := sub hz
  refine ⟨f,hf,f0,?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hs] with z hz
  have e := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) s).isPreconnected
    (f := g) (fun w hw ↦ (der w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (der w hw).deriv) hz (mem_ball_self hs)
  simpa [g,d0,f0,sub_eq_zero] using e

/-- A dyadic germ extends globally by iterating the *actual* endomorphism.
No global exponential, uniformizing lattice or surjectivity is needed. -/
private theorem extend_dyadic {Y : SchFT ℂ} (p : ℂ → Y.ratPt) (hp : HolAt p 0)
    (D : Y.ratPt → Y.ratPt) (hD : ∀ y, HolAt D y)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), D (p (z/2)) = p z) :
    ∃ P : ℂ → Y.ratPt, (∀ z, HolAt P z) ∧ P =ᶠ[𝓝 0] p := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (h.and hp.eventually)
  let a (n : ℕ) (z : ℂ) := z / (2 : ℂ) ^ n
  let q (n : ℕ) (z : ℂ) := D^[n] (p (a n z))
  have an (n z) : ‖a n z‖ = ‖z‖ / 2 ^ n := by simp [a]
  have reach (z : ℂ) : ∃ n, a n z ∈ ball (0 : ℂ) r := by
    have t := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℝ) by norm_num)).const_div_atTop ‖z‖
    obtain ⟨n,hn⟩ := (t.eventually_lt_const hr).exists
    exact ⟨n,by rw [mem_ball,dist_zero_right,an]; exact hn⟩
  have stable (z : ℂ) (n : ℕ) (hz : a n z ∈ ball (0 : ℂ) r) (m : ℕ) (hm : n ≤ m) :
      a m z ∈ ball (0 : ℂ) r ∧ q m z = q n z := by
    induction m,hm using Nat.le_induction with
    | base => exact ⟨hz,rfl⟩
    | succ m _ ih =>
      have eq : a (m+1) z = a m z / 2 := by simp [a,pow_succ]; ring
      constructor
      · have h0 := ih.1
        rw [mem_ball,dist_zero_right] at h0 ⊢
        rw [eq,norm_div,Complex.norm_ofNat]
        linarith
      · unfold q
        rw [eq,Function.iterate_succ_apply,(hsub ih.1).1]
        exact ih.2
  choose n hn using reach
  let P z := q (n z) z
  have agree (m z) (hz : a m z ∈ ball (0 : ℂ) r) : P z = q m z := by
    rcases le_total (n z) m with h | h
    · exact (stable z _ (hn z) m h).2.symm
    · exact (stable z m hz _ h).2
  refine ⟨P,?_,?_⟩
  · intro z
    have ht : HolAt (a (n z)) z := holAt_of_analyticAt (by unfold a; fun_prop)
    have iter (m : ℕ) (y) : HolAt D^[m] y := by
      induction m with
      | zero => exact regAt_id
      | succ m ih => rw [Function.iterate_succ']; exact (hD _).comp ih
    refine ((iter (n z) _).comp ((hsub (hn z)).2.comp ht)).congr ?_
    filter_upwards [ht.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (hn z))] with w hw
    exact (agree (n z) w hw).symm
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
    simpa [q,a] using agree 0 z (by simpa [a] using hz)

private theorem pointed_coordinate {Y : SchFT ℂ} [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π]
    (dim : topologicalKrullDim Y.X = 1) (x : Y.ratPt) :
    ∃ t : Y.ratPt → ℂ, HolIsoAt t x ∧ t x = 0 := by
  have ed : Y.π.rdim x.val.support = 1 := by
    exact_mod_cast (Y.π.rdim_eq_dim x.val.support).trans dim
  have h : HasDim x 1 := ed ▸ Y.π.hasDim_an x
  obtain ⟨c,hc⟩ := h
  let a := c x 0
  let v := fun z : Cn 1 ↦ z 0 - a
  let w := fun z : ℂ ↦ fun _ : Fin 1 ↦ z + a
  have hv : HolIsoAt v (c x) := by
    refine ⟨(regAt_apply 0).sub regAt_const,w,regAt_pi.mpr (fun _ ↦ regAt_id.add regAt_const),?_,?_⟩
    · filter_upwards with z
      funext i
      rw [Subsingleton.elim i 0]
      simp [w,v]
    · filter_upwards with z
      simp [v,w]
  exact ⟨_,hv.comp (c.holIsoAt hc),sub_self _⟩

/-- This only asks for the addition law on complex points; one does not
need an algebraic presentation, exponential, lattice, or elliptic uniformization. -/
def HasAnalyticAddition (Y : SchFT ℂ) : Prop :=
  ∃ _ : AddCommGroup Y.ratPt, ∀ y : Y.ratPt × Y.ratPt, HolAt (fun t ↦ t.1 + t.2) y

/-- Construct a nonconstant entire curve through any point from the group
law alone. First linearize doubling in a germ at the identity, then extend
that germ to the plane by stable dyadic iterates. -/
theorem entire_of_addition {Y : SchFT ℂ} [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π]
    (dim : topologicalKrullDim Y.X = 1) (add : HasAnalyticAddition Y) (x : Y.ratPt) :
    EntireThrough Y x := by
  obtain ⟨grp,ha⟩ := add
  let : AddCommGroup Y.ratPt := grp
  obtain ⟨t,ht,t0⟩ := pointed_coordinate (Y := Y) dim 0
  obtain ⟨q,hq,qt,tq⟩ := ht.exists_inverse
  rw [t0] at hq tq
  have q0 : q 0 = 0 := by simpa [t0] using qt.eq_of_nhds
  let D (y : Y.ratPt) := y + y
  have hD (y) : HolAt D y := (ha _).comp (regAt_id.prodMk regAt_id)
  let m := fun u : ℂ × ℂ ↦ t (q u.1 + q u.2)
  have hm : HolAt m (0,0) := by
    have h : HolAt (fun u : ℂ × ℂ ↦ q u.1 + q u.2) (0,0) :=
      (ha _).comp ((hq.comp (f := Prod.fst) regAt_fst).prodMk (hq.comp (f := Prod.snd) regAt_snd))
    exact RegAt.comp (by simpa [q0] using ht.holAt) h
  have h₁ : ∀ᶠ z in 𝓝 (0 : ℂ), m (z,0) = z := by
    filter_upwards [tq] with z hz
    simpa only [m,q0,add_zero,Function.comp_apply,id_eq] using hz
  have h₂ : ∀ᶠ z in 𝓝 (0 : ℂ), m (0,z) = z := by
    filter_upwards [tq] with z hz
    simpa only [m,q0,zero_add,Function.comp_apply,id_eq] using hz
  let d (z : ℂ) := t (D (q z))
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), q (d z) = D (q z) := by
    have u : Tendsto (D ∘ q) (𝓝 0) (𝓝 0) := by simpa [D,q0] using ((hD _).comp hq).continuousAt.tendsto
    exact u.eventually qt
  have hadd : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ᶠ s in 𝓝 (0 : ℂ), d (m (z,s)) = m (d z,d s) := by
    have u : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ᶠ s in 𝓝 (0 : ℂ), q (m (z,s)) = q z + q s := by
      have k : Tendsto (fun u : ℂ × ℂ ↦ q u.1 + q u.2) (𝓝 ((0,0) : ℂ × ℂ)) (𝓝 0) := by
        have h : HolAt (fun u : ℂ × ℂ ↦ q u.1 + q u.2) (0,0) :=
          (ha _).comp ((hq.comp (f := Prod.fst) regAt_fst).prodMk (hq.comp (f := Prod.snd) regAt_snd))
        simpa [q0] using h.continuousAt.tendsto
      rw [nhds_prod_eq] at k
      exact (k.eventually qt).curry
    filter_upwards [hd,u] with z hz h
    filter_upwards [hd,h] with s hs he
    change t (D (q (m (z,s)))) = t (q (d z) + q (d s))
    rw [hz,hs,he]
    congr 1
    unfold D
    abel
  obtain ⟨f,hf,f0,fd⟩ := local_logarithm m hm h₁ h₂ d (fun _ ↦ rfl) hadd
  let F := f ∘ t
  have hF : HolIsoAt F 0 := HolIsoAt.comp (by rwa [t0]) ht
  have F0 : F 0 = 0 := by simp [F,t0,f0]
  have FD : ∀ᶠ y in 𝓝 (0 : Y.ratPt), F (D y) = 2 * F y := by
    have u : Tendsto t (𝓝 0) (𝓝 0) := by simpa only [t0] using ht.holAt.continuousAt.tendsto
    filter_upwards [qt,u.eventually fd] with y ey hy
    change q (t y) = y at ey
    simpa only [d,F,Function.comp_apply,ey] using hy
  obtain ⟨p,hp,pF,Fp⟩ := hF.exists_inverse
  rw [F0] at hp Fp
  have p0 : p 0 = 0 := by simpa [F0] using pF.eq_of_nhds
  have u : Tendsto (fun z : ℂ ↦ z/2) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun z : ℂ ↦ z/2) 0 by fun_prop).tendsto
  have v : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [p0] using hp.continuousAt.tendsto
  have w : Tendsto D (𝓝 0) (𝓝 0) := by simpa [D] using (hD 0).continuousAt.tendsto
  have germ : ∀ᶠ z in 𝓝 (0 : ℂ), D (p (z/2)) = p z := by
    filter_upwards [u.eventually Fp,u.eventually (v.eventually FD),
      u.eventually (v.eventually (w.eventually pF))] with z e₁ e₂ e₃
    change F (p (z/2)) = z/2 at e₁
    change p (F (D (p (z/2)))) = D (p (z/2)) at e₃
    rwa [e₂,e₁,mul_div_cancel₀ _ (show (2 : ℂ) ≠ 0 by norm_num),eq_comm] at e₃
  obtain ⟨P,hP,ep⟩ := extend_dyadic p hp D hD germ
  have P0 := ep.eq_of_nhds.trans p0
  refine ⟨fun z ↦ x + P z, fun z ↦ (ha _).comp (regAt_const.prodMk (hP z)),
    ⟨0,by simp [P0]⟩,?_⟩
  obtain ⟨z,⟨hz,hz'⟩,hne⟩ := (((ep.and Fp).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).and
    (eventually_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
  refine ⟨z,0,fun e ↦ hne ?_⟩
  exact hz'.symm.trans ((congrArg F (hz.symm.trans ((add_left_cancel e).trans P0))).trans F0)
end Addition

/-! ## The algebraic group case: no numerical input -/
section AlgebraicAddition

/-- Only addition must be algebraic; inversion need not be supplied as a
morphism, and the group identities need only hold on complex points. -/
def HasAlgebraicAddition (Y : SchFT ℂ) : Prop :=
  ∃ _ : AddCommGroup Y.ratPt, ∃ m : Y.prod Y ⟶ Y, ∀ x y : Y.ratPt, m.pt (SFT.pairPt x y) = x + y

theorem analytic_of_algebraic {Y : SchFT ℂ} (h : HasAlgebraicAddition Y) : HasAnalyticAddition Y := by
  obtain ⟨grp,m,hm⟩ := h
  let : AddCommGroup Y.ratPt := grp
  refine ⟨grp,fun y ↦ ?_⟩
  have hp : HolAt (fun z : Y.ratPt × Y.ratPt ↦ SFT.pairPt z.1 z.2) y :=
    SFT.regAt_pairPt regAt_fst regAt_snd
  exact ((m.regAt_pt _).comp hp).congr (Filter.Eventually.of_forall fun _ ↦ hm _ _)

variable {Y : SchFT ℂ} [Smooth Y.π] [IsProjective Y.π]

/-- `(x,y) ↦ (x+y,y)` is an algebraic isomorphism by properness, smoothness
and bijectivity on complex points. -/
private theorem shear_square [AddCommGroup Y.ratPt] (m : Y.prod Y ⟶ Y)
    (hm : ∀ x y : Y.ratPt, m.pt (SFT.pairPt x y) = x + y) :
    IsPullback m.hom (Y.snd Y).hom Y.π Y.π := by
  let a := SFT.pair m (Y.snd Y)
  have he (x y : Y.ratPt) : a.pt (SFT.pairPt x y) = SFT.pairPt (x+y) y := by
    rw [SFT.pair_pt,hm,SFT.snd_pairPt]
  have hb : Function.Bijective (a.pt : (Y.prod Y).ratPt → _) := by
    constructor
    · intro z z' h
      obtain ⟨x,y,rfl⟩ : ∃ x y : Y.ratPt, SFT.pairPt x y = z := ⟨_,_,SFT.pairPt_fst_snd z⟩
      obtain ⟨x',y',rfl⟩ : ∃ x y : Y.ratPt, SFT.pairPt x y = z' := ⟨_,_,SFT.pairPt_fst_snd z'⟩
      rw [he,he] at h
      have h₂ : y = y' := by simpa using congrArg (Y.snd Y).pt h
      subst y'
      have h₁ : x = x' := by simpa using congrArg (Y.fst Y).pt h
      rw [h₁]
    · intro z
      obtain ⟨x,y,rfl⟩ : ∃ x y : Y.ratPt, SFT.pairPt x y = z := ⟨_,_,SFT.pairPt_fst_snd z⟩
      exact ⟨SFT.pairPt (x - y) y, by rw [he,sub_add_cancel]⟩
  have := IsProjective.isProper Y.π
  have : IsProper (Y.prod Y).π := by
    change IsProper (pullback.fst Y.π Y.π ≫ Y.π)
    infer_instance
  have : IsProper (a.hom ≫ (Y.prod Y).π) := by rw [a.over]; infer_instance
  have := IsProper.of_comp a.hom (Y.prod Y).π
  have := Smooth.isReduced (Y.prod Y).π
  have : IsIso a.hom := by
    apply Scheme.Hom.iso_of_geom_bijective_proper (Y.prod Y).π a.hom (Sp.pt (RingHom.id ℂ))
    · rw [a.over]
      exact fun x x' h ↦ hb.1 (Subtype.ext h)
    · intro y
      obtain ⟨x,hx⟩ := hb.2 y
      exact ⟨x.val,congrArg Subtype.val hx⟩
  exact IsPullback.of_iso_pullback ⟨m.over.trans (Y.snd Y).over.symm⟩ (asIso a.hom)
    (SFT.pair_fst_hom _ _) (SFT.pair_snd_hom _ _)

omit [Smooth Y.π] [IsProjective Y.π] in
private theorem point_over (x : Y.ratPt) : x.val.hom ≫ Y.π = 𝟙 _ := by
  have hx := congrArg Scheme.pt.hom x.property
  rwa [Scheme.pt.hom_pt,Sp.hom_pt,Sp.map_id] at hx

/-- Pull back the two relative canonical comparisons along `y ↦ (0,y)`.
One side is the canonical line and the other contracts to the identity. -/
theorem canonical_trivial_of_addition [AlgebraicGeometry.IsIntegral Y.X]
    (dim : topologicalKrullDim Y.X = 1) (add : HasAlgebraicAddition Y) :
    (canonical Y.π).Isomorphic 1 := by
  obtain ⟨grp,m,hm⟩ := add
  let : AddCommGroup Y.ratPt := grp
  let o := (0 : Y.ratPt).val.hom
  let c : Y ⟶ Y := ⟨Y.π ≫ o,by rw [Category.assoc,point_over,Category.comp_id]⟩
  let s := SFT.pair c (𝟙 Y)
  have hs : s ≫ m = 𝟙 Y := by
    apply SFT.Hom.ext_ratPt
    intro x
    have hx : c.pt x = 0 := by
      apply Subtype.ext
      apply Scheme.pt.ext
      rw [SFT.pt_val,Scheme.pt.hom_pt]
      change x.val.hom ≫ Y.π ≫ o = o
      rw [← Category.assoc,point_over,Category.id_comp]
    rw [SFT.pt_comp,SFT.pair_pt,hx,hm,zero_add]
  have hdim : ConstRdim Y.π := by
    refine ⟨1,fun x ↦ ?_⟩
    exact_mod_cast (Y.π.rdim_eq_dim x).trans dim
  have e := ((canonical_baseChange (shear_square m hm) hdim).symm.trans
    (canonical_baseChange (SFT.prod_pb Y Y) hdim)).pull s.hom
  rw [← MonoidHom.comp_apply,← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,
    ← Scheme.Hom.comp_lineMap,← SFT.comp_hom,hs,SFT.id_hom,Scheme.Hom.id_lineMap,
    MonoidHom.id_apply,SFT.pair_fst_hom] at e
  have hL : (o.lineMap (canonical Y.π)).Isomorphic 1 := by
    let L := o.lineMap (canonical Y.π)
    let x : Sp ℂ := Classical.ofNonempty
    obtain ⟨u,hu⟩ := L.exists_frame' x
    have hr : L.Reg (u : (Sp ℂ).Raw) := fun y ↦ (Subsingleton.elim x y) ▸ hu
    exact LineBundle.Isomorphic.symm ⟨u,(mul_one _).trans hr.eq_principal.symm⟩
  have hc := hL.pull Y.π
  rw [map_one] at hc
  apply e.trans
  change ((Y.π ≫ o).lineMap (canonical Y.π)).Isomorphic 1
  rw [Scheme.Hom.comp_lineMap]; exact hc

theorem degree_zero_of_addition [AlgebraicGeometry.IsIntegral Y.X]
    (dim : topologicalKrullDim Y.X = 1) (add : HasAlgebraicAddition Y) :
    degree (canonical Y.π) = 0 := by
  rw [degree_congr Y.π dim (canonical_trivial_of_addition dim add)]
  have h := degree_mul Y.π dim 1 1
  rw [one_mul] at h
  omega

theorem lowShapes_of_addition [AlgebraicGeometry.IsIntegral Y.X]
    (dim : topologicalKrullDim Y.X = 1) (add : HasAlgebraicAddition Y) : LowShapes Y := by
  have hz := degree_zero_of_addition dim add
  exact ⟨fun hn ↦ False.elim (hn.ne hz),fun _ ↦ entire_of_addition dim (analytic_of_algebraic add)⟩
end AlgebraicAddition

/-! ## Moving the test from the sheet to the base -/
section CurveMap
open Filter Topology

/-- The converse to `SmoothN.volume_chart`: a unit determinant gives a
basis also for *ordinary* differentials, hence an étale coordinate system. -/
private theorem chart_of_unit_volume {Z S : Scheme.{0}} {g : Z ⟶ S} {n : ℕ}
    (h : SmoothN g n) (x : Z) (z : Fin n → Z.Os x) (u : IsUnit (h.volume x z)) :
    g.Chart x z := by
  have := h.smooth
  obtain ⟨b,hb⟩ := (h.cot.isUnit_volume_iff (cotangent.dx g x ∘ z)).mp u
  let := (g.mapOs x).toAlgebra
  let e := Diff.relEquiv (A := S.Os (g x)) (B := Z.Os x) (LogSch.unitsMap_strict g x)
  refine ⟨(g.smoothAt x).fpAt,RingHom.FormalChart.of_basis
    (RingHom.formallySmooth_algebraMap.mp (g.smoothAt x).formal) (b.map e.symm) ?_⟩
  intro i
  rw [Module.Basis.map_apply,LinearEquiv.symm_apply_eq]
  apply (congrFun hb i).trans
  exact (Diff.relEquiv_D (A := S.Os (g x)) (B := Z.Os x) (LogSch.unitsMap_strict g x) (z i)).symm

/-- No extra unramifiedness hypothesis is needed in the equality case. -/
theorem etaleAt_of_unit_jacobian {Z Y S : Scheme.{0}} {g : Z ⟶ S} {f : Y ⟶ S}
    {p : Z ⟶ Y} {n : ℕ} (h : SmoothN f n) (k : SmoothN g n) (w : p ≫ f = g)
    (x : Z) (u : IsUnit (h.jacobian k w x)) : p.EtaleAt x := by
  obtain ⟨z,hz⟩ := h.exists_chart (p x)
  have hv : IsUnit (k.volume x (p.mapOs x ∘ z)) := by
    rw [h.volume_pull k w]
    exact u.mul ((h.volume_chart hz).map _)
  have hc := chart_of_unit_volume k _ _ hv
  rw [← w] at hc
  exact hc.etaleAt_of_comp hz

variable {Z Y : SchFT ℂ}

theorem entire_of_etale (p : Z ⟶ Y) [Etale p.hom] [IsFinite p.hom]
    (x : Z.ratPt) (h : EntireThrough Y (p.pt x)) : EntireThrough Z x := by
  obtain ⟨f,hf,⟨a,ha⟩,i,j,hij⟩ := h
  let g : C(ℂ,Y.ratPt) := ⟨f,continuous_iff_continuousAt.mpr fun z ↦ (hf z).continuousAt⟩
  obtain ⟨F,⟨hF,e⟩,_⟩ := p.finCovering_pt.1.existsUnique_continuousMap_lifts g a x ha.symm
  have he (z : ℂ) : p.pt (F z) = f z := congrFun e z
  refine ⟨F,fun z ↦ ?_,⟨a,hF⟩,i,j,fun t ↦ hij ((he i).symm.trans ((congrArg p.pt t).trans (he j)))⟩
  obtain ⟨q,hq,hqF,_⟩ := (p.holIsoAt_pt (F z)).exists_inverse
  rw [he] at hq
  refine (hq.comp (hf z)).congr ?_
  filter_upwards [F.continuous.continuousAt.tendsto.eventually hqF] with w hw
  change q (f w) = F w
  rw [← he]; exact hw

variable [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    [AlgebraicGeometry.IsIntegral Z.X] [Smooth Z.π] [IsProjective Z.π]

/-- A map of curves, étale somewhere, to a nonnegative-degree curve.
Either the source has positive canonical degree or the map is finite étale. -/
theorem positive_or_etale (p : Z ⟶ Y) (pt : ∃ x, p.hom.EtaleAt x)
    (dz : topologicalKrullDim Z.X = 1) (dy : topologicalKrullDim Y.X = 1)
    (hk : 0 ≤ degree (canonical Y.π)) :
    0 < degree (canonical Z.π) ∨
      (0 ≤ degree (canonical Z.π) ∧ Etale p.hom ∧ IsFinite p.hom) := by
  have h : SmoothN Y.π 1 := ⟨inferInstance,fun x ↦ by exact_mod_cast (Y.π.rdim_eq_dim x).trans dy⟩
  have k : SmoothN Z.π 1 := ⟨inferInstance,fun x ↦ by exact_mod_cast (Z.π.rdim_eq_dim x).trans dz⟩
  have := dominant_of_etale_point pt
  have hp := pull_nonnegative Z.π dz (β := Y.π) dy p.hom hk
  obtain ⟨x,hx⟩ := pt
  have hne : h.jacobian k p.over ≠ 0 := fun he ↦ (h.isUnit_jacobian k p.over hx).ne_zero (congrFun he x)
  have hr := h.reg_jacobian k p.over
  have eq := degree_mul Z.π dz (canonical Z.π / p.hom.lineMap (canonical Y.π))
    (p.hom.lineMap (canonical Y.π))
  rw [div_mul_cancel,degree_eq_zeros Z.π dz hr hne] at eq
  by_cases hpos : 0 < degree (canonical Z.π)
  · exact Or.inl hpos
  have het : Etale p.hom := by
    apply Scheme.Hom.etale_iff_forall_etaleAt.mpr
    intro z
    apply etaleAt_of_unit_jacobian h k p.over z
    by_contra bad
    have := (finiteZeros Z.π dz.le hr hne).pos z bad
    omega
  have := IsProjective.isProper Y.π
  have := IsProjective.isProper Z.π
  have : IsProper (p.hom ≫ Y.π) := by rw [p.over]; infer_instance
  have := IsProper.of_comp p.hom Y.π
  have := Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified p.hom
  exact Or.inr ⟨by omega,het,IsFinite.of_isProper_of_locallyQuasiFinite _⟩

/-- In particular, *any* generically étale curve over an algebraic group
curve passes the test: the source need not carry a group structure. -/
theorem lowShapes_of_group_projection (p : Z ⟶ Y) (pt : ∃ x, p.hom.EtaleAt x)
    (dz : topologicalKrullDim Z.X = 1) (dy : topologicalKrullDim Y.X = 1)
    (add : HasAlgebraicAddition Y) : LowShapes Z := by
  rcases positive_or_etale p pt dz dy (degree_zero_of_addition dy add).ge with pos | ⟨hn,he,hf⟩
  · exact ⟨fun h ↦ False.elim (by omega),fun h ↦ False.elim (by omega)⟩
  · exact ⟨fun h ↦ False.elim (by omega),fun _ x ↦ entire_of_etale p x
      (entire_of_addition dy (analytic_of_algebraic add) _)⟩
end CurveMap

/-! ## Projections from the atlas, without choosing a part or a model -/
section Ambient
attribute [local instance] FinitePatch.et FinitePatch.onto FinitePatch.fin FinitePatch.smT
  FinitePatch.inc FinitePatch.irr FinitePatch.qp FinitePatch.sm NormalModification.qc
  Positive.Active.Part.cl
variable {T O Y : SchFT ℂ}

/-- It suffices to check invariance on complex points: the double overlap
of the étale presentation is reduced. The result descends as a morphism,
not just a map on analytic points. -/
theorem descend_patch_map [Smooth T.π] (g : T ⟶ O)
    [Etale g.hom] [IsFinite g.hom] [Surjective g.hom] (f : T ⟶ Y)
    (h : ∀ x y : T.ratPt, g.pt x = g.pt y → f.pt x = f.pt y) :
    ∃ b : O ⟶ Y, g ≫ b = f := by
  let u := pullback.fst g g
  let v := pullback.snd g g
  have sq : IsPullback u.hom v.hom g.hom g.hom := SFT.pullback_hom g g
  have : Etale u.hom := MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance
  have : Smooth (pullback g g).π := by rw [← u.over]; infer_instance
  have := Smooth.isReduced (pullback g g).π
  have eq : u ≫ f = v ≫ f := by
    apply SFT.Hom.ext_ratPt
    intro z
    rw [SFT.pt_comp,SFT.pt_comp]
    exact h _ _ (by rw [← SFT.pt_comp,← SFT.pt_comp,show u ≫ g = v ≫ g from pullback.condition])
  have ker {S : Scheme.{0}} (a b : S ⟶ T.X) (e : a ≫ g.hom = b ≫ g.hom) :
      a ≫ f.hom = b ≫ f.hom := by
    have ee : u.hom ≫ f.hom = v.hom ≫ f.hom := congrArg SFT.Hom.hom eq
    simpa only [← Category.assoc, sq.lift_fst, sq.lift_snd] using congrArg (sq.lift a b e ≫ ·) ee
  let b := EffectiveEpi.desc g.hom f.hom ker
  have hb : g.hom ≫ b = f.hom := EffectiveEpi.fac ..
  have hov : b ≫ Y.π = O.π := by rw [← cancel_epi g.hom,← Category.assoc,hb,f.over,g.over]
  exact ⟨⟨b,hov⟩,SFT.Hom.ext hb⟩

/-- Equal-dimensional generic separability, for maps to a smooth curve. -/
theorem curve_etale_point {Z : SchFT ℂ} [AlgebraicGeometry.IsIntegral Z.X]
    [Smooth Z.π] [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π]
    (p : Z ⟶ Y) [IsDominant p.hom] (dz : topologicalKrullDim Z.X = 1)
    (dy : topologicalKrullDim Y.X = 1) : ∃ x, p.hom.EtaleAt x := by
  let x := genericPoint Z.X
  have hx : IsMax x := fun y _ ↦ Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
  have hy : IsMax (p.hom x) := by
    have h := (genericPoint_spec Z.X).image p.hom.continuous
    rw [Set.image_univ,p.hom.denseRange.closure_range] at h
    exact fun y _ ↦ Scheme.le_iff_specializes.mpr (h.specializes (Set.mem_univ y))
  have := (Z.π.smoothAt x).isDomain
  have := (Y.π.smoothAt (p.hom x)).isDomain
  let := (Scheme.isField_os_of_isMax hx).toField
  let := (Scheme.isField_os_of_isMax hy).toField
  have := Y.π.charZero_residueField (p.hom x)
  have := (Y.X.res (p.hom x)).charZero
  have hfp : (p.hom ≫ Y.π).FPAt x := by rw [p.over]; exact Z.π.fpAt x
  have hf : p.hom.FPAt x := hfp.of_comp (Y.π.fpAt _)
  have hs : p.hom.SmoothAt x := ⟨hf,RingHom.FormallySmooth.of_perfectField hf.essFiniteType⟩
  refine ⟨x,Scheme.Hom.etaleAt_iff_rdim.mpr ⟨hs,?_⟩⟩
  have hz : Z.π.rdim x = 1 := by exact_mod_cast (Z.π.rdim_eq_dim x).trans dz
  have ht : Y.π.rdim (p.hom x) = 1 := by exact_mod_cast (Y.π.rdim_eq_dim _).trans dy
  have e := hs.rdim_comp (Y.π.smoothAt _)
  rw [p.over,hz,ht] at e
  omega

variable {S S₀ : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R}
  {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}

/-- An invariant map on the original atlas. No group law on the source,
no finiteness of the arrows, and only pointwise invariance are required. -/
structure GroupProjection (J₀ : ComplexAtlas R₀) where
  Y : SchFT ℂ
  [integral : AlgebraicGeometry.IsIntegral Y.X]
  [sm : Smooth Y.π]
  [pr : IsProjective Y.π]
  dim : topologicalKrullDim Y.X = 1
  add : HasAlgebraicAddition Y
  g : J₀.obj ⟶ Y
  inv : ∀ r : J₀.arr.ratPt, g.pt (J₀.source r) = g.pt (J₀.target r)

attribute [local instance] GroupProjection.integral GroupProjection.sm GroupProjection.pr

/-- Each nonclosed atlas point should have nonclosed image in some group
curve. The same projection need not work everywhere. -/
def GroupSeparates (J₀ : ComplexAtlas R₀) : Prop :=
  ∀ ⦃x y : J₀.obj.X⦄, x < y → ∃ (F : GroupProjection J₀) (t : F.Y.X), t < F.g.hom y

theorem GroupProjection.separates (F : GroupProjection J₀) [LocallyQuasiFinite F.g.hom] :
    GroupSeparates J₀ := fun _ _ h ↦ ⟨F,_,F.g.hom.strictMono_of_locallyQuasiFinite h⟩

/-- We descend just one useful projection, then compactify relative to its
proper target. Thus even the completion of the coarse open is constructed. -/
theorem completion_of_projections (H : GroupSeparates J₀) (f : J.obj ⟶ J₀.obj)
    [IsFinite f.hom] (k : R.R ⟶ R₀.R) (ks : k ≫ R₀.s = R.s ≫ f.hom)
    (kt : k ≫ R₀.t = R.t ≫ f.hom) (P : FinitePatch J) :
    ∃ (W : WindowCompletion P.O) (F : GroupProjection J₀) (p : W.T ⟶ F.Y), IsDominant p.hom := by
  obtain ⟨a,b,hab⟩ := (positive_pair _).mp P.pos
  obtain ⟨x,rfl⟩ := P.g.hom.surjective a
  obtain ⟨y,hxy,rfl⟩ := Flat.generalizingMap P.g.hom (Scheme.le_iff_specializes.mp hab.le)
  have h : x < y := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxy)
    (fun e ↦ hab.not_ge (P.g.hom.continuous.specialization_monotone e))
  obtain ⟨F,t,ht⟩ := H (f.hom.strictMono_of_locallyQuasiFinite
    (P.v.hom.strictMono_of_locallyQuasiFinite h))
  let r : J.arr ⟶ J₀.arr := ⟨k,by
    change k ≫ R₀.s ≫ J₀.base = R.s ≫ J.base
    rw [← Category.assoc,ks,Category.assoc,f.over]⟩
  have hs : r ≫ J₀.src = J.src ≫ f := SFT.Hom.ext ks
  have hd : r ≫ J₀.tgt = J.tgt ≫ f := SFT.Hom.ext kt
  have equiv (u v : P.T.ratPt) (e : P.g.pt u = P.g.pt v) :
      (P.v ≫ f ≫ F.g).pt u = (P.v ≫ f ≫ F.g).pt v := by
    obtain ⟨w,hw,hw'⟩ := P.orbit.orbit u v e
    have he := F.inv (r.pt w)
    change F.g.pt (J₀.src.pt (r.pt w)) = F.g.pt (J₀.tgt.pt (r.pt w)) at he
    rw [← SFT.pt_comp r J₀.src,← SFT.pt_comp r J₀.tgt,hs,hd,SFT.pt_comp,SFT.pt_comp J.tgt f] at he
    change F.g.pt (f.pt (J.source w)) = F.g.pt (f.pt (J.target w)) at he
    rw [hw,hw'] at he
    exact he
  obtain ⟨b,hb⟩ := descend_patch_map P.g _ equiv
  obtain ⟨Z,w,p,eq,hi,hz,hir,sm,pr,_,snc⟩ := relative_pair b
  let W : WindowCompletion P.O := ⟨Z,w,hz,snc⟩
  refine ⟨W,F,p,dominant_at F.dim.le _ (w.hom (P.g.hom y)) (t := t) ?_⟩
  have ew : (P.g.hom ≫ w.hom ≫ p.hom) = (P.v.hom ≫ f.hom ≫ F.g.hom) :=
    congrArg SFT.Hom.hom (show P.g ≫ w ≫ p = P.v ≫ f ≫ F.g by rw [eq,hb])
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,ew]
  exact ht
end Ambient

open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut

/-- Separate the remaining pure curve theory from both RET and arithmetic.
No proof of this general classification principle is assumed globally. -/
def LowCurveClassification : Prop :=
  ∀ (Y : SchFT ℂ) [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π],
    topologicalKrullDim Y.X = 1 → LowShapes Y

section Arithmetic
attribute [local instance] NormalModification.qc PlaceSheet.affine PlaceSheet.ft PlaceSheet.closed
  PolarizedCover.addW PolarizedCover.modW PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
  PolarizedCover.count PolarizedCover.flagAction finiteReal WindowCompletion.sm WindowCompletion.proj
  WindowCompletion.inc WindowCompletion.integral SheetModel.integral SheetModel.proj SheetModel.smooth
  FinitePatch.irr FinitePatch.sm RealLocalLift.addW RealLocalLift.modW RealLocalLift.normV
  RealLocalLift.modV RealLocalLift.finV RealLocalLift.count
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-- One first sheet for each action-connected K-curve, with no prescribed
level, no conditions on the base completion and no counts of punctures. -/
def CurveShapes : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    topologicalKrullDim Z = 1 → ∀ C : AtlasAction D α z, C.SaturatedConnected →
    ∃ σ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
      ∃ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map σ ≫ b))) (l : ℕ)
        (P : PlaceSheet σ L z α l), LowShapes P.X.T.B.Z

omit [NumberField K] in
/-- A mixed, nonnumerical test. Different nodes may use a rational sheet,
a group sheet or a group *base*. In the last case the cover can ramify and
no group law or parametrization is assumed on the selected RET sheet. -/
theorem curve_shapes_of_group_bases (h :
    ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
      [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
      topologicalKrullDim Z = 1 → ∀ C : AtlasAction D α z, C.SaturatedConnected →
      ∃ σ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
        ∃ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map σ ≫ b))) (l : ℕ)
          (P : PlaceSheet σ L z α l), Nonempty (P.X.T.B.Z ≅ projectiveLine) ∨
            HasAlgebraicAddition P.X.T.B.Z ∨ HasAlgebraicAddition P.X.W.T) :
    CurveShapes.{i} T b := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  intro Z z α e hc hr hz C hC
  obtain ⟨haZ,hftZ,_⟩ := node_affine_finiteType e
  obtain ⟨σ,L,l,P,hP⟩ := h Z z α e hz C hC
  let := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
  have hQ := P.N.curve_patch P.ec P.C P.Q P.hQ (curve_field_pullback P.sq hz)
  have dz := (P.X.curve_geometry hQ).1
  refine ⟨σ,L,l,P,?_⟩
  rcases hP with rat | add | add
  · exact lowShapes_of_rational dz (Classical.choice rat)
  · exact lowShapes_of_addition dz add
  · exact lowShapes_of_group_projection P.X.T.B.μ P.X.T.B.point dz
      ((Resolved.etale_dim P.X.W.j).symm.trans hQ) add

/-- Geometry on a chosen fibre, with no monodromy or period data. -/
def GroupWindowOn {S Y : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
    {a : Y ⟶ D.U} {y : Y ⟶ Sp ℂ} {c : Sp ℂ ⟶ S} [IsAffine Y] [LocallyOfFiniteType y]
    (B : AtlasAction D a y) (ec : y ≫ c = a ≫ D.p) : Prop :=
  ∃ (N : NormalModification B) (_ : N.O = y.smoothLocus) (E : Positive.Active.Part (N.complex ec))
    (Q : FinitePatch E.complex)
    (_ : Set.range Q.v.hom ⊆ E.e.hom ⁻¹' (N.O.ι.fromNormalization ⁻¹' (N.O : Set _)))
    (W : WindowCompletion Q.O), HasAlgebraicAddition W.T

omit [NumberField K] in
/-- Realize the given base window before testing the compactified sheet. -/
theorem sheet_of_group_window {Z Y : Scheme.{0}} {z : Z ⟶ Sp K} {α : Z ⟶ D.U}
    {v : Y ⟶ Z} {y : Y ⟶ Sp ℂ} [IsAffine Y] [LocallyOfFiniteType y]
    (σ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map σ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map σ ≫ b)))
    (sq : IsPullback v y z (Sp.map σ)) (ec : y ≫ Sp.map σ ≫ b = (v ≫ α) ≫ D.p)
    [IsClosedImmersion (pullback.lift y (v ≫ α) ec)] (B : AtlasAction D (v ≫ α) y)
    (h : GroupWindowOn B ec) (l : ℕ) :
    ∃ P : PlaceSheet σ L z α l, HasAlgebraicAddition P.X.W.T := by
  obtain ⟨N,hn,E,Q,hQ,W,add⟩ := h
  obtain ⟨X,hX⟩ := section_model_over (N.frameOn ec E Q hQ L.cover) W l
  have hX' : HasAlgebraicAddition X.W.T := by rw [hX]; exact add
  exact ⟨⟨Y,v,y,sq,ec,B,N,hn,E,Q,hQ,X⟩,hX'⟩

/-- Only data on the ordinary, *uncovered* complex fibre.  The modification
is at the smooth locus, and only one part and one window have to work.
In particular this predicate does not refer to a lift, quotient or RET model. -/
def GroupWindows (σ : K →+* ℂ) : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    topologicalKrullDim Z = 1 → ∀ C : AtlasAction D α z, C.SaturatedConnected →
    letI := (node_projection_of_chart T).1
    letI := (node_projection_of_chart T).2
    let sq := IsPullback.of_hasPullback z (Sp.map σ)
    letI := (node_affine_finiteType_baseChange e sq).1
    letI := (node_affine_finiteType_baseChange e sq).2.1
    GroupWindowOn (C.baseChange sq) (c := Sp.map σ ≫ b)
      (by rw [← Category.assoc,← sq.w,Category.assoc,e,Category.assoc])

omit [NumberField K] in
/-- Construct the full RET data at level zero on the prescribed base
completion. Its group law is the only test; no choice of a sheet is input. -/
theorem curve_shapes_of_group_windows (σ : K →+* ℂ)
    [IsSFT (pullback.fst (Sp.map σ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map σ ≫ b)))
    (h : GroupWindows T b σ) : CurveShapes.{i} T b := by
  let := (node_projection_of_chart T).1
  let := (node_projection_of_chart T).2
  intro Z z α e hc hr hz C hC
  let sq := IsPullback.of_hasPullback z (Sp.map σ)
  let := (node_affine_finiteType_baseChange e sq).1
  let := (node_affine_finiteType_baseChange e sq).2.1
  have ec : pullback.snd z (Sp.map σ) ≫ Sp.map σ ≫ b =
      (pullback.fst z (Sp.map σ) ≫ α) ≫ D.p := by
    rw [← Category.assoc,← sq.w,Category.assoc,e,Category.assoc]
  have := node_relative_closed_baseChange e sq ec
  have hP := sheet_of_group_window b (z := z) (α := α) σ L sq ec (C.baseChange sq)
    (h Z z α e hz C hC) 0
  let := (node_affine_finiteType e).1
  let := (node_affine_finiteType e).2.1
  let P := Classical.choose hP
  have hQ := P.N.curve_patch P.ec P.C P.Q P.hQ (curve_field_pullback P.sq hz)
  exact ⟨σ,L,0,P,lowShapes_of_group_projection P.X.T.B.μ P.X.T.B.point (P.X.curve_geometry hQ).1
    ((Resolved.etale_dim P.X.W.j).symm.trans hQ) (Classical.choose_spec hP)⟩

section Projecting
attribute [local instance] GroupProjection.integral GroupProjection.sm GroupProjection.pr
  Positive.Active.Part.cl

omit [NumberField K] in
/-- Recompactify the coarse open and choose a sheet over that very
completion. The projection may ramify on the sheet. -/
theorem rechoose_sheet {ρ : K →+* ℂ} [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    {L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))}
    {Z : Scheme.{0}} {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {l : ℕ}
    (P : PlaceSheet ρ L z α l) (hd : topologicalKrullDim P.Q.O.X = 1)
    (h : GroupSeparates (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) :
    ∃ P' : PlaceSheet ρ L z α l, LowShapes P'.X.T.B.Z := by
  let R := RelativeDiagonal.scalarAtlas D (Sp.map ρ ≫ b)
  let f := P.N.partFibre P.ec P.C
  let q := P.N.O.ι.fromNormalization
  have hf : IsFinite f.hom := by
    have := P.N.finite
    change IsFinite (P.C.e.hom ≫ q ≫ pullback.lift P.y (P.v ≫ α) P.ec)
    infer_instance
  have hu : f.hom ≫ R.u = P.C.e.hom ≫ q ≫ P.v ≫ α := by
    change (P.C.e.hom ≫ q ≫ pullback.lift P.y (P.v ≫ α) P.ec) ≫ pullback.snd _ _ = _
    rw [Category.assoc,Category.assoc,pullback.lift_snd]
  obtain ⟨hs,ht⟩ := P.N.part_cartesian P.ec P.C
  obtain ⟨k,ks,kt,_⟩ := R.arrow_map P.C.complex f (P.C.map ≫ pullback.fst D.t (q ≫ P.v ≫ α))
    (by rw [hu]; exact ht.w) (by rw [hu]; exact hs.w.symm)
  obtain ⟨W,F,p,hp⟩ := completion_of_projections h f k ks kt P.Q
  obtain ⟨X,hX⟩ := section_model_over (P.N.frameOn P.ec P.C P.Q P.hQ L.cover) W l
  subst W
  have := dominant_of_etale_point X.T.B.point
  have : IsDominant (X.T.B.μ ≫ p).hom := inferInstanceAs (IsDominant (X.T.B.μ.hom ≫ p.hom))
  have dz := (X.curve_geometry hd).1
  refine ⟨{ P with X := X },?_⟩
  exact lowShapes_of_group_projection (X.T.B.μ ≫ p) (curve_etale_point _ dz F.dim) dz F.dim F.add

omit [NumberField K] in
/-- Only the ambient complex atlas, at the very place of the local lift,
appears in the geometric test. -/
theorem curve_shapes_of_group_projections (ρ : K →+* ℂ)
    [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (h : GroupSeparates (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) : CurveShapes.{i} T b := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  intro Z z α e hc hr hz C _
  obtain ⟨haZ,hftZ,_⟩ := node_affine_finiteType e
  have hs : NodeSaturated D α z := (nodeSaturated_iff D α z).mpr ⟨C.act,C.over,C.source⟩
  have hd : 0 < topologicalKrullDim Z := hz ▸ zero_lt_one
  obtain ⟨P,_⟩ := exists_place_sheet (D := D) (b := b) (z := z) (α := α) ρ L e hd hs
    (IsPullback.of_hasPullback z (Sp.map ρ)) 0
  have hQ := P.N.curve_patch P.ec P.C P.Q P.hQ (curve_field_pullback P.sq hz)
  exact ⟨ρ,L,0,rechoose_sheet b P hQ h⟩

/-- No separate dimension bound is needed for one locally quasi-finite
projection. This bound is on the original complex object scheme. -/
theorem GroupProjection.dim_le {S₀ : Scheme.{0}} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
    (F : GroupProjection J₀) [LocallyQuasiFinite F.g.hom] : topologicalKrullDim R₀.U ≤ 1 := by
  apply (curve_order _).mpr
  intro x
  have h := F.g.hom.strictMono_of_locallyQuasiFinite
  rcases (curve_order _).mp F.dim.le (F.g.hom x) with lo | hi
  · left
    intro y e
    by_contra ne
    have lt := h (lt_of_le_not_ge e ne)
    exact lt.not_ge (lo lt.le)
  · right
    intro y e
    by_contra ne
    have lt := h (lt_of_le_not_ge e ne)
    exact lt.not_ge (hi lt.le)
end Projecting

omit [NumberField K] in
/-- Given the two pure curve facts, a single original real local lift
at a single place gives all first sheets, even at level zero. -/
theorem curve_shapes_of_classification (cl : LowCurveClassification) (ρ : K →+* ℂ)
    [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) : CurveShapes.{i} T b := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  intro Z z α e hc hr hz C _
  obtain ⟨haZ,hftZ,_⟩ := node_affine_finiteType e
  have hs : NodeSaturated D α z := (nodeSaturated_iff D α z).mpr ⟨C.act,C.over,C.source⟩
  have hd : 0 < topologicalKrullDim Z := hz ▸ zero_lt_one
  obtain ⟨P,_⟩ := exists_place_sheet (D := D) (b := b) (z := z) (α := α) ρ L e hd hs
    (IsPullback.of_hasPullback z (Sp.map ρ)) 0
  have hQ := P.N.curve_patch P.ec P.C P.Q P.hQ (curve_field_pullback P.sq hz)
  exact ⟨ρ,L,0,P,cl _ (P.X.curve_geometry hQ).1⟩

omit [NumberField K] in
theorem target_on_curve (h : CurveShapes.{i} T b) {Z : Scheme.{0}}
    {z : Z ⟶ Sp K} {α : Z ⟶ D.U} (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    (hz : topologicalKrullDim Z = 1) (C : AtlasAction D α z) (hC : C.SaturatedConnected) :
    ∃ σ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
      ∃ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map σ ≫ b))) (l : ℕ)
        (P : PlaceSheet σ L z α l), QuotientTarget P.X.r := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  obtain ⟨haZ,hftZ,_⟩ := node_affine_finiteType e
  obtain ⟨σ,L,l,P,hP⟩ := h Z z α e hz C hC
  let := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
  have hQ := P.N.curve_patch P.ec P.C P.Q P.hQ (curve_field_pullback P.sq hz)
  exact ⟨σ,L,l,P,target_of_low_shapes P.X
    (PureFrameTate.selected_compatible L.charts (P.N.frameOn P.ec P.C P.Q P.hQ L.cover)) hQ hP⟩

omit [NumberField K] in
theorem connected_targets_of_curve_shapes
    (dim : topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 1)
    (h : CurveShapes.{i} T b) : ConnectedTargets.{i} T b := by
  intro Z z α e hc hr hd C hC
  have hz := le_antisymm ((pullback.lift z α e).isClosedEmbedding.isInducing.topologicalKrullDim_le.trans dim)
    ((WithBot.one_le_iff_pos _).mpr hd)
  exact target_on_curve T b h e hz C hC

/-- The ambient atlas may also have higher dimension if the projections
already detect all higher-dimensional nodes. -/
theorem condition_of_curve_shapes (ρ : K →+* ℂ) (small : SmallRemainder (D := D) b ρ)
    (h : CurveShapes.{i} T b) : CertificateCondition D b := by
  rcases small with dim | residual
  · exact condition_of_connected_targets T b (connected_targets_of_curve_shapes T b dim h)
  · apply condition_of_residual T b ρ residual
    intro Z z α e hc hr hz _ C hC _
    exact target_on_curve T b h e hz C hC

omit [NumberField K] in
/-- No first sheet parameter remains in this conditional reduction. -/
theorem connected_targets_of_lift (cl : LowCurveClassification)
    (dim : topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 1) (ρ : K →+* ℂ)
    [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) : ConnectedTargets.{i} T b :=
  connected_targets_of_curve_shapes T b dim (curve_shapes_of_classification T b cl ρ L)

omit [NumberField K] in
/-- A lift at one place and an algebraic addition on one uncovered base
completion per connected curve suffice, without any classification premise. -/
theorem connected_targets_of_group_windows
    (dim : topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 1) (ρ : K →+* ℂ)
    [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (h : GroupWindows T b ρ) : ConnectedTargets.{i} T b :=
  connected_targets_of_curve_shapes T b dim (curve_shapes_of_group_windows T b ρ L h)

omit [NumberField K] in
/-- The one-map case has no numerical, dimension, sheet, normalization
or classification hypothesis. Even ramification of the given map is allowed. -/
theorem connected_targets_of_group_projection (ρ : K →+* ℂ)
    [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (F : GroupProjection (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) [LocallyQuasiFinite F.g.hom] :
    ConnectedTargets.{i} T b := by
  have h := curve_shapes_of_group_projections T b ρ L F.separates
  intro Z z α e hc hr hd C hC
  have := fibreMap_closed e ρ
  have hz := (fibreMap e ρ).isClosedEmbedding.isInducing.topologicalKrullDim_le.trans F.dim_le
  let sq := IsPullback.of_hasPullback z (Sp.map ρ)
  obtain ⟨_,hs,ht⟩ := field_fpqc ρ
  have := MorphismProperty.of_isPullback (P := @Surjective) sq.flip hs
  have := MorphismProperty.of_isPullback (P := @Flat) sq.flip ht
  exact target_on_curve T b h e (le_antisymm (curve_bound_down (pullback.fst z (Sp.map ρ)) hz)
    ((WithBot.one_le_iff_pos _).mpr hd)) C hC
end Arithmetic

/-! ## The original arithmetic alphabet, program and counter -/
/-- The first alternative needs only a lift and one quasi-finite projection
on the original complex atlas. Multiple projections can be used when the
residual dimension bound is known independently. -/
def EnumeratesWithCurveShapes (g : PlaceRaw.Input →. Reply) : Prop :=
  ∀ (c : PlaceRaw.Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
      (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
      (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
      (_ : PlaceRaw.Represents c K rows v p q E unitCode invCode)
      (S : Finset (FinPlace K)) (h : PlaceInput.Presents S rows)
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
      (∃ ρ : K →+* ℂ,
        letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
        let J := RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)
        (Nonempty (RealLocalLift.{i} J) ∧ ∃ P : GroupProjection J, LocallyQuasiFinite P.g.hom) ∨
        (SmallRemainder (D := D) h.generic ρ ∧
          (CurveShapes.{i} T h.generic ∨ (Nonempty (RealLocalLift.{i} J) ∧
            (GroupSeparates J ∨ GroupWindows T h.generic ρ ∨ LowCurveClassification))))) →
        ∃! l, PlaceBoundary.Answer g c T t.present h.generic l

theorem enumerates_of_curve_shapes {g : PlaceRaw.Input →. Reply}
    (hg : EnumeratesWithCertificates.{u,v} g) : EnumeratesWithCurveShapes.{u,v,i} g := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE ok
  apply hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
  obtain ⟨ρ,hρ⟩ := ok
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  rcases hρ with ⟨⟨L⟩,P,hP⟩ | ⟨small,hsh⟩
  · exact condition_of_connected_targets T h.generic
      (connected_targets_of_group_projection T h.generic ρ L P)
  apply condition_of_curve_shapes.{i} T h.generic ρ small
  rcases hsh with hsh | ⟨⟨L⟩,proj | group | cl⟩
  · exact hsh
  · exact curve_shapes_of_group_projections T h.generic ρ L proj
  · exact curve_shapes_of_group_windows T h.generic ρ L group
  · exact curve_shapes_of_classification T h.generic cl ρ L

theorem curve_bridge_enumeration :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithCurveShapes.{u,v,i} g := by
  obtain ⟨g,hg,hc,he,_⟩ := node_sheet_enumeration.{u,v,i}
  exact ⟨g,hg,hc,he,enumerates_of_curve_shapes he⟩

#print axioms section_model_over
#print axioms refine_component
#print axioms finite_meridian
#print axioms second_sheet
#print axioms log_bound_of_no_target
#print axioms target_of_rational_sheet
#print axioms target_of_infinite_arc
#print axioms no_target_low_obstruction
#print axioms target_of_low_shapes
#print axioms curve_shapes_of_classification
#print axioms connected_targets_of_curve_shapes
#print axioms connected_targets_of_lift
#print axioms condition_of_curve_shapes
#print axioms curve_bridge_enumeration

#print axioms entire_of_addition
#print axioms analytic_of_algebraic
#print axioms canonical_trivial_of_addition
#print axioms degree_zero_of_addition
#print axioms lowShapes_of_addition
#print axioms etaleAt_of_unit_jacobian
#print axioms entire_of_etale
#print axioms positive_or_etale
#print axioms lowShapes_of_group_projection
#print axioms curve_shapes_of_group_bases
#print axioms sheet_of_group_window
#print axioms curve_shapes_of_group_windows
#print axioms connected_targets_of_group_windows
#print axioms descend_patch_map
#print axioms curve_etale_point
#print axioms completion_of_projections
#print axioms rechoose_sheet
#print axioms curve_shapes_of_group_projections
#print axioms connected_targets_of_group_projection
#print axioms enumerates_of_curve_shapes
end Positive.Whole.ConnectedCurve
