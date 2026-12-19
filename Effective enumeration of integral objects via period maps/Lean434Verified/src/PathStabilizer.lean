import PathAction

/-!
# §4.3. Restricting path and arrow transport to the open stratum

`Window` is the diagram of complex points `X ← U → V`. A path in `V` is
subdivided using local inverses of `U → V` and the pieces are joined by
actual arrows. The same walk computes transport in every descended cover.
This allows the restriction into the original loop group to be formed before
choosing the finite quotient.
-/

noncomputable section
open Q478.Cover Q478.Cover.BoundaryInertia Set Topology
namespace Positive.PathGeneration
open TransportAdapter
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {X R U V E B Y Z G : Type} [TopologicalSpace X] [TopologicalSpace R]
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace Y] [TopologicalSpace Z] [Group G]
    {s t : R → X} {e : X → R} {m : Composition s t} {f : E → X} {L : R → E → E}
    {a : G → E → E} {b : E} {π : B → X} {l : R → B → B} {g : Y → V} {p : Z → V}

/-- The atlas over the open stratum, with surjectivity on arrows only there. -/
structure Window (s t : R → X) (U V : Type) [TopologicalSpace U] [TopologicalSpace V] where
  base : U → V
  obj : U → X
  cont : Continuous obj
  etale : IsLocalHomeomorph base
  onto : Function.Surjective base
  overlap : ∀ u v, base u = base v → ∃ r, s r = obj u ∧ t r = obj v

namespace Walk

def link {x y : X} (r : R) (hs : s r = x) (ht : t r = y) : Walk s t x y :=
  hs ▸ ht ▸ Walk.arrow r

theorem follow_link (hf : IsCoveringMap f) (h : ActionLaws s t e m f L)
    {x y : X} (r : R) (hs : s r = x) (ht : t r = y) (v : f ⁻¹' {x}) :
    ((link r hs ht).follow hf h v).val = L r v.val := by
  subst x y
  rfl

end Walk

namespace Window
variable (W : Window s t U V)

/-- A continuous identification with a pullback, compatible with the given
arrows. No assumptions on path transport, labels or stabilizers. -/
structure Comparison (f : E → X) (L : R → E → E) (g : Y → V) where
  fiber : ∀ u, (g ⁻¹' {W.base u}) ≃ (f ⁻¹' {W.obj u})
  cont : Continuous (fun z : {z : U × Y // g z.2 = W.base z.1} =>
    (fiber z.val.1 ⟨z.val.2,z.property⟩).val)
  arrow : ∀ u v r, s r = W.obj u → t r = W.obj v → ∀ y (hu : g y = W.base u)
    (hv : g y = W.base v), L r (fiber u ⟨y,hu⟩).val = (fiber v ⟨y,hv⟩).val

variable {W} {x y : V}

/-- Coordinates over a chosen chart point. -/
def Comparison.over (A : W.Comparison f L g) (u : W.base ⁻¹' {x}) :
    (g ⁻¹' {x}) ≃ (f ⁻¹' {W.obj u.val}) where
  toFun z := A.fiber u.val ⟨z.val,z.property.trans u.property.symm⟩
  invFun v := ⟨((A.fiber u.val).symm v).val,((A.fiber u.val).symm v).property.trans u.property⟩
  left_inv z := Subtype.ext (congrArg (fun t : g ⁻¹' {W.base u.val} => t.val)
    ((A.fiber u.val).symm_apply_apply ⟨z.val,z.property.trans u.property.symm⟩))
  right_inv v := (A.fiber u.val).apply_symm_apply v

variable (W)

/-- All comparisons at once, so the subdivision can be fixed before the
finite cover is constructed. Times refer to the original parametrization. -/
private def Tracks (γ : C(unitInterval,V)) (i j : unitInterval) (u v : U)
    (hi : W.base u = γ i) (hj : W.base v = γ j) (w : Walk s t (W.obj u) (W.obj v)) : Prop :=
  ∀ {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
    {f : E → X} {L : R → E → E} {g : Y → V} {e : X → R} {m : Composition s t}
    (A : W.Comparison f L g) (hf : IsCoveringMap f) (h : ActionLaws s t e m f L)
    (δ : C(unitInterval,Y)) (hd : ∀ k, g (δ k) = γ k),
    w.follow hf h (A.fiber u ⟨δ i,(hd i).trans hi.symm⟩) =
      A.fiber v ⟨δ j,(hd j).trans hj.symm⟩

private theorem tracks_arrow (γ : C(unitInterval,V)) (i : unitInterval) (u v : U)
    (hi : W.base u = γ i) (hj : W.base v = γ i) :
    ∃ w, W.Tracks γ i i u v hi hj w := by
  obtain ⟨r,hs,ht⟩ := W.overlap u v (hi.trans hj.symm)
  refine ⟨Walk.link r hs ht,?_⟩
  intro E Y _ _ f L g e m A hf h δ hd
  apply Subtype.ext
  rw [Walk.follow_link]
  exact A.arrow u v r hs ht _ _ _

private theorem tracks_section (γ : C(unitInterval,V)) {i j : unitInterval}
    (ξ : Path i j) (d : C(unitInterval,U)) (hd : ∀ k, W.base (d k) = γ (ξ k))
    (hi : W.base (d 0) = γ i) (hj : W.base (d 1) = γ j) :
    ∃ w, W.Tracks γ i j (d 0) (d 1) hi hj w := by
  let r : Path (W.obj (d 0)) (W.obj (d 1)) := ⟨⟨W.obj ∘ d,W.cont.comp d.continuous⟩,rfl,rfl⟩
  refine ⟨Walk.path (.mk r),?_⟩
  intro E Y _ _ f L g e m A hf h δ hδ
  let z (k) : g ⁻¹' {W.base (d k)} := ⟨δ (ξ k),(hδ _).trans (hd k).symm⟩
  let lifted : C(unitInterval,E) := ⟨fun k => (A.fiber (d k) (z k)).val,
    A.cont.comp ((d.continuous.prodMk (δ.continuous.comp ξ.continuous)).subtype_mk
      (fun k => (z k).property))⟩
  let z₀ : g ⁻¹' {W.base (d 0)} := ⟨δ i,(hδ i).trans hi.symm⟩
  have h₀ : z 0 = z₀ := Subtype.ext (congrArg δ ξ.source)
  have eq : lifted = hf.liftPath r.toContinuousMap (A.fiber (d 0) z₀).val
      (r.source.trans (A.fiber (d 0) z₀).property.symm) := by
    apply (hf.eq_liftPath_iff' _).mpr
    exact ⟨funext fun k => (A.fiber (d k) (z k)).property,
      congrArg (fun z => (A.fiber (d 0) z).val) h₀⟩
  apply Subtype.ext
  change hf.liftPath r.toContinuousMap (A.fiber (d 0) z₀).val _ 1 = _
  rw [← eq]
  exact congrArg (fun z => (A.fiber (d 1) z).val) (Subtype.ext (congrArg δ ξ.target))

private theorem tracks_path (γ : C(unitInterval,V)) (u v : U)
    (hu : W.base u = γ 0) (hv : W.base v = γ 1) : ∃ w, W.Tracks γ 0 1 u v hu hv w := by
  choose d hd he using W.etale
  obtain ⟨τ,h₀,hτ,⟨n,hn⟩,hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i => (d i).open_target.preimage γ.continuous) (by
      intro k _
      obtain ⟨i,hi⟩ := W.onto (γ k)
      exact mem_iUnion.mpr ⟨i,show γ k ∈ (d i).target by
        rw [← hi,he i]; exact (d i).map_source (hd i)⟩)
  suffices ∀ j v (hv : W.base v = γ (τ j)), ∃ w, W.Tracks γ 0 (τ j) u v hu hv w by
    have H := this n
    rw [hn n le_rfl] at H
    exact H v hv
  intro j
  induction j with
  | zero => rw [h₀]; exact fun v hv => W.tracks_arrow γ 0 u v hu hv
  | succ j ih =>
    intro v hv
    obtain ⟨i,hi⟩ := hc j
    let ξ : Path (τ j) (τ (j+1)) := ⟨⟨Icc.convexComb (τ j) (τ (j+1)),by fun_prop⟩,
      Icc.convexComb_zero .., Icc.convexComb_one ..⟩
    have hh (k) : γ (ξ k) ∈ (d i).target := by
      apply hi
      rw [← uIcc_of_le (hτ (Nat.le_succ j)),← Path.range_subpathAux]
      exact ⟨k,rfl⟩
    let σ : C(unitInterval,U) := ⟨fun k => (d i).symm (γ (ξ k)),
      (d i).continuousOn_symm.comp_continuous (γ.continuous.comp ξ.continuous) hh⟩
    have hσ (k) : W.base (σ k) = γ (ξ k) := by rw [he i]; exact (d i).right_inv (hh k)
    have h₁ := (hσ 0).trans (congrArg γ ξ.source)
    have h₂ := (hσ 1).trans (congrArg γ ξ.target)
    obtain ⟨w,hw⟩ := ih (σ 0) h₁
    obtain ⟨w',hw'⟩ := W.tracks_section γ ξ σ hσ h₁ h₂
    obtain ⟨r,hr⟩ := W.tracks_arrow γ _ _ _ h₂ hv
    refine ⟨(w.comp w').comp r,?_⟩
    intro E Y _ _ f L g e m A hf h δ hδ
    rw [Walk.follow,Walk.follow,hw A hf h δ hδ,hw' A hf h δ hδ,hr A hf h δ hδ]

/-- A single walk between prescribed chart points computes the path on
both the original frames and all subsequent finite models. -/
structure Represents (u : W.base ⁻¹' {x}) (v : W.base ⁻¹' {y}) (γ : Path.Homotopic.Quotient x y)
    (w : Walk s t (W.obj u.val) (W.obj v.val)) : Prop where
  apply : ∀ {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
    {f : E → X} {L : R → E → E} {g : Y → V} {e : X → R} {m : Composition s t}
    (A : W.Comparison f L g) (hf : IsCoveringMap f) (h : ActionLaws s t e m f L)
    (hg : IsCoveringMap g) (z : g ⁻¹' {x}),
    w.follow hf h (A.over u z) = A.over v (hg.monodromy γ z)

theorem represents_path (u : W.base ⁻¹' {x}) (v : W.base ⁻¹' {y})
    (γ : Path.Homotopic.Quotient x y) : ∃ w, W.Represents u v γ w := by
  obtain ⟨γ⟩ := γ
  obtain ⟨w,hw⟩ := W.tracks_path γ.toContinuousMap u.val v.val
    (u.property.trans γ.source.symm) (v.property.trans γ.target.symm)
  refine ⟨w,⟨?_⟩⟩
  intro E Y _ _ f L g e m A hf h hg z
  let δ := hg.liftPath γ.toContinuousMap z.val (γ.source.trans z.property.symm)
  have he := hw A hf h δ (fun k => congrFun (hg.liftPath_lifts ..) k)
  have h₀ : δ 0 = z.val := hg.liftPath_zero ..
  rw [← show A.fiber u.val ⟨δ 0,(congrFun (hg.liftPath_lifts γ.toContinuousMap z.val
    (γ.source.trans z.property.symm)) 0).trans (u.property.trans γ.source.symm).symm⟩ =
    A.over u z from congrArg (A.fiber u.val) (Subtype.ext h₀),he]
  apply congrArg (A.fiber v.val)
  exact Subtype.ext rfl

variable {W} {z : V}

theorem Represents.comp {u : W.base ⁻¹' {x}} {v : W.base ⁻¹' {y}} {d : W.base ⁻¹' {z}}
    {γ : Path.Homotopic.Quotient x y} {δ : Path.Homotopic.Quotient y z}
    {w : Walk s t (W.obj u.val) (W.obj v.val)} {w' : Walk s t (W.obj v.val) (W.obj d.val)}
    (hw : W.Represents u v γ w) (hw' : W.Represents v d δ w') :
    W.Represents u d (γ.trans δ) (w.comp w') := by
  constructor
  intro E Y _ _ f L g e m A hf h hg a
  rw [Walk.follow, hw.apply A hf h hg, hw'.apply A hf h hg, hg.monodromy_trans_apply]

/-- Every arrow above a single point represents the constant path there. -/
theorem represents_link (u v : W.base ⁻¹' {x}) (r : R)
    (hs : s r = W.obj u.val) (ht : t r = W.obj v.val) :
    W.Represents u v (.refl x) (Walk.link r hs ht) := by
  constructor
  intro E Y _ _ f L g e m A hf h hg a
  rw [hg.monodromy_refl]
  apply Subtype.ext
  rw [Walk.follow_link]
  exact A.arrow _ _ _ hs ht _ _ _

end Window

section Labels
variable (D : Deck f a) (he : Equivariant f a s L) (hf : IsCoveringMap f)
    (h : ActionLaws s t e m f L) {x y z : X}

include D he in
/-- Equivariance of mixed transport on the original frame cover. -/
theorem Walk.follow_deck (w : Walk s t x y) (u v : f ⁻¹' {x}) (d : G)
    (hd : a d u.val = v.val) : a d (w.follow hf h u).val = (w.follow hf h v).val := by
  induction w with
  | arrow r =>
    change a d (L r u.val) = L r v.val
    rw [← hd,he r d u.val u.property]
  | comp w w' ih ik => exact ik _ _ (ih _ _ hd)
  | path γ =>
    obtain ⟨γ⟩ := γ
    let lift := hf.liftPath γ.toContinuousMap u.val (γ.source.trans u.property.symm)
    have H : a d ∘ lift = hf.liftPath γ.toContinuousMap v.val (γ.source.trans v.property.symm) := by
      apply (hf.eq_liftPath_iff _).mpr
      refine ⟨(D.cont d).comp lift.continuous,funext fun k => (D.proj _ _).trans ?_,?_⟩
      · exact congrFun (hf.liftPath_lifts ..) k
      · exact (congrArg (a d) (hf.liftPath_zero ..)).trans hd
    exact congrFun H 1

namespace Chains
variable (C C' : Chains f s L b)

theorem label_spec (w : Walk s t x y) :
    a (C.label D he hf h w).val (w.follow hf h (C.point x)).val = C.atPt y :=
  C.close_spec D he _ _ _

/-- Composition before reduction, so the same answer works for every quotient. -/
theorem label_trans (w : Walk s t x y) (w' : Walk s t y z) :
    C.label D he hf h (w.comp w') = C.label D he hf h w' * C.label D he hf h w := by
  have aux := w'.follow_deck D he hf h (w.follow hf h (C.point x)) (C.point y)
    (C.label D he hf h w).val (C.label_spec D he hf h w)
  apply Subtype.ext
  apply D.free ((w.comp w').follow hf h (C.point x)).val
  change a _ _ = a (_ * _) _
  rw [C.label_spec D he hf h,D.mul,Walk.follow,aux,C.label_spec D he hf h]

theorem label_rechain (w : Walk s t x y) :
    C'.label D he hf h w * C.change C' D he x = C.change C' D he y * C.label D he hf h w := by
  have aux := w.follow_deck D he hf h (C.point x) (C'.point x)
    (C.change C' D he x).val (C'.close_spec D he (C.reach x) x (C.proj x))
  apply Subtype.ext
  apply D.free (w.follow hf h (C.point x)).val
  change a (_ * _) _ = a (_ * _) _
  rw [D.mul,aux,C'.label_spec D he hf h,D.mul,C.label_spec D he hf h]
  exact (C'.close_spec D he (C.reach y) y (C.proj y)).symm

end Chains
end Labels

namespace Window
variable {W : Window s t U V} {x y : V} (D : Deck f a) (he : Equivariant f a s L)
    (hf : IsCoveringMap f) (h : ActionLaws s t e m f L) (hg : IsCoveringMap g)
    (A : W.Comparison f L g) (C C' : Chains f s L b)

/-- A representative is chosen only for the definition of the restriction. -/
def travel (W : Window s t U V) (u : W.base ⁻¹' {x}) (v : W.base ⁻¹' {y})
    (γ : Path.Homotopic.Quotient x y) := (W.represents_path u v γ).choose

theorem travel_spec (W : Window s t U V) (u : W.base ⁻¹' {x}) (v : W.base ⁻¹' {y})
    (γ : Path.Homotopic.Quotient x y) : W.Represents u v γ (W.travel u v γ) :=
  (W.represents_path u v γ).choose_spec

include A hg in
/-- Independence of subdivision, local sections and overlap arrows holds
in the original loop group, prior to matrix reduction. -/
theorem label_unique {u : W.base ⁻¹' {x}} {v : W.base ⁻¹' {y}} (γ : Path.Homotopic.Quotient x y)
    {w w' : Walk s t (W.obj u.val) (W.obj v.val)} (hw : W.Represents u v γ w)
    (hw' : W.Represents u v γ w') : C.label D he hf h w = C.label D he hf h w' := by
  have eq : w.follow hf h (C.point (W.obj u.val)) = w'.follow hf h (C.point (W.obj u.val)) := by
    obtain ⟨z,hz⟩ := (A.over u).surjective (C.point (W.obj u.val))
    rw [← hz,hw.apply A hf h hg,hw'.apply A hf h hg]
  apply Subtype.ext
  apply D.free (w.follow hf h (C.point (W.obj u.val))).val
  exact (C.label_spec D he hf h w).trans (eq.symm ▸ (C.label_spec D he hf h w')).symm

namespace Comparison

/-- Restricted monodromy into the based path-and-arrow group. In Mathlib
`γ * δ` traverses `δ` first. The two reversals therefore cancel. -/
def restriction (u : W.base ⁻¹' {x}) : FundamentalGroup V x →* D.loopGroup he b where
  toFun γ := C.label D he hf h (W.travel u u γ.toPath)
  map_one' := by
    let w := W.travel u u (.refl x)
    have hw : W.Represents u u (.refl x) w := W.travel_spec ..
    have hh : W.Represents u u (.refl x) (w.comp w) := by
      simpa using hw.comp hw
    have H := label_unique D he hf h hg A C _ hh hw
    rw [C.label_trans D he hf h] at H
    exact mul_eq_right.mp H
  map_mul' γ δ := by
    refine Eq.trans (label_unique D he hf h hg A C _ (W.travel_spec u u (γ * δ).toPath)
      ((W.travel_spec u u δ.toPath).comp (W.travel_spec u u γ.toPath))) ?_
    exact C.label_trans D he hf h _ _

theorem restriction_eq {u : W.base ⁻¹' {x}} (γ : FundamentalGroup V x)
    {w : Walk s t (W.obj u.val) (W.obj u.val)} (hw : W.Represents u u γ.toPath w) :
    A.restriction D he hf h hg C u γ = C.label D he hf h w :=
  label_unique D he hf h hg A C γ.toPath (W.travel_spec ..) hw

theorem restriction_change (u : W.base ⁻¹' {x}) (γ : FundamentalGroup V x) :
    A.restriction D he hf h hg C' u γ = C.change C' D he (W.obj u.val) *
      A.restriction D he hf h hg C u γ * (C.change C' D he (W.obj u.val))⁻¹ :=
  eq_mul_inv_of_mul_eq (C.label_rechain D he hf h C' (W.travel u u γ.toPath))

/-- The closed transports above two charts intertwine through **any**
arrow between the chosen lifts. -/
theorem restriction_arrow (u v : W.base ⁻¹' {x}) (r : R) (hs : s r = W.obj u.val)
    (ht : t r = W.obj v.val) (γ : FundamentalGroup V x) :
    A.restriction D he hf h hg C v γ * C.label D he hf h (Walk.link r hs ht) =
      C.label D he hf h (Walk.link r hs ht) * A.restriction D he hf h hg C u γ := by
  have hr := represents_link u v r hs ht
  have h₁ : W.Represents u v γ.toPath ((Walk.link r hs ht).comp (W.travel v v γ.toPath)) := by
    simpa using hr.comp (W.travel_spec v v γ.toPath)
  have h₂ : W.Represents u v γ.toPath ((W.travel u u γ.toPath).comp (Walk.link r hs ht)) := by
    simpa using (W.travel_spec u u γ.toPath).comp hr
  have hh := label_unique D he hf h hg A C _ h₁ h₂
  rw [C.label_trans D he hf h,C.label_trans D he hf h] at hh
  exact hh

/-- Two chains and two lifts of a point give conjugate restrictions. -/
theorem conjugate (u v : W.base ⁻¹' {x}) : ∃ d : D.loopGroup he b, ∀ γ,
    A.restriction D he hf h hg C' v γ = d * A.restriction D he hf h hg C u γ * d⁻¹ := by
  obtain ⟨r,hs,ht⟩ := W.overlap _ _ (u.property.trans v.property.symm)
  refine ⟨C.change C' D he (W.obj v.val) * C.label D he hf h (Walk.link r hs ht),fun γ => ?_⟩
  rw [A.restriction_change D he hf h hg C C',
    eq_mul_inv_of_mul_eq (A.restriction_arrow D he hf h hg C u v r hs ht γ),mul_inv_rev]
  simp only [mul_assoc]

/-- The subgroup of the fundamental group is unchanged. No normality of
the restricted image inside the finite group is required. -/
theorem restriction_ker (q : FiniteImage (D.loopGroup he b)) (u v : W.base ⁻¹' {x}) :
    (q.map.comp (A.restriction D he hf h hg C' v)).ker =
      (q.map.comp (A.restriction D he hf h hg C u)).ker := by
  obtain ⟨d,hd⟩ := A.conjugate D he hf h hg C C' u v
  ext γ
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply,hd,map_mul,map_inv,conj_eq_one_iff]

variable {q : FiniteImage (D.loopGroup he b)} (F : SheetFrame f s a L b q π l)
    (hπ : IsCoveringMap π) (k : ActionLaws s t e m π l) (P : W.Comparison π l p)
    (hp : IsCoveringMap p)

/-- Sheet coordinates on the actual cover of `V` above `x`. -/
def sheets (u : W.base ⁻¹' {x}) : q.carrier ≃ (p ⁻¹' {x}) :=
  (C.coords D he F (W.obj u.val)).trans (P.over u).symm

omit [TopologicalSpace R] in
theorem sheets_change (u : W.base ⁻¹' {x}) (c : q.carrier) :
    P.sheets D he C F u c =
      P.sheets D he C' F u (q.map (C.change C' D he (W.obj u.val)) * c) :=
  congrArg (P.over u).symm (C.coords_change C' D he F _ _)

include hπ k hp in
theorem sheets_arrow (u v : W.base ⁻¹' {x}) (r : R) (hs : s r = W.obj u.val)
    (ht : t r = W.obj v.val) (c : q.carrier) :
    P.sheets D he C F u c =
      P.sheets D he C F v (q.map (C.label D he hf h (Walk.link r hs ht)) * c) := by
  have H := (represents_link u v r hs ht).apply P hπ k hp (P.sheets D he C F u c)
  rw [hp.monodromy_refl] at H
  apply (P.over v).injective
  simp only [sheets,Equiv.trans_apply,Equiv.apply_symm_apply,id_eq] at H ⊢
  rw [← H,C.follow_coords D he hf h F hπ k]

include hπ k in
/-- The formula holds on the entire fibre. In particular it does not
require transitivity of the action restricted to the open stratum. -/
theorem monodromy (u : W.base ⁻¹' {x}) (γ : FundamentalGroup V x) (c : q.carrier) :
    hp.monodromyPerm x γ (P.sheets D he C F u c) =
      P.sheets D he C F u (q.map (A.restriction D he hf h hg C u γ) * c) := by
  have H := (W.travel_spec u u γ.toPath).apply P hπ k hp (P.sheets D he C F u c)
  apply (P.over u).injective
  change P.over u (hp.monodromy γ.toPath _) = _
  rw [← H]
  simp only [sheets,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact C.follow_coords D he hf h F hπ k _ _

end Comparison
end Window

/-- A left translation fixes a coordinate precisely when its multiplier is one. -/
private theorem stabilizer_of_left {H Q S : Type} [Group H] [Group Q] [MulAction H S]
    (φ : H →* Q) (d : Q ≃ S) (hd : ∀ γ c, γ • d c = d (φ γ * c)) (z : S) :
    MulAction.stabilizer H z = φ.ker := by
  obtain ⟨c,rfl⟩ := d.surjective z
  ext γ
  change γ • d c = d c ↔ φ γ = 1
  rw [hd,d.injective.eq_iff,mul_eq_right]

namespace Window.Comparison
variable {W : Window s t U V} {x : V} (D : Deck f a) (he : Equivariant f a s L)
    (hf : IsCoveringMap f) (h : ActionLaws s t e m f L) (hg : IsCoveringMap g)
    (A : W.Comparison f L g) (C : Chains f s L b)
    {q : FiniteImage (D.loopGroup he b)} (F : SheetFrame f s a L b q π l)
    (hπ : IsCoveringMap π) (k : ActionLaws s t e m π l)

/-- The action on the finite atlas fibre, before a descent to `V` is supplied. -/
@[instance_reducible] def atlasAction (u : W.base ⁻¹' {x}) : MulAction (FundamentalGroup V x) (π ⁻¹' {W.obj u.val}) :=
  let d := C.coords D he F (W.obj u.val)
  let φ := q.map.comp (A.restriction D he hf h hg C u)
  { smul := fun γ z => d (φ γ * d.symm z)
    one_smul := fun z => by
      change d (φ 1 * d.symm z) = z
      rw [map_one,one_mul,Equiv.apply_symm_apply]
    mul_smul := fun γ δ z => by
      change d (φ (γ * δ) * d.symm z) = d (φ γ * d.symm (d (φ δ * d.symm z)))
      rw [map_mul φ,mul_assoc,Equiv.symm_apply_apply] }

theorem atlas_coords (u : W.base ⁻¹' {x}) (γ : FundamentalGroup V x) (c : q.carrier) :
    (A.atlasAction D he hf h hg C F u).smul γ (C.coords D he F (W.obj u.val) c) =
      C.coords D he F (W.obj u.val) (q.map (A.restriction D he hf h hg C u γ) * c) := by
  let d := C.coords D he F (W.obj u.val)
  change d (q.map (A.restriction D he hf h hg C u γ) * d.symm (d c)) = _
  rw [Equiv.symm_apply_apply]

/-- This is literally transport along *any* lift of the loop by paths and
arrows. The right hand side is independent of chains and coordinates. -/
theorem atlas_transport (u : W.base ⁻¹' {x}) (γ : FundamentalGroup V x)
    {w : Walk s t (W.obj u.val) (W.obj u.val)} (hw : W.Represents u u γ.toPath w)
    (z : π ⁻¹' {W.obj u.val}) :
    letI := A.atlasAction D he hf h hg C F u
    γ • z = w.follow hπ k z := by
  obtain ⟨c,rfl⟩ := (C.coords D he F (W.obj u.val)).surjective z
  exact (A.atlas_coords D he hf h hg C F u γ c).trans (by
    rw [A.restriction_eq D he hf h hg C γ hw,C.follow_coords D he hf h F hπ k])

/-- Actual arrows intertwine the two actions even without a descended cover. -/
theorem atlas_arrow (u v : W.base ⁻¹' {x}) (r : R) (hs : s r = W.obj u.val)
    (ht : t r = W.obj v.val) (γ : FundamentalGroup V x) (z : π ⁻¹' {W.obj u.val}) :
    (Walk.link r hs ht).follow hπ k ((A.atlasAction D he hf h hg C F u).smul γ z) =
      (A.atlasAction D he hf h hg C F v).smul γ ((Walk.link r hs ht).follow hπ k z) := by
  obtain ⟨c,rfl⟩ := (C.coords D he F (W.obj u.val)).surjective z
  rw [A.atlas_coords D he hf h hg C F u, C.follow_coords D he hf h F hπ k,
    C.follow_coords D he hf h F hπ k, A.atlas_coords D he hf h hg C F v,
    ← mul_assoc,← mul_assoc,← map_mul,← map_mul,A.restriction_arrow D he hf h hg C u v r hs ht γ]

/-- Both conclusions hold directly on the finite atlas model. -/
theorem atlas_orbits (u : W.base ⁻¹' {x}) (z : π ⁻¹' {W.obj u.val}) :
    letI := A.atlasAction D he hf h hg C F u
    let φ := q.map.comp (A.restriction D he hf h hg C u)
    MulAction.stabilizer (FundamentalGroup V x) z = φ.ker ∧
      (MulAction.orbit (FundamentalGroup V x) z).ncard = Nat.card φ.range := by
  let := A.atlasAction D he hf h hg C F u
  let φ := q.map.comp (A.restriction D he hf h hg C u)
  let d := C.coords D he F (W.obj u.val)
  have st := stabilizer_of_left φ d (A.atlas_coords D he hf h hg C F u) z
  exact ⟨st,by rw [← MulAction.index_stabilizer,st,Subgroup.index_ker]⟩

end Window.Comparison

section Components
variable {x : V} (hp : IsCoveringMap p)

/-- The image of the based fundamental group upstairs, with endpoint
identification, is the actual point stabilizer downstairs. -/
theorem range_eq_stabilizer (z : p ⁻¹' {x}) :
    letI := hp.fundamentalGroupMulAction x
    (FundamentalGroup.mapOfEq ⟨p,hp.continuous⟩ (show p z.val = x from z.property)).range =
      MulAction.stabilizer (FundamentalGroup V x) z := by
  let := hp.fundamentalGroupMulAction x
  ext γ
  change _ ↔ hp.monodromyPerm x γ z = z
  rw [← closedLift_iff]
  constructor
  · rintro ⟨δ,rfl⟩
    refine ⟨δ.toPath,?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    simp
  · rintro ⟨δ,hδ⟩
    refine ⟨FundamentalGroup.fromPath δ,?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    change (δ.map ⟨p,hp.continuous⟩).cast _ _ = γ.toPath
    rw [hδ]
    simp

/-- This relates the abstract orbit to a path component in the total
space without any connectedness assumption on the base or cover. -/
theorem orbit_eq_joined (z : p ⁻¹' {x}) :
    letI := hp.fundamentalGroupMulAction x
    MulAction.orbit (FundamentalGroup V x) z = {w : p ⁻¹' {x} | Joined z.val w.val} := by
  let := hp.fundamentalGroupMulAction x
  ext w
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ,rfl⟩
    obtain ⟨δ⟩ := hp.liftPathQuotient γ.toPath z
    exact ⟨δ⟩
  · rintro ⟨δ⟩
    let r : Path.Homotopic.Quotient z.val w.val := .mk δ
    let γ := (r.map ⟨p,hp.continuous⟩).cast z.property.symm w.property.symm
    refine ⟨FundamentalGroup.fromPath γ,?_⟩
    change hp.monodromy γ z = w
    exact hp.monodromy_eq_of_map_eq r (by simp [γ])

/-- The subgroup, the pointwise stabilizer and the size of every orbit
are computed using the same homomorphism. -/
structure BranchProfile {Q : Type} [Group Q] (φ : FundamentalGroup V x →* Q) : Prop where
  stabilizer : letI := hp.fundamentalGroupMulAction x
               ∀ z : p ⁻¹' {x}, MulAction.stabilizer (FundamentalGroup V x) z = φ.ker
  degree : letI := hp.fundamentalGroupMulAction x
           ∀ z : p ⁻¹' {x}, (MulAction.orbit (FundamentalGroup V x) z).ncard = Nat.card φ.range
  upstairs : ∀ z : p ⁻¹' {x},
    (FundamentalGroup.mapOfEq ⟨p,hp.continuous⟩ (show p z.val = x from z.property)).range = φ.ker
  kernel : (hp.monodromyPerm x).ker = φ.ker

namespace Window.Comparison
variable {W : Window s t U V} (D : Deck f a) (he : Equivariant f a s L)
    (hf : IsCoveringMap f) (h : ActionLaws s t e m f L) (hg : IsCoveringMap g)
    (A : W.Comparison f L g) (C : Chains f s L b)
    {q : FiniteImage (D.loopGroup he b)} (F : SheetFrame f s a L b q π l)
    (hπ : IsCoveringMap π) (k : ActionLaws s t e m π l) (P : W.Comparison π l p)

include F P hπ k in
/-- §4.3: all sheets of the descended cover have exactly the same subgroup
of `π₁(V,x)`, including sheets lying on different connected components. -/
theorem branches (u : W.base ⁻¹' {x}) :
    BranchProfile hp (q.map.comp (A.restriction D he hf h hg C u)) := by
  let := hp.fundamentalGroupMulAction x
  let φ := q.map.comp (A.restriction D he hf h hg C u)
  have st (z : p ⁻¹' {x}) : MulAction.stabilizer (FundamentalGroup V x) z = φ.ker :=
    stabilizer_of_left φ (P.sheets D he C F u) (A.monodromy D he hf h hg C F hπ k P hp u) z
  refine ⟨st,fun z => ?_,fun z => (range_eq_stabilizer hp z).trans (st z),?_⟩
  · rw [← MulAction.index_stabilizer,st,Subgroup.index_ker]
  · ext γ
    constructor
    · intro hγ
      rw [← st (P.sheets D he C F u 1)]
      exact DFunLike.congr_fun (show hp.monodromyPerm x γ = 1 from hγ) _
    · intro hγ
      apply Equiv.ext
      intro z
      exact (show γ ∈ MulAction.stabilizer (FundamentalGroup V x) z by rw [st]; exact hγ)

end Window.Comparison

variable [LocallyPathConnectedSpace V]

include hp in
private theorem locallyPathConnected_total : LocallyPathConnectedSpace Z := by
  choose d hd _ using hp.isLocalHomeomorph
  let : ∀ i, LocallyPathConnectedSpace (d i).source := fun i => by
    have := (d i).open_target.locallyPathConnectedSpace
    exact (d i).toHomeomorphSourceTarget.symm.locallyPathConnectedSpace
  let j : (Σ i, (d i).source) → Z := fun z => z.2.val
  have hj : IsOpenMap j := isOpenMap_sigma.mpr fun i => (d i).open_source.isOpenEmbedding_subtypeVal.isOpenMap
  exact (hj.isQuotientMap (continuous_sigma_iff.mpr fun _ => continuous_subtype_val)
    (fun z => ⟨⟨z,z,hd z⟩,rfl⟩)).locallyPathConnectedSpace

theorem orbit_eq_component (z : p ⁻¹' {x}) :
    letI := hp.fundamentalGroupMulAction x
    MulAction.orbit (FundamentalGroup V x) z =
      {w : p ⁻¹' {x} | ConnectedComponents.mk w.val = ConnectedComponents.mk z.val} := by
  let := hp.fundamentalGroupMulAction x
  have := locallyPathConnected_total hp
  rw [orbit_eq_joined hp]
  ext w
  simp only [mem_ofPred_eq,ConnectedComponents.coe_eq_coe,connectedComponent_eq_iff_joined]
  exact ⟨Joined.symm,Joined.symm⟩

include hp in
/-- Each connected component meets the indicated fibre. -/
theorem component_onto [ConnectedSpace V] (x : V) :
    Function.Surjective (fun z : p ⁻¹' {x} => ConnectedComponents.mk z.val) := by
  have := locallyPathConnected_total hp
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := V)
  intro c
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨γ⟩ := PathConnectedSpace.joined (p y) x
  let z : p ⁻¹' {p y} := ⟨y,rfl⟩
  obtain ⟨δ⟩ := hp.liftPathQuotient (.mk γ) z
  exact ⟨hp.monodromy (.mk γ) z,ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq_iff_joined _ _ |>.mpr
    (Joined.symm ⟨δ⟩))⟩

namespace BranchProfile
variable {hp} {Q : Type} [Group Q] {φ : FundamentalGroup V x →* Q} (H : BranchProfile hp φ)

include H in
/-- Degree on an arbitrary connected component of the actual total space. -/
theorem component_degree [ConnectedSpace V] (c : ConnectedComponents Z) :
    {w : p ⁻¹' {x} | ConnectedComponents.mk w.val = c}.ncard = Nat.card φ.range := by
  obtain ⟨z,rfl⟩ := component_onto hp x c
  rw [← orbit_eq_component hp z]
  exact H.degree z

include H in
/-- Count components without any connectedness assumption upstairs. -/
theorem component_count [ConnectedSpace V] [Finite Q] (d : Q ≃ (p ⁻¹' {x})) :
    Finite (ConnectedComponents Z) ∧ Nat.card (ConnectedComponents Z) = φ.range.index := by
  have : Finite (p ⁻¹' {x}) := Finite.of_surjective d d.surjective
  have hfin := Finite.of_surjective _ (component_onto hp x)
  refine ⟨hfin,?_⟩
  let : Fintype (ConnectedComponents Z) := Fintype.ofFinite _
  let j : (p ⁻¹' {x}) → ConnectedComponents Z := fun z => ConnectedComponents.mk z.val
  have hcard (c : ConnectedComponents Z) : Nat.card {z // j z = c} = Nat.card φ.range :=
    (Nat.card_coe_set_eq {z | j z = c}).trans (H.component_degree c)
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := φ.range))
  rw [Subgroup.index_mul_card, Nat.card_congr d,← Nat.card_congr (Equiv.sigmaFiberEquiv j),
    Nat.card_sigma]
  simp only [hcard,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

end BranchProfile
end Components

/-- The test works on every sheet, including a sheet on any other component. -/
theorem BranchProfile.closedLift_iff {x : V} {hp : IsCoveringMap p} {Q : Type} [Group Q]
    {φ : FundamentalGroup V x →* Q} (H : BranchProfile hp φ)
    (γ : FundamentalGroup V x) (z : p ⁻¹' {x}) : ClosedLift hp γ z ↔ φ γ = 1 := by
  let := hp.fundamentalGroupMulAction x
  rw [Q478.Cover.BoundaryInertia.closedLift_iff]
  change γ ∈ MulAction.stabilizer (FundamentalGroup V x) z ↔ _
  rw [H.stabilizer]
  rfl

namespace Window.Comparison
variable {W : Window s t U V} {x : V} (D : Deck f a) (he : Equivariant f a s L)
    (hf : IsCoveringMap f) (h : ActionLaws s t e m f L) (hg : IsCoveringMap g)
    (A : W.Comparison f L g) (C C' : Chains f s L b)

/-- The unreduced restriction detects the actual frame monodromy on `V`.
Even the initial frame need not be a chosen endpoint of a chain. -/
theorem original_closedLift (u : W.base ⁻¹' {x}) (γ : FundamentalGroup V x) (y : g ⁻¹' {x}) :
    ClosedLift hg γ y ↔ A.restriction D he hf h hg C u γ = 1 := by
  let w := W.travel u u γ.toPath
  let v := C.point (W.obj u.val)
  obtain ⟨d,hd⟩ := D.fibre v.val (A.over u y).val (v.property.trans (A.over u y).property.symm)
  have hw := w.follow_deck D he hf h v (A.over u y) d hd
  rw [show w.follow hf h (A.over u y) = A.over u (hg.monodromyPerm x γ y) from
    (W.travel_spec ..).apply A hf h hg y] at hw
  have hr : a (A.restriction D he hf h hg C u γ).val (w.follow hf h v).val = v.val :=
    C.label_spec D he hf h w
  have eq : a d (w.follow hf h v).val = a d v.val ↔ (w.follow hf h v).val = v.val := by
    constructor
    · intro h'
      simpa only [← D.mul,inv_mul_cancel,D.one] using congrArg (a d⁻¹) h'
    · exact congrArg (a d)
  rw [closedLift_iff, ← (A.over u).injective.eq_iff, ← Subtype.val_injective.eq_iff,
    ← hw, ← hd,eq]
  constructor
  · intro H
    apply Subtype.ext
    apply D.free (w.follow hf h v).val
    dsimp only
    rw [hr,Subgroup.coe_one,D.one,H]
  · intro H
    rw [H,Subgroup.coe_one,D.one] at hr
    exact hr

variable {I : Type} {n : I → ℕ} {x₀ : I → V} (u v : ∀ i, W.base ⁻¹' {x₀ i})
    (γ : (i : I) → Fin (n i) → FundamentalGroup V (x₀ i))
    {q : FiniteImage (D.loopGroup he b)} {M : ℕ} {T : Set (D.loopGroup he b)}

/-- All meridians in a chart use one homomorphism into the full group. -/
def meridians (i : I) (j : Fin (n i)) : D.loopGroup he b :=
  A.restriction D he hf h hg C (u i) (γ i j)

/-- The very same reduction works after changing both the chains and
all lifts of boundary base points independently. -/
theorem boundary_rechain (red : BoundaryReduction (A.meridians D he hf h hg C u γ) M T q) :
    BoundaryReduction (A.meridians D he hf h hg C' v γ) M T q := by
  choose d hd using fun i => A.conjugate D he hf h hg C C' (u i) (v i)
  unfold meridians
  simp only [hd]
  exact red.conjugate d

variable (F : SheetFrame f s a L b q π l) (hπ : IsCoveringMap π)
    (k : ActionLaws s t e m π l) (P : W.Comparison π l p) (hp : IsCoveringMap p)

include F hπ k P in
/-- Short products, and all powers of torsion products, close on a sheet of
`V` exactly when they close on an original frame of `V`. -/
theorem closed_word (red : BoundaryReduction (A.meridians D he hf h hg C u γ) M T q)
    (i : I) (t : Fin (n i) → ℕ) (ht : ∀ j, t j < M) (r : ℕ)
    (hr : r ≤ M ∨ IsOfFinOrder (word (A.meridians D he hf h hg C u γ i) t))
    (z : p ⁻¹' {x₀ i}) (y : g ⁻¹' {x₀ i}) :
    ClosedLift hp (word (γ i) t ^ r) z ↔ ClosedLift hg (word (γ i) t ^ r) y := by
  have H := A.branches hp D he hf h hg C F hπ k P (u i)
  rw [H.closedLift_iff, A.original_closedLift D he hf h hg C (u i),MonoidHom.comp_apply,
    map_pow (A.restriction D he hf h hg C (u i)),map_word]
  have hfix := (red.inertia i t ht).fixed_iff hr 1 1
  simp only [one_mul,inv_one,mul_one] at hfix
  exact hfix

/-- Supply the existing inertia interface directly from a loop upstairs
and its projection to a local word on `V`. -/
def meridianLift (i : I) (t : Fin (n i) → ℕ) (r : ℕ) {d : ℕ} (hle : (∑ j, t j) * r ≤ d)
    (z : p ⁻¹' {x₀ i}) (δ : FundamentalGroup Z z.val)
    (hδ : FundamentalGroup.mapOfEq ⟨p,hp.continuous⟩ (show p z.val = x₀ i from z.property) δ =
      word (γ i) t ^ r) : MeridianLift (A.meridians D he hf h hg C u γ) q hp d where
  c := i
  a := t
  e := r
  le := hle
  x := x₀ i
  L := γ i
  F := (P.sheets D he C F (u i)).symm
  g := 1
  equivariant j w := by
    obtain ⟨c,rfl⟩ := (P.sheets D he C F (u i)).surjective w
    rw [A.monodromy D he hf h hg C F hπ k P hp (u i)]
    simp only [Equiv.symm_apply_apply,one_mul,inv_one,mul_one,meridians]
  closed := by
    refine ⟨z,?_⟩
    rw [← hδ,closedLift_iff]
    let := hp.fundamentalGroupMulAction (x₀ i)
    change _ ∈ MulAction.stabilizer (FundamentalGroup V (x₀ i)) z
    rw [← range_eq_stabilizer hp z]
    exact ⟨δ,rfl⟩

include F hπ k P in
/-- No commutation or smallness of the multiplicities is needed. Nontriviality
is tested on an actual frame of the original cover. -/
theorem depth (red : BoundaryReduction (A.meridians D he hf h hg C u γ) M T q)
    (i : I) (t : Fin (n i) → ℕ) (r : ℕ) (z : p ⁻¹' {x₀ i}) (δ : FundamentalGroup Z z.val)
    (hδ : FundamentalGroup.mapOfEq ⟨p,hp.continuous⟩ (show p z.val = x₀ i from z.property) δ =
      word (γ i) t ^ r) (y : g ⁻¹' {x₀ i}) (hn : ¬ ClosedLift hg (word (γ i) t ^ r) y) :
    M ≤ (∑ j, t j) * r := by
  rw [A.original_closedLift D he hf h hg C (u i),map_pow,map_word] at hn
  exact (A.meridianLift D he hf h hg C u γ F hπ k P hp i t r le_rfl z δ hδ).depth red.inertia hn

end Window.Comparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech

namespace ComplexAtlas
variable {S : Scheme.{0}} {A : Atlas S} (J : ComplexAtlas A)
    {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E}

set_option maxHeartbeats 6500000 in
/-- Choose the quotient from meridians of `V` itself. The same algebraic model
works for every choice of chains and every lift of the boundary points. On
any descent of this model the kernel and degree refer to actual monodromy. -/
theorem ret_window_action [IsAffine A.U]
    {M : Type} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    [TopologicalSpace (M ≃ₗ[ℝ] M)] [DiscreteTopology (M ≃ₗ[ℝ] M)]
    {a : (M ≃ₗ[ℝ] M) → E → E} (D : Deck f a) (he : Equivariant f a J.source L)
    (hn : ∀ x : A.U, IsDomain (A.U.Os x) ∧ IsIntegrallyClosed (A.U.Os x))
    (hf : IsCoveringMap f) (hsurj : Function.Surjective f) (h : J.Laws f L)
    (hsat : ∀ B : Set J.obj.ratPt, IsClopen B → (∀ r, J.source r ∈ B ↔ J.target r ∈ B) →
      B.Nonempty → B = univ) (b : E)
    {W : Window J.source J.target U V} (Δ : W.Comparison f L g) (hg : IsCoveringMap g)
    {I : Type} [Finite I] {n : I → ℕ} (x : I → V)
    (γ : (i : I) → Fin (n i) → FundamentalGroup V (x i))
    (m : ℕ) (T : Set (D.loopGroup he b)) (hT : T.Finite) :
    Nonempty (Chains f J.source L b) ∧
    ∃ (q : FiniteImage (D.loopGroup he b)) (N : J.ActionModel f a L b q),
      (∀ C (u : ∀ i, W.base ⁻¹' {x i}),
        BoundaryReduction (Δ.meridians D he hf h hg C u γ) m T q) ∧
      ∀ {Z : Type} [TopologicalSpace Z] {p : Z → V} (hp : IsCoveringMap p),
        W.Comparison N.cover.pt N.act p → ∀ C {y : V} (v : W.base ⁻¹' {y}),
        BranchProfile hp (q.map.comp (Δ.restriction D he hf h hg C v)) := by
  have := ret_ratPt_locallyPathConnected J.obj
  have hc : Continuous (fun z : {z : J.arr.ratPt × E // f z.2 = J.source z.1} =>
      L z.val.1 z.val.2) := h.continuous.comp (continuous_subtype_val.subtype_mk
        (fun z => z.property.symm))
  have ht : ∀ r z, f z = J.source r → f (L r z) = J.target r :=
    fun r z hz => h.target r z hz.symm
  choose w hw hr using D.reachable_over he hf hsurj ht hsat b
  let C : Chains f J.source L b := ⟨w,hw,hr⟩
  choose v hv using fun i => W.onto (x i)
  let u : ∀ i, W.base ⁻¹' {x i} := fun i => ⟨v i,hv i⟩
  have hfg := D.ret_loopGroup_fg (T := J.arr) he hf hsurj (J.src.continuous_pt _) hc b
  obtain ⟨q,hq⟩ := reduce_image _ hfg (complexMatrix M) (complexMatrix_injective M)
    (Δ.meridians D he hf h hg C u γ) m T hT
  let : TopologicalSpace q.carrier := ⊥
  let : DiscreteTopology q.carrier := ⟨rfl⟩
  obtain ⟨N⟩ := J.action_of_ret h (D.ret_model_of_image (src := J.src) (tgt := J.tgt)
    he hn hf hsurj ht hc hsat b q)
  refine ⟨⟨C⟩,q,N,fun C' v' => Δ.boundary_rechain D he hf h hg C C' u v' γ hq,?_⟩
  intro Z _ p hp P C' y v'
  exact Δ.branches hp D he hf h hg C' N.frame N.covering N.laws P v'

end ComplexAtlas

#print axioms Window.represents_path
#print axioms Window.label_unique
#print axioms Window.Comparison.restriction
#print axioms Window.Comparison.restriction_ker
#print axioms Window.Comparison.atlas_transport
#print axioms Window.Comparison.atlas_arrow
#print axioms Window.Comparison.atlas_orbits
#print axioms Window.Comparison.sheets_change
#print axioms Window.Comparison.sheets_arrow
#print axioms Window.Comparison.monodromy
#print axioms Window.Comparison.branches
#print axioms orbit_eq_component
#print axioms BranchProfile.component_degree
#print axioms BranchProfile.component_count
#print axioms Window.Comparison.boundary_rechain
#print axioms Window.Comparison.closed_word
#print axioms Window.Comparison.meridianLift
#print axioms Window.Comparison.depth
#print axioms ComplexAtlas.ret_window_action

end Positive.PathGeneration
end
