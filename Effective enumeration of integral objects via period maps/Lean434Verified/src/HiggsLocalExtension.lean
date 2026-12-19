import HiggsLocalMonodromy

/-! # §4.3. Extending the frame covering at a mixed crossing

Pull the actual covering back along the slice with the filled coordinates
held constant. Compare on the punctured product by parallel transport.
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
open LogPullback Q478.Twelve.PeriodFrames Q478.Hodge
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
attribute [local instance] discreteGL discreteGL_spec FinitePatch.irr FinitePatch.sm
  SelectedFrame.Restriction.top

namespace LocalFrames
variable {X V B : Type} [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace B]
    {v : V → X} {b : B}

/-- Total space of the pullback with its subspace topology. -/
abbrev Total (v : V → X) (d : C(B,X)) := {p : B × V // v p.2 = d p.1}

def proj (v : V → X) (d : C(B,X)) (a : Total v d) : B := a.val.1

/-- Pullback of a covering, allowing empty fibres. -/
theorem proj_cover (hv : IsCoveringMap v) (d : C(B,X)) : IsCoveringMap (proj v d) := by
  intro z
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := v ⁻¹' {d z})
  obtain ⟨dis,U,hz,hU,_,H,hH⟩ := hv (d z)
  let W := d ⁻¹' U
  let A := (proj v d) ⁻¹' W
  let down (a : A) : v ⁻¹' U := ⟨a.val.val.2,by
    change v a.val.val.2 ∈ U
    rw [a.val.property]
    exact a.property⟩
  let up (w : W × (v ⁻¹' {d z})) : U × (v ⁻¹' {d z}) := (⟨d w.1.val,w.1.property⟩,w.2)
  have eq (w : W × (v ⁻¹' {d z})) : v (H.symm (up w)).val = d w.1.val := by
    calc
      v (H.symm (up w)).val = (H (H.symm (up w))).1.1 := (hH _).symm
      _ = d w.1.val := by rw [H.apply_symm_apply]
  let f (a : A) : W × (v ⁻¹' {d z}) := (⟨a.val.val.1,a.property⟩,(H (down a)).2)
  let g (w : W × (v ⁻¹' {d z})) : A := ⟨⟨(w.1.val,(H.symm (up w)).val),eq w⟩,w.1.property⟩
  have lf : Function.LeftInverse g f := by
    intro a
    have h : up (f a) = H (down a) := Prod.ext (Subtype.ext
      (a.val.property.symm.trans (hH (down a)).symm)) rfl
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (congrArg Subtype.val
      ((congrArg H.symm h).trans (H.symm_apply_apply (down a))))))
  have rg : Function.RightInverse g f := by
    intro w
    change (w.1, (H (H.symm (up w))).2) = w
    rw [H.apply_symm_apply]
  have hd : Continuous down := by unfold down; fun_prop
  have hu : Continuous up := by unfold up; fun_prop
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have hW := hU.preimage d.continuous
  exact ⟨dis,W,hz,hW,hW.preimage continuous_subtype_val.fst,⟨⟨f,g,lf,rg⟩,cf,cg⟩,fun _ => rfl⟩

/-- Transport of frames along a path in the parameter space. -/
def move (hv : IsCoveringMap v) (d : C(B,X)) {y z : B} (q : Path y z) :
    (v ⁻¹' {d y}) → (v ⁻¹' {d z}) := hv.monodromy (.mk (q.map d.continuous))

theorem move_trans (hv : IsCoveringMap v) (d : C(B,X)) {x y z : B} (p : Path x y)
    (q : Path y z) (u : v ⁻¹' {d x}) :
    move hv d (p.trans q) u = move hv d q (move hv d p u) := by
  unfold move
  rw [Path.map_trans,Path.Homotopic.Quotient.mk_trans,hv.monodromy_trans_apply]

theorem move_refl (hv : IsCoveringMap v) (d : C(B,X)) {z : B} (u : v ⁻¹' {d z}) :
    move hv d (Path.refl z) u = u := by
  change hv.monodromy (.refl (d z)) u = u
  rw [hv.monodromy_refl]; rfl

theorem move_back (hv : IsCoveringMap v) (d : C(B,X)) {x y : B} (p : Path x y)
    (u : v ⁻¹' {d x}) : move hv d p.symm (move hv d p u) = u := by
  rw [← move_trans,move,Path.map_trans,← Path.map_symm,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.trans_symm,hv.monodromy_refl]
  rfl

/-- In a local inverse chart the endpoint of transport is evaluation of the chart. -/
private theorem move_chart (hv : IsCoveringMap v) (d : C(B,X)) {y z : B} (q : Path y z)
    (u : v ⁻¹' {d y})
    (hq : ∀ t, d (q t) ∈ (hv.isLocalHomeomorph.localInverseAt u.val).source) :
    (move hv d q u).val = hv.isLocalHomeomorph.localInverseAt u.val (d z) := by
  let e := hv.isLocalHomeomorph.localInverseAt u.val
  have he : e (d y) = u.val := by
    calc
      e (d y) = e (v u.val) := congrArg e u.property.symm
      _ = u.val := hv.isLocalHomeomorph.localInverseAt_apply_self
  have hend : d z ∈ e.source := q.target ▸ hq 1
  let w : v ⁻¹' {d z} := ⟨e (d z),hv.isLocalHomeomorph.apply_localInverseAt_of_mem hend⟩
  let lift : Path u.val w.val :=
    { toFun := fun t => e (d (q t))
      continuous_toFun := e.continuousOn.comp_continuous (d.continuous.comp q.continuous) hq
      source' := by rw [q.source]; exact he
      target' := by change e (d (q 1)) = e (d z); rw [q.target] }
  suffices move hv d q u = w from congrArg Subtype.val this
  apply hv.monodromy_eq_of_map_eq (.mk lift)
  exact congrArg Path.Homotopic.Quotient.mk (show lift.map hv.continuous =
      (q.map d.continuous).cast u.property w.property from
    Path.ext (funext fun t => hv.isLocalHomeomorph.apply_localInverseAt_of_mem (hq t)))

private theorem chart_nhds (hv : IsCoveringMap v) (d : C(B,X)) {y : B}
    (u : v ⁻¹' {d y}) : d ⁻¹' (hv.isLocalHomeomorph.localInverseAt u.val).source ∈ 𝓝 y := by
  exact (d.continuous.continuousAt (x := y)).preimage_mem_nhds
    ((hv.isLocalHomeomorph.localInverseAt u.val).open_source.mem_nhds <| by
      have hh : v u.val ∈ (hv.isLocalHomeomorph.localInverseAt u.val).source :=
        hv.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := u.val)
      have hxy : v u.val = d y := u.property
      exact Eq.mp (congrArg (fun x : X =>
        x ∈ (hv.isLocalHomeomorph.localInverseAt u.val).source) hxy) hh)

/-- Equivariance for paths already implies continuity on the total spaces. -/
private theorem continuous_over [LocallyPathConnectedSpace B] (hv : IsCoveringMap v)
    (d g : C(B,X)) (F : ∀ y, (v ⁻¹' {d y}) ≃ (v ⁻¹' {g y}))
    (natur : ∀ {y z : B} (p : Path y z) u, F z (move hv d p u) = move hv g p (F y u)) :
    Continuous (fun a : Total v d => (F a.val.1 ⟨a.val.2,a.property⟩).val) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let y := a.val.1
  let u : v ⁻¹' {d y} := ⟨a.val.2,a.property⟩
  let w := F y u
  let e := hv.isLocalHomeomorph.localInverseAt u.val
  let e' := hv.isLocalHomeomorph.localInverseAt w.val
  let W := d ⁻¹' e.source ∩ g ⁻¹' e'.source
  have hW : W ∈ 𝓝 y := inter_mem (chart_nhds hv d u) (chart_nhds hv g w)
  have hp : Continuous (proj v d) := continuous_subtype_val.fst
  have hu : u.val ∈ e.target := hv.isLocalHomeomorph.self_mem_localInverseAt_target
  have hw : g y ∈ e'.source := by
    have hh : v w.val ∈ e'.source :=
      hv.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := w.val)
    exact Eq.mp (congrArg (fun x : X => x ∈ e'.source) w.property) hh
  have hg : ContinuousAt (fun a : Total v d => g a.val.1) a :=
    (g.continuous.comp hp).continuousAt
  have hc : ContinuousAt (fun a : Total v d => e' (g a.val.1)) a := by
    change ContinuousAt (e' ∘ fun a : Total v d => g a.val.1) a
    exact ContinuousAt.comp' (f := fun a : Total v d => g a.val.1) (g := e')
      (x := a) (e'.continuousAt hw) hg
  apply hc.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt (x := a) (pathComponentIn_mem_nhds hW),
    (show Continuous (fun a : Total v d => a.val.2) from continuous_subtype_val.snd).continuousAt
      (x := a) (e.open_target.mem_nhds hu)] with a' ha' ha''
  obtain ⟨q,hq⟩ : JoinedIn W y a'.val.1 := ha'
  have heq : move hv d q u = ⟨a'.val.2,a'.property⟩ := by
    apply Subtype.ext
    rw [move_chart hv d q u (fun t => (hq t).1)]
    exact (congrArg e a'.property.symm).trans
      ((congrArg e (congrFun (hv.isLocalHomeomorph.localInverseAt_symm u.val) a'.val.2).symm).trans
        (e.right_inv ha''))
  exact (congrArg Subtype.val ((congrArg (F _) heq.symm).trans (natur q u))).trans
    (move_chart hv g q w (fun t => (hq t).2))

/-- Monodromy intertwiners at one point give isomorphisms of pullback covers.
No connectedness or nonemptiness of a fibre is needed. -/
theorem compare [PathConnectedSpace B] [LocallyPathConnectedSpace B] (hv : IsCoveringMap v)
    (d g : C(B,X)) (i : (v ⁻¹' {d b}) ≃ (v ⁻¹' {g b}))
    (loops : ∀ (p : Path b b) u, i (move hv d p u) = move hv g p (i u)) :
    ∃ Φ : Total v d ≃ₜ Total v g, (∀ a, (Φ a).val.1 = a.val.1) ∧
      ∀ u : v ⁻¹' {d b}, (Φ ⟨(b,u.val),u.property⟩).val.2 = (i u).val := by
  let r (y : B) := PathConnectedSpace.somePath b y
  let E (f : C(B,X)) (y : B) := Equiv.ofBijective (move hv f (r y))
    (hv.monodromy_bijective (.mk ((r y).map f.continuous)))
  let F (y : B) := (E d y).symm.trans (i.trans (E g y))
  have via {y : B} (p : Path b y) (u : v ⁻¹' {d b}) :
      F y (move hv d p u) = move hv g p (i u) := by
    apply (hv.monodromy_bijective (.mk ((r y).symm.map g.continuous))).injective
    change move hv g (r y).symm (move hv g (r y) (i ((E d y).symm (move hv d p u)))) =
      move hv g (r y).symm (move hv g p (i u))
    rw [move_back,← move_trans,← loops,move_trans]
    have h (w : v ⁻¹' {d y}) : (E d y).symm w = move hv d (r y).symm w := by
      obtain ⟨u,rfl⟩ := (E d y).surjective w
      rw [Equiv.symm_apply_apply]; exact (move_back hv d (r y) u).symm
    rw [h]
  have natur {y z : B} (p : Path y z) (u : v ⁻¹' {d y}) :
      F z (move hv d p u) = move hv g p (F y u) := by
    obtain ⟨u,hu⟩ := (E d y).surjective u
    change move hv d (r y) u = _ at hu
    rw [← hu,← move_trans,via,via,move_trans]
  let Φ : Total v d → Total v g := fun a =>
    ⟨(a.val.1,(F a.val.1 ⟨a.val.2,a.property⟩).val),(F a.val.1 ⟨a.val.2,a.property⟩).property⟩
  let Ψ : Total v g → Total v d := fun a =>
    ⟨(a.val.1,((F a.val.1).symm ⟨a.val.2,a.property⟩).val),
      ((F a.val.1).symm ⟨a.val.2,a.property⟩).property⟩
  have left : Function.LeftInverse Ψ Φ := fun a => Subtype.ext (Prod.ext rfl
    (congrArg Subtype.val ((F a.val.1).symm_apply_apply ⟨a.val.2,a.property⟩)))
  have right : Function.RightInverse Ψ Φ := fun a => Subtype.ext (Prod.ext rfl
    (congrArg Subtype.val ((F a.val.1).apply_symm_apply ⟨a.val.2,a.property⟩)))
  have c : Continuous Φ := (continuous_subtype_val.fst.prodMk
    (continuous_over hv d g F natur)).subtype_mk _
  have loc : IsLocalHomeomorph Φ := IsLocalHomeomorph.of_comp (g := proj v g)
    (proj_cover hv d).isLocalHomeomorph (proj_cover hv g).isLocalHomeomorph c
  refine ⟨loc.toHomeomorphOfBijective ⟨left.injective,right.surjective⟩,fun _ => rfl,fun u => ?_⟩
  have h := via (Path.refl b) u
  rw [move_refl,move_refl] at h
  exact congrArg Subtype.val h

private def relabel (v : V → X) {x y : X} (e : y = x) : (v ⁻¹' {x}) ≃ (v ⁻¹' {y}) where
  toFun u := ⟨u.val,u.property.trans e.symm⟩
  invFun u := ⟨u.val,u.property.trans e⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem relabel_cast (hv : IsCoveringMap v) {x y : X} (e : y = x)
    (q : Path.Homotopic.Quotient y y) (u : v ⁻¹' {x}) :
    relabel v e (hv.monodromy (q.cast e.symm e.symm) u) = hv.monodromy q (relabel v e u) := by
  subst y
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- An equality at the basepoint identifies the two fibres without changing any labels. -/
theorem compare_eq [PathConnectedSpace B] [LocallyPathConnectedSpace B] (hv : IsCoveringMap v)
    (d g : C(B,X)) (e : g b = d b)
    (loops : ∀ γ : FundamentalGroup B b,
      hv.monodromyPerm (d b) (FundamentalGroup.mapOfEq g e γ) =
      hv.monodromyPerm (d b) (FundamentalGroup.map d b γ)) :
    ∃ Φ : Total v d ≃ₜ Total v g, (∀ a, (Φ a).val.1 = a.val.1) ∧
      ∀ u : v ⁻¹' {d b}, (Φ ⟨(b,u.val),u.property⟩).val.2 = u.val := by
  apply compare hv d g (relabel v e)
  intro p u
  have eq := loops (FundamentalGroup.fromPath (.mk p))
  rw [FundamentalGroup.mapOfEq_apply] at eq
  have h := congrArg (fun σ : Equiv.Perm (v ⁻¹' {d b}) => σ u) eq
  exact (congrArg (relabel v e) h.symm).trans (relabel_cast hv e (.mk (p.map g.continuous)) u)

variable {Y : Type} [TopologicalSpace Y]

/-- Identify restriction of the actual pullback covering with the pullback along the composite. -/
def iterated (v : V → X) (g : C(Y,X)) (j : C(B,Y)) :
    Total v (g.comp j) ≃ₜ Total (proj v g) j where
  toFun a := ⟨(a.val.1,⟨(j a.val.1,a.val.2),a.property⟩),rfl⟩
  invFun a := ⟨(a.val.1,a.val.2.val.2),a.val.2.property.trans (congrArg g a.property)⟩
  left_inv _ := rfl
  right_inv a := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext a.property.symm rfl)))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A topological local system on `Y` with an isomorphism of its pullback
along `j` to the original covering on `B`. No choice of extension is prescribed. -/
def ExtendsAlong (v : V → X) (d : C(B,X)) (j : C(B,Y)) : Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (w : W → Y), IsCoveringMap w ∧
    ∃ Φ : Total v d ≃ₜ Total w j, ∀ a, (Φ a).val.1 = a.val.1

end LocalFrames

open LocalFrames
namespace PolyDisc
variable {n : ℕ} {ρ s : ℝ} (S : Set (Fin n)) (hs : 0 < s) (hsρ : s < ρ)
    {X V : Type} [TopologicalSpace X] [TopologicalSpace V] {v : V → X}

/-- The projection of a genuine covering on the partially filled polydisc. -/
def filled (S : Set (Fin n)) (hs : 0 < s) (hsρ : s < ρ) (v : V → X)
    (d : C((Fin n → punctured ρ),X)) := LocalFrames.proj v (d.comp (freeze S hs hsρ))

theorem filled_cover (hv : IsCoveringMap v) (d : C((Fin n → punctured ρ),X)) :
    IsCoveringMap (filled S hs hsρ v d) := proj_cover hv _

/-- Realization of partial filling, with the isomorphism normalized on the base fibre. -/
theorem filled_iso (hv : IsCoveringMap v) (d : C((Fin n → punctured ρ),X))
    (axes : ∀ i ∈ S, ∀ u, move hv d (axis hs hsρ i) u = u) :
    ∃ Φ : Total v d ≃ₜ Total (filled S hs hsρ v d) (inclusion S ρ),
      (∀ a, (Φ a).val.1 = a.val.1) ∧ ∀ u : v ⁻¹' {d (base n hs hsρ)},
        (Φ ⟨(base n hs hsρ,u.val),u.property⟩).val.2.val.2 = u.val := by
  classical
  have := Disc.pathConnected (hs.trans hsρ)
  have := Disc.locallyPathConnected ρ
  let b := base n hs hsρ
  let g := d.comp (freeze S hs hsρ)
  let j := inclusion S ρ
  let e : (g.comp j) b = d b := congrArg d (freeze_base S hs hsρ)
  let σ := (hv.monodromyPerm (d b)).comp (FundamentalGroup.map d b)
  let τ := (hv.monodromyPerm (d b)).comp (FundamentalGroup.mapOfEq (g.comp j) e)
  have ht : τ = (σ.comp (FundamentalGroup.mapOfEq (freeze S hs hsρ)
      (freeze_base S hs hsρ))).comp (FundamentalGroup.map j b) := by
    apply MonoidHom.ext
    intro γ
    simp only [τ,σ,MonoidHom.comp_apply,FundamentalGroup.mapOfEq_apply,
      FundamentalGroup.map_apply,Path.Homotopic.Quotient.map_cast]
    obtain ⟨p,rfl⟩ : ∃ p : Path b b, FundamentalGroup.fromPath (.mk p) = γ :=
      Quotient.exists_rep γ.toPath
    rfl
  have he : τ = σ := by
    rw [ht]
    apply MonoidHom.ext
    intro γ
    obtain ⟨a,rfl⟩ := exists_zword hs hsρ γ
    rw [map_zword,map_zword]
    congr 1
    funext i
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,freeze_axis]
    split
    · next hi =>
        rw [map_one]
        exact Equiv.ext fun u => (axes i hi u).symm
    · rfl
  obtain ⟨Φ,hΦ,hb⟩ := compare_eq hv d (g.comp j) e (DFunLike.congr_fun he)
  exact ⟨Φ.trans (iterated v g j),hΦ,hb⟩

end PolyDisc

namespace LocalFrames
variable {X V B Y : Type} [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace B]
    [TopologicalSpace Y] {v : V → X} {b : B}

/-- The transport formula is witnessed by a path in the pullback itself. -/
theorem lift_move (hv : IsCoveringMap v) (d : C(B,X)) {z : B} (p : Path b z) (u : v ⁻¹' {d b}) :
    ∃ q : Path (⟨(b,u.val),u.property⟩ : Total v d)
        ⟨(z,(move hv d p u).val),(move hv d p u).property⟩,
      ∀ t, (q t).val.1 = p t := by
  let a := p.map d.continuous
  let e : a 0 = v u.val := a.source.trans u.property.symm
  let L := hv.liftPath a u.val e
  have h (t) : v (L t) = d (p t) := congrFun (hv.liftPath_lifts a u.val e) t
  exact ⟨⟨⟨fun t => ⟨(p t,L t),h t⟩,(p.continuous.prodMk L.continuous).subtype_mk _⟩,
    Subtype.ext (Prod.ext p.source (hv.liftPath_zero a u.val e)),
    Subtype.ext (Prod.ext p.target rfl)⟩,fun _ => rfl⟩

/-- Necessity for an arbitrary extension, not just the frozen-coordinate model.
A loop killed in the larger space fixes every frame in the original fibre. -/
theorem ExtendsAlong.fixed {d : C(B,X)} {j : C(B,Y)} (ext : ExtendsAlong v d j)
    (hv : IsCoveringMap v) (p : Path b b)
    (triv : FundamentalGroup.map j b (FundamentalGroup.fromPath (.mk p)) = 1)
    (u : v ⁻¹' {d b}) : move hv d p u = u := by
  obtain ⟨W,tW,w,hw,Φ,hΦ⟩ := ext
  let a : Total v d := ⟨(b,u.val),u.property⟩
  let a' : Total v d := ⟨(b,(move hv d p u).val),(move hv d p u).property⟩
  obtain ⟨q,hq⟩ := lift_move hv d p u
  let L : C(Total v d,W) := ⟨fun x => (Φ x).val.2,continuous_subtype_val.snd.comp Φ.continuous⟩
  have hL (x : Total v d) : w (L x) = j x.val.1 := (Φ x).property.trans (congrArg j (hΦ x))
  let r : w ⁻¹' {j b} := ⟨L a,hL a⟩
  let r' : w ⁻¹' {j b} := ⟨L a',hL a'⟩
  have he : hw.monodromy (.mk (p.map j.continuous)) r = r' := by
    apply hw.monodromy_eq_of_map_eq (.mk (q.map L.continuous))
    exact congrArg Path.Homotopic.Quotient.mk (show (q.map L.continuous).map hw.continuous =
        (p.map j.continuous).cast r.property r'.property from
      Path.ext (funext fun t => (hL (q t)).trans (congrArg j (hq t))))
  change Path.Homotopic.Quotient.mk (p.map j.continuous) = .refl (j b) at triv
  rw [triv,hw.monodromy_refl] at he
  have eq : a = a' := Φ.injective (Subtype.ext (Prod.ext
    ((hΦ a).trans (hΦ a').symm) (congrArg Subtype.val he)))
  exact Subtype.ext (congrArg (fun x : Total v d => x.val.2) eq.symm)

end LocalFrames

namespace PolyDisc
variable {n : ℕ} {ρ s : ℝ} (S : Set (Fin n)) (hs : 0 < s) (hsρ : s < ρ)
    {X V : Type} [TopologicalSpace X] [TopologicalSpace V] {v : V → X}

/-- The exact topological criterion. Only meridians in `S` must act trivially. -/
theorem extends_iff_axes (hv : IsCoveringMap v) (d : C((Fin n → punctured ρ),X)) :
    ExtendsAlong v d (inclusion S ρ) ↔ ∀ i ∈ S, ∀ u, move hv d (axis hs hsρ i) u = u := by
  constructor
  · exact fun h i hi => h.fixed hv (axis hs hsρ i) (inclusion_axis S hs hsρ i hi)
  · intro h
    obtain ⟨Φ,hOver,_⟩ := filled_iso S hs hsρ hv d h
    exact ⟨_,_,_,filled_cover S hs hsρ hv d,Φ,hOver⟩

end PolyDisc

namespace SelectedFrame.Restriction
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀} {J : ComplexAtlas R}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {T : SchFT ℂ} {j : P.O ⟶ T} [IsOpenImmersion j.hom]
    {n : ℕ}

variable {ρ s : ℝ} (hs : 0 < s) (hsρ : s < ρ)

/-- Test extension of the actual frame covering by factorisation of the matrix
representation, with an arbitrary access path and basepoint identification. -/
theorem frame_extension_iff (d : C((Fin n → punctured ρ),P.O.ratPt))
    {x : P.O.ratPt} (e : d (PolyDisc.base n hs hsρ) = x) (p : Path r.o x) (S : Set (Fin n)) :
    ExtendsAlong r.v d (PolyDisc.inclusion S ρ) ↔
      PolyDisc.Extendible S hs hsρ
        ((r.monodromy.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.toMonoidHom).comp
          (FundamentalGroup.mapOfEq d e)) := by
  subst x
  rw [PolyDisc.extends_iff_axes S hs hsρ r.hv, PolyDisc.extendible_iff_axes]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.cast_rfl_rfl]
  exact ((r.comparison.restriction_eq_one F.C.deck F.C.equivariant F.C.covering F.C.laws
    r.hv r.chains r.x _).trans (Window.monodromy_change r.hv p
      (FundamentalGroup.map d (PolyDisc.base n hs hsρ) (PolyDisc.axisClass hs hsρ i)))).symm

/-- One Kummer exponent works for all charts simultaneously. It is possible to
fill exactly the subsets of the finite-order axes, even for nonconstant covers. -/
theorem uniform_frame_extension : ∃ m : ℕ, ∃ hm : 0 < m, ∀ {n : ℕ} {ρ s : ℝ}
    {χ : ℂ × (Fin n → ℂ) → P.O.ratPt} (hc : ContinuousOn χ (domain n ρ))
    (hρ : 0 < ρ) (_hs : 0 < s) (_hs1 : s < 1) {v : ℂ × (Fin n → ℂ)}
    (hv : v ∈ domain n ρ) (S : Set (Fin n)),
    ExtendsAlong r.v (PolyDisc.kummer hc hρ hm) (PolyDisc.inclusion S 1) ↔
      S ⊆ r.finiteAxes (normalTorus hc hv) := by
  obtain ⟨m,hm,h⟩ := r.uniform_partial_extension
  refine ⟨m,hm,?_⟩
  intro n ρ s χ hc hρ hs hs1 v hv S
  exact (r.frame_extension_iff hs hs1 _ (PolyDisc.kummer_base hc hρ hm hs hs1)
    (r.route _) S).trans (h hc hρ hs hs1 hv S)

/-- On the torsion-free algebraic reduction no new substitution is necessary.
Only the coordinates in `S` are tested. -/
theorem lifted_frame_extension {Z : SchFT ℂ} (π : Z ⟶ P.O) (free : TorsionFreeOn r.monodromy π)
    (d : C((Fin n → punctured ρ),Z.ratPt))
    (p : Path r.o (π.pt (d (PolyDisc.base n hs hsρ)))) (S : Set (Fin n)) :
    ExtendsAlong r.v ((⟨π.pt,π.continuous_pt _⟩ : C(Z.ratPt,P.O.ratPt)).comp d)
      (PolyDisc.inclusion S ρ) ↔
      ∀ i ∈ S, IsOfFinOrder (r.liftedRep hs π hsρ d p (PolyDisc.axisClass hs hsρ i)) := by
  let f := (⟨π.pt,π.continuous_pt _⟩ : C(Z.ratPt,P.O.ratPt)).comp d
  have he : FundamentalGroup.mapOfEq f (x := PolyDisc.base n hs hsρ) rfl =
      FundamentalGroup.map f (PolyDisc.base n hs hsρ) := by
    apply MonoidHom.ext
    intro γ
    rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [r.frame_extension_iff hs hsρ f rfl p S,he]
  exact r.lifted_extension hs π hsρ free d p S

/-- The same algebraic cover retains the prescribed inertia avoidance and gives
this actual extension criterion on all its local punctured products. -/
theorem deep_frame_extension (A : BoundaryTori j) (depth : ℕ) :
    ∃ (q : FiniteImage (F.C.loopGroup r.b)) (Z : SchFT ℂ) (π : Z ⟶ P.O),
      PreservesInertia (matrices A.hs A.support r.monodromy) depth q ∧
      TorsionFreeKernel q ∧ Realizes r.monodromy q π ∧
      ∀ {n : ℕ} {ρ s : ℝ} (hs : 0 < s) (hsρ : s < ρ) (d : C((Fin n → punctured ρ),Z.ratPt))
        (p : Path r.o (π.pt (d (PolyDisc.base n hs hsρ)))) (S : Set (Fin n)),
        ExtendsAlong r.v ((⟨π.pt,π.continuous_pt _⟩ : C(Z.ratPt,P.O.ratPt)).comp d)
          (PolyDisc.inclusion S ρ) ↔
          ∀ i ∈ S, IsOfFinOrder (r.liftedRep hs π hsρ d p (PolyDisc.axisClass hs hsρ i)) := by
  obtain ⟨q,Z,π,inertia,free,real,_⟩ := r.deep_extension A depth
  have tf := torsionFreeOn_of_realizes real free (𝟙 Z) (Category.id_comp π)
  exact ⟨q,Z,π,inertia,free,real,fun hs hsρ d p S => r.lifted_frame_extension hs hsρ π tf d p S⟩

end SelectedFrame.Restriction

#print axioms LocalFrames.compare
#print axioms PolyDisc.filled_iso
#print axioms PolyDisc.extends_iff_axes
#print axioms SelectedFrame.Restriction.uniform_frame_extension
#print axioms SelectedFrame.Restriction.deep_frame_extension

end Positive.Active
