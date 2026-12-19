import PathWindow

/-! # Finite descents of the window local system

One frame at the base of the coarse window determines the entire comparison.
No equivariant lift on this finite model is assumed. The infinite frame
comparison is used only to compare the labels of walks over the same path.
-/
noncomputable section
open Q478.Cover Set Topology
namespace Positive.PathGeneration.Window
open TransportAdapter LocalSystem
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {X R U V E B Y Z G : Type} [TopologicalSpace X] [TopologicalSpace R]
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace Y] [TopologicalSpace Z] [Group G]
    {s t : R → X} {e : X → R} {m : Composition s t} {f : E → X} {L : R → E → E}
    {a : G → E → E} {b : E} {π : B → X} {l : R → B → B} {g : Y → V} {p : Z → V}
    {W : Window s t U V} {x y z : V}

/-- A path lying in a single chart is represented by that chart path. -/
theorem represents_map (W : Window s t U V) {u v : U} (r : Path u v) :
    W.Represents (x := W.base u) (y := W.base v) ⟨u,rfl⟩ ⟨v,rfl⟩
      (.mk (r.map W.etale.continuous)) (Walk.path (.mk (r.map W.cont))) := by
  constructor
  intro E Y _ _ f L g e m A hf h hg a
  let δ := hg.liftPath (r.map W.etale.continuous).toContinuousMap a.val
    ((r.map W.etale.continuous).source.trans a.property.symm)
  have hd (i : unitInterval) : g (δ i) = W.base (r i) := congrFun (hg.liftPath_lifts ..) i
  let η : C(unitInterval,E) := ⟨fun i => (A.fiber (r i) ⟨δ i,hd i⟩).val,
    A.cont.comp ((r.continuous.prodMk δ.continuous).subtype_mk hd)⟩
  let z := A.fiber u a
  have eq : η = hf.liftPath (r.map W.cont).toContinuousMap z.val
      ((r.map W.cont).source.trans z.property.symm) := by
    apply (hf.eq_liftPath_iff' _).mpr
    refine ⟨funext fun i => (A.fiber (r i) ⟨δ i,hd i⟩).property,?_⟩
    have h₀ : δ 0 = a.val := hg.liftPath_zero ..
    exact congrArg (fun w : {w : U × Y // g w.2 = W.base w.1} =>
      (A.fiber w.val.1 ⟨w.val.2,w.property⟩).val)
        (show (⟨(r 0,δ 0),hd 0⟩ : {w : U × Y // g w.2 = W.base w.1}) = ⟨(u,a.val),a.property⟩
          from Subtype.ext (Prod.ext r.source h₀))
  apply Subtype.ext
  change hf.liftPath (r.map W.cont).toContinuousMap z.val _ 1 = _
  rw [← eq]
  exact congrArg (fun w : {w : U × Y // g w.2 = W.base w.1} =>
    (A.fiber w.val.1 ⟨w.val.2,w.property⟩).val)
      (show (⟨(r 1,δ 1),hd 1⟩ : {w : U × Y // g w.2 = W.base w.1}) =
        ⟨(v,δ 1),(hd 1).trans (congrArg W.base r.target)⟩ from Subtype.ext (Prod.ext r.target rfl))

namespace Comparison
variable (D : Deck f a) (he : Equivariant f a s L) (hf : IsCoveringMap f)
    (h : ActionLaws s t e m f L) (hg : IsCoveringMap g) (A : W.Comparison f L g)
    (C : Chains f s L b) {q : FiniteImage (D.loopGroup he b)} (F : SheetFrame f s a L b q π l)
    (hπ : IsCoveringMap π) (k : ActionLaws s t e m π l) {hp : IsCoveringMap p}
    (u : W.base ⁻¹' {x}) (P : BasedFrame hp (A.restriction D he hf h hg C u) q)

/-- A path to a lift gives compatible coordinates on the two fibres. -/
def identify (v : W.base ⁻¹' {y}) (r : Path x y) : (p ⁻¹' {y}) ≃ (π ⁻¹' {W.obj v.val}) :=
  (P.along r).symm.trans ((Equiv.mulLeft (q.map (C.label D he hf h (W.travel u v (.mk r))))).trans
    (C.coords D he F (W.obj v.val)))

theorem identify_along (v : W.base ⁻¹' {y}) (r : Path x y) (c : q.carrier) :
    A.identify D he hf h hg C F u P v r (P.along r c) = C.coords D he F (W.obj v.val)
      (q.map (C.label D he hf h (W.travel u v (.mk r))) * c) := by
  simp only [identify,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

/-- Naturality for every walk representing a path in the window. The choices of
paths to its endpoints may be unrelated, and the two endpoints may coincide. -/
theorem identify_follow (v : W.base ⁻¹' {y}) (v' : W.base ⁻¹' {z}) (r : Path x y) (r' : Path x z)
    {γ : Path.Homotopic.Quotient y z} {w : Walk s t (W.obj v.val) (W.obj v'.val)}
    (hw : W.Represents v v' γ w) (d : p ⁻¹' {y}) :
    w.follow hπ k (A.identify D he hf h hg C F u P v r d) =
      A.identify D he hf h hg C F u P v' r' (hp.monodromy γ d) := by
  obtain ⟨c,rfl⟩ := (P.along r).surjective d
  let α := Path.Homotopic.Quotient.mk r
  let β := Path.Homotopic.Quotient.mk r'
  let δ := FundamentalGroup.fromPath ((α.trans γ).trans β.symm)
  have comp : δ.toPath.trans β = α.trans γ := by
    change ((α.trans γ).trans β.symm).trans β = _
    rw [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have lab : C.label D he hf h w * C.label D he hf h (W.travel u v α) =
      C.label D he hf h (W.travel u v' β) * A.restriction D he hf h hg C u δ := by
    have aux := (W.travel_spec u u δ.toPath).comp (W.travel_spec u v' β)
    rw [comp] at aux
    have eq := label_unique D he hf h hg A C _ ((W.travel_spec u v α).comp hw) aux
    rw [C.label_trans D he hf h,C.label_trans D he hf h] at eq
    exact eq
  have mon : hp.monodromy γ (P.along r c) = P.along r'
      (q.map (A.restriction D he hf h hg C u δ) * c) := by
    change hp.monodromy γ (hp.monodromy α (P.coord c)) = hp.monodromy β (P.coord _)
    rw [← P.follow]
    change _ = hp.monodromy β (hp.monodromy δ.toPath (P.coord c))
    rw [← hp.monodromy_trans_apply,← hp.monodromy_trans_apply,comp]
  rw [mon,A.identify_along D he hf h hg C F u P,A.identify_along D he hf h hg C F u P,
    C.follow_coords D he hf h F hπ k,← mul_assoc,← mul_assoc,← map_mul,← map_mul,lab]

include hπ k in
/-- Changing the path to the same chart point does not alter the map. -/
theorem identify_independent (v : W.base ⁻¹' {y}) (r r' : Path x y) :
    A.identify D he hf h hg C F u P v r = A.identify D he hf h hg C F u P v r' := by
  have I : W.Represents v v (.refl y) (Walk.path (.refl (W.obj v.val))) := by
    constructor
    intro E Y _ _ f L g e m a hf h hg d
    rw [Walk.follow,hf.monodromy_refl,hg.monodromy_refl]
    rfl
  ext d
  have aux := A.identify_follow D he hf h hg C F hπ k u P v v r r' I d
  rw [Walk.follow,hπ.monodromy_refl,hp.monodromy_refl] at aux
  exact congrArg Subtype.val aux

variable (paths : ∀ y, Path x y)

def finiteFiber (v : U) : (p ⁻¹' {W.base v}) ≃ (π ⁻¹' {W.obj v}) :=
  A.identify D he hf h hg C F u P (y := W.base v) ⟨v,rfl⟩ (paths _)

private theorem identify_val (v : U) (hv : W.base v = y) (d : Z) (hd : p d = y)
    (hd' : p d = W.base v) :
    (A.identify D he hf h hg C F u P (y := y) ⟨v,hv⟩ (paths y) ⟨d,hd⟩).val =
    (A.finiteFiber D he hf h hg C F u P paths v ⟨d,hd'⟩).val := by
  subst y
  rfl

include hπ k in
theorem finiteFiber_arrow (v v' : U) (r : R) (hs : s r = W.obj v) (ht : t r = W.obj v')
    (d : Z) (hd : p d = W.base v) (hd' : p d = W.base v') :
    l r (A.finiteFiber D he hf h hg C F u P paths v ⟨d,hd⟩).val =
      (A.finiteFiber D he hf h hg C F u P paths v' ⟨d,hd'⟩).val := by
  let v₁ : W.base ⁻¹' {p d} := ⟨v,hd.symm⟩
  let v₂ : W.base ⁻¹' {p d} := ⟨v',hd'.symm⟩
  have hw := represents_link (W := W) v₁ v₂ r hs ht
  have aux := congrArg Subtype.val (A.identify_follow D he hf h hg C F hπ k u P v₁ v₂
    (paths _) (paths _) hw ⟨d,rfl⟩)
  rw [Walk.follow_link,hp.monodromy_refl] at aux
  rw [← A.identify_val D he hf h hg C F u P paths v hd.symm d rfl hd,
    ← A.identify_val D he hf h hg C F u P paths v' hd'.symm d rfl hd']
  exact aux

include hπ k in
theorem finiteFiber_path (v v' : U) (r : Path v v') (d : p ⁻¹' {W.base v}) :
    hπ.monodromy (.mk (r.map W.cont)) (A.finiteFiber D he hf h hg C F u P paths v d) =
      A.finiteFiber D he hf h hg C F u P paths v'
        (hp.monodromy (.mk (r.map W.etale.continuous)) d) :=
  A.identify_follow D he hf h hg C F hπ k u P _ _ (paths _) (paths _) (W.represents_map r) d

#print axioms identify_follow
#print axioms identify_independent
#print axioms finiteFiber_arrow
#print axioms finiteFiber_path
end Comparison
end Positive.PathGeneration.Window
end
