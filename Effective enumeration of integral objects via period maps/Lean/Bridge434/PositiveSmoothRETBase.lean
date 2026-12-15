import OAI.NumberTheory.Transcendence.Geo.RET.Components
import OAI.NumberTheory.Transcendence.Geo.Along.An

open AlgebraicGeometry CategoryTheory Limits Topology
open OAI.NumberTheory.Transcendence.Analytic
namespace Positive
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

theorem smoothRETBase [FiniteRET] {k : Type} [Field k] [Countable k] [IsAlgClosed k]
    {X : SFT (Sp ℂ)} {A : SFT (Sp k)} [Smooth A.π]
    {u : Sp ℂ ⟶ Sp k} (a : SFT.Cart u X A) {s : (Sp ℂ).pt ℂ}
    {E : Type} [TopologicalSpace E] [T2Space E] [ConnectedSpace E]
    (f : E → X.pt s) (hp : IsProperMap f) (hl : IsLocalHomeomorph f) :
    ∃ (Y : SFT (Sp ℂ)) (p : Y ⟶ X) (e : E ≃ₜ Y.pt s),
      IsFinite p.hom ∧ Etale p.hom ∧ p.pt ∘ e = f := by
  let h : X.pt s ≃ₜ A.pt (u.pt s) := a.ptHomeo rfl
  obtain ⟨B,q,e,hq,het,he⟩ := FiniteRET.algebraize_connected_source (h ∘ f)
    (h.isProperMap.comp hp) (h.isLocalHomeomorph.comp hl)
  let b := B.cart u
  let d : (B.baseChange u).pt s ≃ₜ B.pt (u.pt s) := b.ptHomeo rfl
  let p := b.liftMap a q
  have hc : b.Comm a p q := b.comm_liftMap a q
  refine ⟨B.baseChange u,p,e.trans d.symm,
    MorphismProperty.of_isPullback (P := @IsFinite) hc.pb hq,
    MorphismProperty.of_isPullback (P := @Etale) hc.pb het,?_⟩
  funext z
  apply h.injective
  change a.pt (p.pt (d.symm (e z))) = h (f z)
  rw [hc.pt]
  change q.pt (d (d.symm (e z))) = h (f z)
  rw [d.apply_symm_apply]
  exact congrFun he z

theorem smoothRETFactor {S T V : Scheme.{0}} {u : S ⟶ T} {v : T ⟶ V}
    {X : SFT S} {A : SFT V} (a : SFT.Cart (u ≫ v) X A) :
    Nonempty (SFT.Cart u X (A.baseChange v)) := by
  let b := A.cart v
  let l := b.pb.lift a.hom (X.π ≫ u) (by rw [a.over, Category.assoc])
  have hl : l ≫ b.hom = a.hom := b.pb.lift_fst _ _ _
  have hr : l ≫ (A.baseChange v).π = X.π ≫ u := b.pb.lift_snd _ _ _
  refine ⟨⟨l,IsPullback.of_right ?_ hr b.pb⟩⟩
  rw [hl]
  exact a.pb

#print axioms smoothRETBase
#print axioms smoothRETFactor
end
end Positive

