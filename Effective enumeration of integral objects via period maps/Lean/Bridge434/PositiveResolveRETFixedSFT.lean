import PositiveResolveRETFixed
import PositiveResolveRETInj

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem resolve_surjective {T Y : SFT (Sp ℂ)} (p : T ⟶ Y) [IsFinite p.hom]
    {s : (Sp ℂ).pt ℂ} (hs : Function.Surjective (p.pt : T.pt s → Y.pt s)) :
    Surjective p.hom := by
  constructor
  intro y
  by_contra hy
  have hn : ((Set.range p.hom)ᶜ).Nonempty := ⟨y, hy⟩
  obtain ⟨b,hb⟩ := Y.π.exists_geom_of_locallyClosed s hn
    p.hom.isClosedMap.isClosed_range.isOpen_compl.isLocallyClosed
  obtain ⟨a,ha⟩ := hs b
  apply hb
  refine ⟨a.val.support, ?_⟩
  rw [← Scheme.pt.support_pt]
  exact congrArg (fun z : Y.pt s => z.val.support) ha

theorem resolve_fixed_sft {T Y N B : SFT (Sp ℂ)} [IsAffine N.X]
    (p : T ⟶ Y) [Smooth Y.π] [Etale p.hom] [IsFinite p.hom]
    (r : Y ⟶ N) [IsProper r.hom] (hr : IntegralLLP r.hom)
    (v : T ⟶ B) (hv : IntegralLLP v.hom) (q : B ⟶ N)
    (hw : v.hom ≫ q.hom = p.hom ≫ r.hom) {s : (Sp ℂ).pt ℂ}
    (hs : Function.Surjective (p.pt : T.pt s → Y.pt s))
    {G : Type} (σ : G → (B ⟶ B))
    (ht : ∀ a b : T.pt s, p.pt a = p.pt b →
      ∃ g, (σ g).pt (v.pt a) = v.pt b) :
    Function.Injective q.hom.appTop.hom ∧
    ∀ x : Γ(B.X, ⊤), (∀ g, (σ g).hom.appTop x = x) →
      ∃ a : Γ(N.X, ⊤), q.hom.appTop a = x := by
  have := resolve_surjective p hs
  have := Smooth.isReduced Y.π
  refine ⟨resolve_hinj p.hom r.hom hr v.hom q.hom hw,
    resolve_hfix p r.hom hr v.hom hv q.hom hw s (fun g => (σ g).hom) ?_⟩
  intro a b hab
  obtain ⟨g,hg⟩ := ht a b hab
  exact ⟨g, congrArg (fun z : B.pt s => z.val.hom) hg⟩

#print axioms resolve_surjective
#print axioms resolve_fixed_sft
end Positive

