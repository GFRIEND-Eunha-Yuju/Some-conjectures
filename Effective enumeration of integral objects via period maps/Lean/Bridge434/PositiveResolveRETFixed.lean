import PositiveResolveRETFixedDesc
import PositiveResolveRETEpi
import PositiveResolveRETSection

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem resolve_hfix {T Y : SFT (Sp ℂ)} {N B : Scheme.{0}} [IsAffine N]
    (p : T ⟶ Y) [Smooth Y.π] [Etale p.hom] [IsFinite p.hom] [Surjective p.hom]
    (r : Y.X ⟶ N) [IsProper r] (hr : IntegralLLP r) (v : T.X ⟶ B) (hv : IntegralLLP v)
    (q : B ⟶ N) (hw : v ≫ q = p.hom ≫ r) (s : (Sp ℂ).pt ℂ)
    {G : Type} (σ : G → (B ⟶ B))
    (ht : ∀ a b : T.pt s, p.pt a = p.pt b →
      ∃ g, (a.val.hom ≫ v) ≫ σ g = b.val.hom ≫ v)
    (x : Γ(B, ⊤)) (hx : ∀ g, (σ g).appTop x = x) :
    ∃ a : Γ(N, ⊤), q.appTop a = x := by
  apply resolve_fixed_desc p.hom r hr v hv q hw x
  apply ret_desc_section p.hom
  apply retEpi p s
  intro a b hab
  obtain ⟨g, hg⟩ := ht a b hab
  have e := congrArg (fun f : Sp ℂ ⟶ B => f.appTop) hg
  simp only [Scheme.Hom.comp_appTop] at e
  have e' := ConcreteCategory.congr_hom e x
  change a.val.hom.appTop (v.appTop ((σ g).appTop x)) =
    b.val.hom.appTop (v.appTop x) at e'
  rwa [hx g] at e'

#print axioms resolve_hfix
end Positive
