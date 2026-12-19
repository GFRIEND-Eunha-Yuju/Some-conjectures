import TestComponent53SteinNormal
import TestEtale53Diagonal

/-! # Openness for the given cover, not for all covers on the resolution
The particular pullback comparison supplies a surjective closed immersion.
There is no vanishing hypothesis on loops in the exceptional fibres. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Curves Positive Positive.TheoremSix.Etale53
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
open private closed_of_bijective from TestEtale53Reduced
open private transfer from TestEtale53Diagonal
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X Y A B T : SchFT ℂ} {E : Type} [TopologicalSpace E]

private theorem proper_onto (r : Y ⟶ X) [IsProper r.hom] (hr : IntegralLLP r.hom) :
    Surjective r.hom := by
  have h : range (X.π.anSupport s₀) ⊆ range r.hom := by
    rintro _ ⟨x,rfl⟩
    have := retFiber r s₀ x (resolveFiberFull r.hom hr x.val)
    obtain ⟨⟨y,hy⟩⟩ := (inferInstance : Nonempty ↥((r.pt : Y.ratPt → X.ratPt) ⁻¹' {x}))
    refine ⟨y.val.support,?_⟩
    change r.hom y.val.support = x.val.support
    rw [← Scheme.pt.support_pt,show r.hom.pt y.val = x.val from congrArg Subtype.val hy]
  exact ⟨fun x ↦ closure_minimal h r.hom.isClosedMap.isClosed_range (X.π.denseRange_anSupport s₀ x)⟩

theorem stein_open (r : Y ⟶ X) [IsProper r.hom] (hr : IntegralLLP r.hom)
    (p : A ⟶ Y) [IsFinite p.hom] [Etale p.hom] (f : E → X.ratPt)
    (e : resolvePull r f ≃ₜ A.ratPt) (v : A ⟶ B) (q : B ⟶ X) [IsFinite q.hom]
    (d : B.ratPt ≃ₜ E) (he : ∀ z, p.pt (e z) = z.val.1) (hv : v ≫ q = p ≫ r)
    (hd : ∀ t, d (v.pt t) = (e.symm t).val.2) (hb : ∀ b, f (d b) = q.pt b) :
    UniversallyOpen q.hom ∧ UniversallyOpen (pullback.diagonal q.hom) := by
  have w : p.hom ≫ r.hom = v.hom ≫ q.hom := congrArg SFT.Hom.hom hv.symm
  let m := pullback.lift p.hom v.hom w
  let l := pullback.fst r.hom q.hom
  let k := pullback.snd r.hom q.hom
  have ml : m ≫ l = p.hom := pullback.lift_fst ..
  have mk : m ≫ k = v.hom := pullback.lift_snd ..
  have : IsFinite (m ≫ l) := by rw [ml]; infer_instance
  have : FormallyUnramified (m ≫ l) := by rw [ml]; infer_instance
  have := IsFinite.of_comp m l
  have := FormallyUnramified.of_comp m l
  let σ := l ≫ Y.π
  have wm : m ≫ σ = A.π := by unfold σ; rw [← Category.assoc,ml,p.over]
  have wk : k ≫ B.π = σ := by
    unfold σ l k; rw [← q.over,← pullback.condition_assoc,r.over]
  have h₁ (z : A.ratPt) : p.pt z = (e.symm z).val.1 := by simpa using he (e.symm z)
  have bij : Function.Bijective (m.an (s := s₀) wm) := by
    constructor
    · intro a b eq
      have eq' : m.pt a.val = m.pt b.val := congrArg Subtype.val eq
      apply e.symm.injective
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rw [← h₁,← h₁]
        apply Subtype.ext
        change p.hom.pt a.val = p.hom.pt b.val
        rw [← ml,Scheme.pt.pt_comp,Scheme.pt.pt_comp,eq']
      · rw [← hd,← hd]
        apply congrArg d
        apply Subtype.ext
        change v.hom.pt a.val = v.hom.pt b.val
        rw [← mk,Scheme.pt.pt_comp,Scheme.pt.pt_comp,eq']
    · intro z
      let y : Y.ratPt := l.an (π' := Y.π) rfl z
      let b : B.ratPt := k.an wk z
      have c : r.pt y = f (d b) := by
        rw [hb]
        apply Subtype.ext
        change r.hom.pt (l.pt z.val) = q.hom.pt (k.pt z.val)
        rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,show l ≫ r.hom = k ≫ q.hom from pullback.condition]
      let u : resolvePull r f := ⟨(y,d b),c⟩
      have e1 : p.pt (e u) = y := he u
      have e2 : v.pt (e u) = b := d.injective (by rw [hd,e.symm_apply_apply])
      refine ⟨e u,Subtype.ext (Scheme.pt.ext ?_)⟩
      change (e u).val.hom ≫ m = z.val.hom
      apply pullback.hom_ext
      · rw [Category.assoc,ml]; exact congrArg Scheme.pt.hom (congrArg Subtype.val e1)
      · rw [Category.assoc,mk]; exact congrArg Scheme.pt.hom (congrArg Subtype.val e2)
  obtain ⟨cl,sur⟩ := closed_of_bijective m σ wm bij
  have := proper_onto r hr
  apply transfer r.hom q.hom m
  rw [show m ≫ pullback.fst r.hom q.hom = p.hom from ml]; infer_instance

#print axioms stein_open
end Positive.Whole.Component52
end
