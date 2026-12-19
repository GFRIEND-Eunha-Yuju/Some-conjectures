import TestIsolated44Finite
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Transcendence.Curves
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Hodge Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.OrderComparison Positive.Resolved
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Frame44
open NodeCharts FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
local notation "s₀" => Sp.pt (RingHom.id ℂ)
open CategoryTheory.Limits

variable {X R Y P : SchFT ℂ} {s t : R ⟶ X} {q : Y ⟶ X} {N : Nerve s t}
    {act : R.ratPt → Y.ratPt → Y.ratPt}

/-- The scheme morphism of pullbacks and its pointwise comparison. -/
theorem exists_map (s t : R ⟶ X) (q : Y ⟶ X) [Etale q.hom] [IsSeparated q.hom]
    (a : R.ratPt → Y.ratPt → Y.ratPt)
    (hc : Continuous (fun p : {p : R.ratPt × Y.ratPt // s.pt p.1 = q.pt p.2} ↦ a p.val.1 p.val.2))
    (ht : ∀ r y, s.pt r = q.pt y → q.pt (a r y) = t.pt r) :
    ∃ u : pullback s q ⟶ pullback t q, u ≫ pullback.fst t q = pullback.fst s q ∧
      ∀ x : (pullback s q).ratPt, (pullback.snd t q).pt (u.pt x) =
        a ((pullback.fst s q).pt x) ((pullback.snd s q).pt x) := by
  let r := pullback.fst s q
  let l := pullback.snd s q
  have e (x : (pullback s q).ratPt) : s.pt (r.pt x) = q.pt (l.pt x) := by
    rw [← SFT.pt_comp,← SFT.pt_comp,show r ≫ s = l ≫ q from pullback.condition]
  have h := hc.comp (((r.continuous_pt s₀).prodMk (l.continuous_pt s₀)).subtype_mk e)
  obtain ⟨u,hu,hx⟩ := ret_full (r ≫ t) q (fun x ↦ a (r.pt x) (l.pt x)) h
    (fun x ↦ by rw [SFT.pt_comp,ht _ _ (e x)])
  refine ⟨pullback.lift r u hu.symm,pullback.lift_fst ..,?_⟩
  intro x
  rw [← SFT.pt_comp,pullback.lift_snd]
  exact hx x

private theorem cancel_maps [Etale q.hom]
    (a b : R.ratPt → Y.ratPt → Y.ratPt) (h : ∀ r y, s.pt r = q.pt y → b r (a r y) = y)
    (u : pullback s q ⟶ pullback t q) (v : pullback t q ⟶ pullback s q)
    (fu : u ≫ pullback.fst t q = pullback.fst s q) (fv : v ≫ pullback.fst s q = pullback.fst t q)
    (gu : ∀ x : (pullback s q).ratPt, (pullback.snd t q).pt (u.pt x) =
        a ((pullback.fst s q).pt x) ((pullback.snd s q).pt x))
    (gv : ∀ x : (pullback t q).ratPt, (pullback.snd s q).pt (v.pt x) =
        b ((pullback.fst t q).pt x) ((pullback.snd t q).pt x)) : u ≫ v = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc,fv,fu,Category.id_comp]
  · rw [Category.id_comp]
    apply ret_faithful q
    · rw [Category.assoc,← pullback.condition,← Category.assoc,Category.assoc u v,fv,fu]
    · intro x
      rw [SFT.pt_comp,SFT.pt_comp,gv,gu,← SFT.pt_comp,fu]
      apply h
      rw [← SFT.pt_comp,← SFT.pt_comp,pullback.condition]

/-- An actual isomorphism in `SchFT ℂ` over the arrow model. The inverse is
algebraized independently, then both identities use étale faithfulness. -/
theorem algebraic_iso [Etale q.hom] [IsSeparated q.hom]
    (A : ArrowLaws44 N q act) (B : InverseData s t q act) :
    ∃ e : pullback s q ≅ pullback t q, e.hom ≫ pullback.fst t q = pullback.fst s q ∧
      ∀ x : (pullback s q).ratPt, (pullback.snd t q).pt (e.hom.pt x) =
        act ((pullback.fst s q).pt x) ((pullback.snd s q).pt x) := by
  obtain ⟨u,fu,gu⟩ := exists_map s t q act A.continuous A.target
  obtain ⟨v,fv,gv⟩ := exists_map t s q B.back B.continuous B.target
  exact ⟨⟨u,v,cancel_maps act B.back B.left u v fu fv gu gv,
    cancel_maps B.back act B.right v u fv fu gv gu⟩,fu,gu⟩

/-- The morphism of pullbacks acts on every test scheme by the same lift
as in `lift_comp` and `lift_unit`. -/
theorem iso_on_tests [Etale q.hom] [IsSeparated q.hom] (A : ArrowLaws44 N q act)
    (e : pullback s q ≅ pullback t q) (he : e.hom ≫ pullback.fst t q = pullback.fst s q)
    (eg : ∀ x : (pullback s q).ratPt, (pullback.snd t q).pt (e.hom.pt x) =
        act ((pullback.fst s q).pt x) ((pullback.snd s q).pt x))
    (r : P ⟶ R) (l : P ⟶ Y) (h : l ≫ q = r ≫ s) :
    pullback.lift r l h.symm ≫ e.hom ≫ pullback.snd t q = A.lift r l h := by
  apply ret_faithful q
  · rw [Category.assoc,Category.assoc,← pullback.condition,← Category.assoc e.hom,he,
      ← Category.assoc,pullback.lift_fst,(A.spec r l h).1]
  · intro x
    rw [SFT.pt_comp,SFT.pt_comp,eg,← SFT.pt_comp,← SFT.pt_comp,pullback.lift_fst,
      pullback.lift_snd,(A.spec r l h).2]

end Positive.TheoremSix.Isolated.Frame44
