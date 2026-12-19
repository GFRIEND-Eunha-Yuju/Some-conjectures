import GenusHyperplane40
import OAI.NumberTheory.Transcendence.Geo.An.HolDomain

/-! # An algebraic Cartier quotient suffices for generation

The only analytic finiteness input is H¹ of the original bundle. No model
of it or of its ambient twists is assumed. The quotient need not be locally
free on the ambient space. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Proper
open CategoryTheory.Limits
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 7000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng.AlgebraicBlocks
open FinitePresent
namespace CartierSlice
section
variable {X : Type} [TopologicalSpace X] {R : RingSh.{0} (TopSite X)}
    {M N Q : ModSh.{0,0,0} R} {k : Type} [Field k] (α : k →+* R.Sections)

theorem finite_middle {u : M.Hom N} {v : N.Hom Q} (e : ModSh.ShortExact u v)
    (hm : FinH1 α M) (hq : FinH1 α Q) : FinH1 α N := by
  let _ := M.scalar α
  let _ := N.scalar α
  let _ := Q.scalar α
  exact Cx.finite_middle (u.HLinear α 1) (v.HLinear α 1) (e.les.mid 1) hm hq

variable [∀ x, IsLocalRing (R x)] {L : LineBundle R}

/-- Twist a fixed restriction sequence. The stalk maps are unchanged. -/
theorem twist_step (x : X) {u : M.Hom (M.twist L)} {v : (M.twist L).Hom Q}
    (e : ModSh.ShortExact u v)
    (hx : LinearMap.range (u x) ≤ IsLocalRing.maximalIdeal (R x) •
      (⊤ : Submodule (R x) (M.twist L x))) (n : ℕ) :
    ∃ (a : (M.twist (L ^ n)).Hom (M.twist (L ^ (n+1))))
      (b : (M.twist (L ^ (n+1))).Hom (Q.twist (L ^ n))), ModSh.ShortExact a b ∧
        LinearMap.range (a x) ≤ IsLocalRing.maximalIdeal (R x) •
          (⊤ : Submodule (R x) (M.twist (L ^ (n+1)) x)) := by
  rw [pow_succ, ← ModSh.twist_twist]
  exact ⟨u.twist _, v.twist _, ⟨e.inj, e.exact, e.surj⟩, hx⟩

theorem span_of_quotient (x : X) (hM : M.VB) (hf : FinH1 α M)
    {u : M.Hom (M.twist L)} {v : (M.twist L).Hom Q} (e : ModSh.ShortExact u v)
    (hx : LinearMap.range (u x) ≤ IsLocalRing.maximalIdeal (R x) •
      (⊤ : Submodule (R x) (M.twist L x)))
    (hq : ∀ n : ℕ, FinH1 α (Q.twist (L ^ n)))
    (he : ∀ᶠ n : ℕ in atTop, (Q.twist (L ^ n)).Generated ∧ Subsingleton ((Q.twist (L ^ n)).H 1)) :
    lineSpan M x = ⊤ := by
  choose a b hab hx' using fun n ↦ twist_step x e hx n
  have hf' : ∀ n : ℕ, FinH1 α (M.twist (L ^ n)) := by
    intro n
    induction n with
    | zero => rwa [pow_zero, ModSh.twist_one]
    | succ n ih => exact finite_middle α (hab n) ih (hq n)
  exact span_from_slices α x hM (fun n ↦ L ^ n) (fun n ↦ Q.twist (L ^ n))
    a b hab hx' (Eventually.of_forall hf').frequently he

/-- The actual Cartier quotient, without any assumption on the size of the zero locus. -/
theorem span_of_section [∀ y, IsDomain (R y)] (x : X) (hM : M.VB) (hf : FinH1 α M)
    {s : R.Raw} (hs : L.Reg s) (hne : ∀ y, s y ≠ 0)
    (hx : s x ∈ IsLocalRing.maximalIdeal (R x))
    (hq : ∀ n : ℕ, FinH1 α ((M.smulMap _ hs).range.quotient.twist (L ^ n)))
    (he : ∀ᶠ n : ℕ in atTop, ((M.smulMap _ hs).range.quotient.twist (L ^ n)).Generated ∧
      Subsingleton (((M.smulMap _ hs).range.quotient.twist (L ^ n)).H 1)) :
    lineSpan M x = ⊤ := by
  let u := M.smulMap _ hs
  have hi (y : X) : Injective (u y) := by
    let _ := (hM y).free
    exact smul_right_injective (M y) (hne y)
  have e : ModSh.ShortExact u u.range.mkQ :=
    ⟨hi, fun y ↦ LinearMap.exact_map_mkQ_range (u y), u.range.mkQ_surjective⟩
  refine span_of_quotient α x hM hf e ?_ hq he
  rintro _ ⟨w,rfl⟩
  exact Submodule.smul_mem_smul hx (Submodule.mem_top (x := w))
end

section Projective
variable {Y : SchFT ℂ} [IsProjective Y.π] [Smooth Y.π]
local notation "φ" => Y.π.anHolMap cxPt
local notation "𝓐" => HolSheaf Y.ratPt
variable {A : ModSh.{0,0,0} Y.X.𝒪} {Q : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    {ι : Type} [Finite ι] (g : Y.X ⟶ PSpace ι) [IsClosedImmersion (prod.lift Y.π g)]
local notation "K" => g.lineMap (PSpace.O1 ι)
local notation "Λ" => RingSh.Map.lineMap (Y.π.anHolMap cxPt) (g.lineMap (PSpace.O1 ι))

/-- Transfer all low-twist finiteness and the high-twist vanishing and generation
from a single algebraic *coherent* model of the slice quotient. -/
theorem restrictions (ha : A.FP) {v : ModSh.Map φ A Q} (hv : v.IsBC) :
    (∀ n : ℕ, FinH1 (𝓐).holScalar (Q.twist ((Λ) ^ n))) ∧
    ∀ᶠ n : ℕ in atTop, (Q.twist ((Λ) ^ n)).Generated ∧ Subsingleton ((Q.twist ((Λ) ^ n)).H 1) := by
  have := IsProjective.isProper Y.π
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have hK : (K).IsAmple :=
    (show (K).IsVeryAmple Y.π from ⟨ι,inferInstance,g,inferInstance,.refl _⟩).isAmple
  let : QC.GAGA := @QC.GAGA.assemblyStep RungeVanishing.assemblyStep
  constructor
  · intro n
    rw [← map_pow]
    let := (A.twist ((K) ^ n)).scalar Y.π.spSections
    let := (Q.twist ((φ).lineMap ((K) ^ n))).scalar (𝓐).holScalar
    have hc := (comparison Y cxPt).module _ (ha.twist ((K) ^ n)) (hv.twist _) 1
    have := QC.FiniteFor.finite_H (QC.finite_projective Y.π) (ha.twist ((K) ^ n)) 1
    exact hc.finite
  filter_upwards [hK.eventually_generated ha.qc ha.ft, Twists.vanishing_affine Y.π g ha] with n hn hvan
  rw [← map_pow]
  refine ⟨(hv.twist _).isPullOn.generatedOn (U := Set.univ) (fun _ _ ↦ trivial) hn, ?_⟩
  let := (A.twist ((K) ^ n)).scalar Y.π.spSections
  let := (Q.twist ((φ).lineMap ((K) ^ n))).scalar (𝓐).holScalar
  have hc := (comparison Y cxPt).module _ (ha.twist ((K) ^ n)) (hv.twist _) 1
  have he := hc.bijective (by rw [cxPt,Sp.toRingHom_pt]; exact bijective_id)
  have : Subsingleton ((A.twist ((K) ^ n)).H 1) := hvan 1 (by decide)
  exact he.2.subsingleton

/-- Algebraize only the single divisor quotient at the requested point. -/
theorem span_from_model (x : Y.ratPt) {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    (hF : F.VB) (hf : FinH1 (𝓐).holScalar F)
    {s : (𝓐).Raw} (hs : (Λ).Reg s) (hne : ∀ y, s y ≠ 0)
    (hx : s x ∈ IsLocalRing.maximalIdeal ((𝓐) x))
    (ha : A.FP) {v : ModSh.Map φ A (F.smulMap _ hs).range.quotient} (hv : v.IsBC) :
    lineSpan F x = ⊤ := by
  obtain ⟨hq,he⟩ := restrictions g ha hv
  have : ∀ y, IsDomain (HolSheaf Y.ratPt y) := fun y => inferInstanceAs (IsDomain (HolOs y))
  exact span_of_section (𝓐).holScalar x hF hf hs hne hx hq he
end Projective
#print axioms span_from_model
end CartierSlice
end Positive.Active.Deng.AlgebraicBlocks
end
