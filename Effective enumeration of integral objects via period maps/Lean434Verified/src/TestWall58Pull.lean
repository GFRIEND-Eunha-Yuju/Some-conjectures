import TestWall58Frame
import TestDiscrepancy56Etale

/-! Pullback on divisorial modules is induced by pullback of rational functions.
The local equation can be chosen downstairs, before choosing a point upstairs. -/
noncomputable section
namespace Q478.Wall58
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56 Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000
variable (V W : ComplexVariety) (hn : V.IsNormal) (hw : W.IsNormal)
  (p : W.scheme ⟶ V.scheme) [IsFinite p] [Etale p] (D : WeilDivisor V.scheme)

attribute [local instance] fieldModule
local instance dom : IsDominant p := dominant p

include hn hw in
lemma pull_eqn (U : V.scheme.Opens) (f : V.scheme.functionFieldˣ)
    (he : ∀ E : PrimeDivisor V.scheme, E.1 ∈ U → V.scheme.ord f.val E.1 = D E)
    (F : PrimeDivisor W.scheme) (hF : F.1 ∈ p ⁻¹ᵁ U) :
    W.scheme.ord (functionFieldPullback p f.val) F.1 = lift p D F :=
  (ord_etale hn hw p F f.val f.ne_zero).trans (he (down p F) hF)

include hn hw in
theorem equations_pull (hd : HasEquations V D) : HasEquations W (lift p D) := by
  intro y
  obtain ⟨U,hx,f,he⟩ := hd (p y)
  exact ⟨p ⁻¹ᵁ U,hx,Units.map (functionFieldPullback p).toMonoidHom f,
    pull_eqn V W hn hw p D U f he⟩

lemma pull_mem (y : W.scheme) (a : V.scheme.functionField) (ha : a ∈ divSub V hn D (p y)) :
    functionFieldPullback p a ∈ divSub W hw (lift p D) y := by
  rw [mem_stalk_iff] at ha ⊢
  filter_upwards [p.continuous.continuousAt.eventually ha] with z hz
  by_cases h : a = 0
  · exact Or.inl (by rw [h, map_zero])
  right
  intro F e
  rw [ord_etale hn hw p F a h]
  exact hz.resolve_left h (down p F) (congrArg p e)

def pullStalk (y : W.scheme) :
    divMod V hn D (p y) →ₛₗ[p.map𝒪 y] divMod W hw (lift p D) y where
  toFun a := ⟨functionFieldPullback p a.val,pull_mem V W hn hw p D y a.val a.property⟩
  map_add' a b := Subtype.ext (map_add (functionFieldPullback p) a.val b.val)
  map_smul' r a := by
    apply Subtype.ext
    let t : V.scheme.presheaf.stalk (p y) := r
    let v : V.scheme.functionField := a.val
    change functionFieldPullback p (t • v) = p.stalkMap y t • functionFieldPullback p v
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, functionFieldPullback_stalk]

def pullDiv : ModSh.Map p.map𝒪 (divMod V hn D) (divMod W hw (lift p D)) where
  stalk := pullStalk V W hn hw p D
  good := by
    apply Sheets.map_pull_iff.mpr
    intro y s hs
    change (ratSheaf V.scheme).RegAt (p y) (fun x ↦ (s x).val) at hs
    change (ratSheaf W.scheme).RegAt y (fun z ↦ functionFieldPullback p (s (p z)).val)
    apply (fieldGerms W.scheme).regAt_modSh.mpr
    have h := (fieldGerms V.scheme).regAt_modSh.mp hs
    filter_upwards [p.continuous.continuousAt.eventually h] with z hz
    exact congrArg (functionFieldPullback p) hz

/-- Semilinear map sending a basis to a basis exhibits extension of scalars. -/
lemma bc_frame {R S M N : Type} [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module S N] {σ : R →+* S} (g : M →ₛₗ[σ] N) (v : M)
    (hv : Function.Bijective (LinearMap.toSpanSingleton R M v))
    (hw : Function.Bijective (LinearMap.toSpanSingleton S N (g v))) :
    OAI.NumberTheory.Transcendence.IsBC σ g := by
  have a := (OAI.NumberTheory.Transcendence.IsBC.iff_bijective_id _).mpr hv
  have b := (OAI.NumberTheory.Transcendence.IsBC.iff_bijective_id _).mpr hw
  apply a.of_comp g
  exact (b.comp (OAI.NumberTheory.Transcendence.IsBC.ringHom σ)).congr rfl
    fun r ↦ (map_smulₛₗ g r v).symm

theorem pullDiv_bc (hd : HasEquations V D) : (pullDiv V W hn hw p D).IsBC := by
  intro y
  obtain ⟨U,hx,f,he⟩ := hd (p y)
  let v : divMod V hn D (p y) := ⟨_,gen_mem V hn D U f he _ hx⟩
  let g := Units.map (functionFieldPullback p).toMonoidHom f
  refine bc_frame ((pullDiv V W hn hw p D) y) v (local_basis V hn D U f he _ hx v rfl) ?_
  refine local_basis W hw (lift p D) (p ⁻¹ᵁ U) g (pull_eqn V W hn hw p D U f he) y hx _ ?_
  exact map_inv₀ (functionFieldPullback p) f.val

#print axioms pullDiv_bc
#print axioms equations_pull
#print axioms pullDiv
end Q478.Wall58
