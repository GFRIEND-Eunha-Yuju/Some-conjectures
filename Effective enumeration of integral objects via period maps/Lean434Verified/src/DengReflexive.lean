import DengKernelGeneration

/-! # Testing the terminal Higgs kernel using reflexive powers

Weak positivity generally supplies sections of a *double dual*. A section
of the hull need not come from a section of the original symmetric power.
We extend the pairing on the first factor instead, and test only the image
of the evaluation map at the generic point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace KernelSym
section Ringed
variable {Y : Type} [TopologicalSpace Y] {R : RingSh.{0,0} (TopSite Y)}
  {M N : ModSh.{0,0,0} R} (h : M.FP) (hd : (h.ihom R.self).FP)

/-- The sheaf-theoretic double dual, not a pointwise choice of hull. -/
abbrev hull := hd.ihom R.self

/-- Canonical map to the double dual, without injectivity assumptions. -/
def intoHull : M.Hom (hull h hd) := hd.curry (h.eval R.self).flip

/-- Extend on the left: transpose the original pairing, then evaluate. -/
def hullPairing (e : M.Pairing N R.self) : (hull h hd).Pairing N R.self :=
  (hd.eval R.self).precomp (.id _) (h.curry e.flip)

@[simp] theorem hullPairing_intoHull (e : M.Pairing N R.self) (x : Y) (m : M x) (n : N x) :
    hullPairing h hd e x (intoHull h hd x m) n = e x m n := rfl
end Ringed

variable {X : Scheme.{0}} [IsIntegral X] {M N : ModSh.{0,0,0} X.𝒪}
local notation "η" => genericPoint X

/-- Generation of a twisted hull implies that every functional obtained
from the given pairing is spanned by line-valued global homomorphisms.
No codimension-two extension argument or reflexivity of M or N is needed. -/
theorem span_of_hull (e : M.Pairing N X.𝒪.self) (h : M.FP) (hd : (h.ihom X.𝒪.self).FP)
    (L : X.Line) (hgen : GeneratedAtGeneric ((hull h hd).twist L)) (m : M η) :
    e η m ∈ Submodule.span (X.𝒪 η)
      (Set.range fun q : N.Hom L.toMod => (show Dual (X.𝒪 η) (N η) from q η)) := by
  let P := twistPairing (hullPairing h hd e) L
  have hv := hgen.ge (Submodule.mem_top (R := X.𝒪 η)
    (M := (hull h hd).twist L η) (x := intoHull h hd η m))
  change P η (intoHull h hd η m) ∈ _
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (P η) hv)
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  exact ⟨P.applySections a,rfl⟩
end KernelSym
open KernelSym
variable {X : Scheme.{0}} [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  [CharZero X.Fn] {D K : ModSh.{0,0,0} X.𝒪}
local notation "η" => genericPoint X

/-- The generic pairing need only cover the dual. Global sections are taken
on the double dual of the symmetric power; in particular no lifting of them
through `intoHull` is assumed. -/
theorem dualTests_of_reflexive_pairing (e : D.Pairing K X.𝒪.self)
    (he : Function.Surjective (e η)) (T : X.Line)
    (h : ∀ s : ℕ, 0 < s → ∃ b : ℕ, 0 < b ∧ ∃ hp : (symSheaf D (s*b)).FP,
      ∃ hd : (hp.ihom X.𝒪.self).FP, GeneratedAtGeneric ((hull hp hd).twist (T^b))) :
    DualTests K := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  apply dualTests_of_generic_powers T
  intro s hs
  obtain ⟨b,hb,hp,hd,hgen⟩ := h s hs
  refine ⟨b,hb,fun f => ?_⟩
  obtain ⟨w,hw⟩ := he f
  have hn : ((s*b).factorial : X.𝒪 η) ≠ 0 :=
    (show ((s*b).factorial : X.Fn) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  apply (Submodule.smul_mem_iff _ hn).mp
  let z : Sym[X.𝒪 η]^(s*b) (D η) := SymmetricPower.tprod (X.𝒪 η) (fun _ => w)
  have hv : ((s*b).factorial : X.𝒪 η) • (fun v => (f v) ^ (s*b)) =
      diagonal (s*b) (pairing e (s*b) η z) := by
    funext v
    change _ = matchPair (s*b) (e η) z (SymmetricPower.tprod (X.𝒪 η) (fun _ => v))
    unfold z
    rw [matchPair_diag, hw]
    rfl
  rw [hv]
  have hz := span_of_hull (pairing e (s*b)) hp hd (T^b) hgen z
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (diagonal (s*b)) hz)
  rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
  exact ⟨(quotient K (s*b)).postcomp q,rfl⟩

/-- Weak positivity in the generic-generation formulation, for one fixed
auxiliary twist and the genuine reflexive symmetric powers of K dual. -/
def ReflexiveGeneration (hK : K.FP) (T : X.Line) : Prop :=
  ∀ s : ℕ, 0 < s → ∃ b : ℕ, 0 < b ∧ ∃ hp : (symSheaf (hK.ihom X.𝒪.self) (s*b)).FP,
    ∃ hd : (hp.ihom X.𝒪.self).FP, GeneratedAtGeneric ((hull hp hd).twist (T^b))

theorem ReflexiveGeneration.dualTests {hK : K.FP} {T : X.Line}
    (h : ReflexiveGeneration hK T) : DualTests K :=
  dualTests_of_reflexive_pairing (hK.eval X.𝒪.self) (fun f => ⟨f,rfl⟩) T h

#print axioms KernelSym.span_of_hull
#print axioms dualTests_of_reflexive_pairing
#print axioms ReflexiveGeneration.dualTests
end Positive.Active.Deng
