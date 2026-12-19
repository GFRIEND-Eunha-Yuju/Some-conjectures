import HiggsKernel
import DengTwist
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions

/-! # Deng, Theorem 6.1, Step 3: the last nonzero Higgs iterate

Unlike `Higgs.Grading.contraction` we compose *successive* Higgs arrows,
keeping the original source. The kernel below is that of a single outgoing
arrow, not the kernel of the joint Kodaira--Spencer contraction. Index `k`
counts steps down from `(p₀, ℓ-p₀)`; the final piece has zero outgoing map.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open Higgs
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} {E F G L M P : ModSh.{0,0,0} X.𝒪}

/-- Right-associated tensor powers, including the tensor unit in degree zero. -/
def power (M : ModSh.{0,0,0} X.𝒪) : ℕ → ModSh.{0,0,0} X.𝒪
  | 0 => X.𝒪.self
  | k+1 => M.tensor (power M k)

theorem power_vb (h : M.VB) (k : ℕ) : (power M k).VB := by
  induction k with
  | zero => exact X.𝒪.vb_self
  | succ k ih => exact h.tensor ih

/-- Tensoring a kernel inclusion with a bundle is still injective. -/
theorem kerTensor_inj (f : E.Hom F) (hP : P.VB) (x : X) :
    Function.Injective ((f.ker.subtype.tensor (.id P)) x) := by
  let := (hP x).free
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := P x)
    (f.ker.subtype x) (f.ker.subtype_injective x)

/-- Flatness is needed only for the tensor factor. No local freeness or
constant-rank hypothesis on the Higgs kernel or image. The factor is a
morphism of sheaves, not just a family of pointwise choices. -/
theorem kerTensor_factor (f : E.Hom F) (hP : P.VB) (u : L.Hom (E.tensor P))
    (hz : (f.tensor (.id P)).comp u = 0) :
    ∃ v : L.Hom (f.ker.mod.tensor P), (f.ker.subtype.tensor (.id P)).comp v = u := by
  let j := f.ker.subtype.tensor (.id P)
  let b := j.codRestrict j.range (fun _ v => ⟨v,rfl⟩)
  let e := ModSh.Equiv.ofBijective b (fun x => ⟨fun _ _ h =>
    kerTensor_inj f hP x (congrArg Subtype.val h), by
      rintro ⟨_,v,rfl⟩; exact ⟨v,rfl⟩⟩)
  have hm (x : X) (v : L x) : u x v ∈ j.range x := by
    let := (hP x).free
    have hex := Module.Flat.rTensor_exact (P x) (f x).exact_subtype_ker_map
    apply (hex (u x v)).mp
    exact congrArg (fun w => w.stalk x v) hz
  refine ⟨e.symm.toHom.comp (u.codRestrict j.range hm), ?_⟩
  apply ModSh.Hom.ext
  funext x
  apply LinearMap.ext
  intro v
  exact congrArg Subtype.val ((e x).apply_symm_apply ⟨u x v,hm x v⟩)

/-- A finite string of actual graded sheaves. `rest k` is the target piece
of the `k`th arrow. Padding beyond the bottom has zero differential. -/
structure Chain (M E : ModSh.{0,0,0} X.𝒪) where
  p₀ : ℕ
  rest : ℕ → ModSh.{0,0,0} X.𝒪
  arrow : ∀ k : ℕ, (Nat.casesOn (motive := fun _ => ModSh.{0,0,0} X.𝒪) k E rest).Hom ((rest k).tensor M)
  bottom : ∀ k, p₀ ≤ k → arrow k = 0

namespace Chain

def stop (M E : ModSh.{0,0,0} X.𝒪) : Chain M E where
  p₀ := 0
  rest _ := E
  arrow _ := 0
  bottom _ _ := rfl

def prepend (f : E.Hom (F.tensor M)) (C : Chain M F) : Chain M E where
  p₀ := C.p₀ + 1
  rest k := Nat.casesOn (motive := fun _ => ModSh.{0,0,0} X.𝒪) k F C.rest
  arrow
    | 0 => f
    | k+1 => C.arrow k
  bottom
    | 0, h => by omega
    | k+1, h => C.bottom k (Nat.le_of_succ_le_succ h)

/-- Use the very arrows of `HiggsKernel`, ignoring the auxiliary pairings.
`stop` also permits the empty string when the initial degree is zero. -/
def ofGrading [IsIntegral X] {E : ModSh.{0,0,0} X.𝒪} : Grading M E → Chain M E
  | .last a => prepend a.θ (stop M _)
  | .cons a t => prepend a.θ (ofGrading t)

variable (C : Chain M E)

def piece (k : ℕ) : ModSh.{0,0,0} X.𝒪 := Nat.casesOn (motive := fun _ => ModSh.{0,0,0} X.𝒪) k E C.rest

def θ (k : ℕ) : (C.piece k).Hom ((C.piece (k+1)).tensor M) := C.arrow k

/-- One step of (6.7), with the newest differential first. -/
def step (k : ℕ) : ((C.piece k).tensor (power M k)).Hom
    ((C.piece (k+1)).tensor (power M (k+1))) :=
  ((C.piece (k+1)).tensorAssoc M (power M k)).toHom.comp
    ((C.θ k).tensor (.id (power M k)))

/-- (6.8); take `i = id` for (6.7). -/
def κ (i : L.Hom E) : (k : ℕ) → L.Hom ((C.piece k).tensor (power M k))
  | 0 => E.tensorRid.symm.toHom.comp i
  | k+1 => (C.step k).comp (κ i k)

variable (i : L.Hom E)

theorem κ_zero_apply (x : X) (v : L x) : C.κ i 0 x v = i x v ⊗ₜ[X.𝒪 x] (1 : X.𝒪 x) := rfl

theorem κ_zero_ne (hi : i ≠ 0) : C.κ i 0 ≠ 0 := by
  intro h
  apply hi
  apply ModSh.Hom.ext
  funext x
  apply LinearMap.ext
  intro v
  apply (E.tensorRid.symm x).injective
  rw [ModSh.Hom.zero_stalk, LinearMap.zero_apply, map_zero]
  exact congrArg (fun w => w.stalk x v) h

theorem κ_above {k : ℕ} (h : C.p₀ < k) : C.κ i k = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    have hz : C.θ k = 0 := C.bottom k (by omega)
    rw [κ,step,hz]
    apply ModSh.Hom.ext
    funext x
    simp

theorem κ_succ_eq_zero {k : ℕ} : C.κ i (k+1) = 0 ↔
    ((C.θ k).tensor (.id (power M k))).comp (C.κ i k) = 0 := by
  rw [κ, step, ModSh.Hom.comp_assoc]
  constructor
  · intro h
    apply ModSh.Hom.ext
    funext x
    apply LinearMap.ext
    intro v
    apply ((C.piece (k+1)).tensorAssoc M (power M k) x).injective
    rw [ModSh.Hom.zero_stalk, LinearMap.zero_apply, map_zero]
    exact congrArg (fun w => w.stalk x v) h
  · intro h
    rw [h]
    apply ModSh.Hom.ext
    funext x
    simp

theorem κ_one_eq_zero : C.κ i 1 = 0 ↔ (C.θ 0).comp i = 0 := by
  rw [C.κ_succ_eq_zero]
  have he : ((C.θ 0).tensor (.id (power M 0))).comp (C.κ i 0) =
      ((C.piece 1).tensor M).tensorRid.symm.toHom.comp ((C.θ 0).comp i) := by
    apply ModSh.Hom.ext
    funext x
    apply LinearMap.ext
    intro v
    rw [ModSh.Hom.comp_stalk, LinearMap.comp_apply, κ_zero_apply, ModSh.Hom.tensor_tmul]
    rfl
  rw [he]
  constructor
  · intro h
    apply ModSh.Hom.ext
    funext x
    apply LinearMap.ext
    intro v
    apply (((C.piece 1).tensor M).tensorRid.symm x).injective
    rw [ModSh.Hom.zero_stalk, LinearMap.zero_apply, map_zero]
    exact congrArg (fun w => w.stalk x v) h
  · intro h
    rw [h]
    apply ModSh.Hom.ext
    funext x
    simp

/-- All orders are considered, not just orders below an arbitrary cutoff. -/
theorem exists_max (hi : i ≠ 0) :
    ∃ k ≤ C.p₀, C.κ i k ≠ 0 ∧ ∀ j, k < j → C.κ i j = 0 := by
  classical
  let Q := fun k => C.κ i k ≠ 0
  refine ⟨Nat.findGreatest Q C.p₀, Nat.findGreatest_le _,
    Nat.findGreatest_spec (Nat.zero_le _) (show Q 0 from C.κ_zero_ne i hi), ?_⟩
  intro j hj
  by_cases h : j ≤ C.p₀
  · exact not_ne_iff.mp (Nat.findGreatest_is_greatest hj h)
  exact C.κ_above i (not_le.mp h)

theorem zero_iff {k : ℕ} (hn : C.κ i k ≠ 0) (hz : C.κ i (k+1) = 0) :
    k = 0 ↔ i.range ≤ (C.θ 0).ker := by
  rw [ModSh.Hom.range_le_ker_iff, ← C.κ_one_eq_zero i]
  refine ⟨fun h => by subst k; exact hz, fun h => ?_⟩
  have van (j : ℕ) : C.κ i (j+1) = 0 := by
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [κ, ih]
      apply ModSh.Hom.ext
      funext x
      simp
  cases k with
  | zero => rfl
  | succ j => exact (hn (van j)).elim

/-- The actual kernel tensor on the whole scheme, even at a rank jump. -/
theorem last_factor (hM : M.VB) {k : ℕ} (hz : C.κ i (k+1) = 0) :
    ∃ v : L.Hom ((C.θ k).ker.mod.tensor (power M k)),
      ((C.θ k).ker.subtype.tensor (.id (power M k))).comp v = C.κ i k :=
  kerTensor_factor _ (power_vb hM k) _ ((C.κ_succ_eq_zero i).mp hz)

end Chain

/-- The initial iterate is nonzero exactly when the source map is nonzero. -/
theorem grading_zero_ne [IsIntegral X] (C : Grading M E) (i : L.Hom E)
    (hi : i ≠ 0) : (Chain.ofGrading C).κ i 0 ≠ 0 :=
  (Chain.ofGrading C).κ_zero_ne i hi

/-- The last nonzero iterate for an actual finite Higgs grading from HiggsKernel.
This uses its consecutive θ arrows, not the joint contraction or its evaluation
pairings. No comparison or bigness input is used; the initial map is required
to be nonzero. -/
theorem grading_max_iterate [IsIntegral X] (C : Grading M E) (i : L.Hom E)
    (hi : i ≠ 0) :
    ∃ k ≤ (Chain.ofGrading C).p₀,
      (Chain.ofGrading C).κ i k ≠ 0 ∧
      (Chain.ofGrading C).κ i (k+1) = 0 := by
  obtain ⟨k,hk,hn,hmax⟩ := (Chain.ofGrading C).exists_max i hi
  exact ⟨k,hk,hn,hmax (k+1) (by omega)⟩

/-- At the maximal order, the image factors through the tensor of the actual
single-arrow Higgs kernel, including where its rank jumps. -/
theorem grading_last_factor [IsIntegral X] (C : Grading M E) (hM : M.VB)
    (i : L.Hom E) (hi : i ≠ 0) :
    ∃ k ≤ (Chain.ofGrading C).p₀,
      (Chain.ofGrading C).κ i k ≠ 0 ∧
      ∃ v : L.Hom (((Chain.ofGrading C).θ k).ker.mod.tensor (power M k)),
        (((Chain.ofGrading C).θ k).ker.subtype.tensor (.id (power M k))).comp v =
          (Chain.ofGrading C).κ i k := by
  obtain ⟨k,hk,hn,hnext⟩ := grading_max_iterate C i hi
  exact ⟨k,hk,hn,(Chain.ofGrading C).last_factor i hM hnext⟩

/-- The zero-step endpoint is exactly the image-in-kernel condition. The
nonzero-maximal-iterate hypothesis is what rules out zero steps when that
condition fails. -/
theorem grading_zero_iff_kernel [IsIntegral X] (C : Grading M E)
    (i : L.Hom E) {k : ℕ} (hn : (Chain.ofGrading C).κ i k ≠ 0)
    (hz : (Chain.ofGrading C).κ i (k+1) = 0) :
    k = 0 ↔ i.range ≤ ((Chain.ofGrading C).θ 0).ker :=
  (Chain.ofGrading C).zero_iff i hn hz

#print axioms kerTensor_factor
#print axioms Chain.exists_max
#print axioms Chain.last_factor
#print axioms grading_max_iterate
#print axioms grading_last_factor
#print axioms grading_zero_iff_kernel
end Positive.Active.Deng
end
