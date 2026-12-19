import PMEval42
import PMDetect42

/-! # The closed Banach spaces of bounded cocycles and the compact map between them

We test equations in the module stalks, so no comparison of ranks is needed
on components or on empty intersections. -/
noncomputable section
open Function Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open HolRing Positive.CartanPerturbation
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Positive.Nested42.Atlas
variable {X : Type} [TopologicalSpace X] [Plots X] {M : ModSh.{0,0,0} (HolSheaf X)}
  (A : Atlas M) {m n : ℕ}

lemma zero1 (i j : Fin A.size) (x : X) (hi : x ∈ A.U n i) (hj : x ∈ A.U n j) :
    A.read1 n 0 i j x = 0 := (A.patch i).read_zero (U := A.face n i j) ⟨hi,hj⟩

lemma add1 (f g : A.C1 n) (i j : Fin A.size) (x : X) (hi : x ∈ A.U n i) (hj : x ∈ A.U n j) :
    A.read1 n (f+g) i j x = A.read1 n f i j x + A.read1 n g i j x :=
  (A.patch i).read_add (U := A.face n i j) (f i j) (g i j) ⟨hi,hj⟩

lemma smul1 (a : ℂ) (f : A.C1 n) (i j : Fin A.size) (x : X)
    (hi : x ∈ A.U n i) (hj : x ∈ A.U n j) :
    A.read1 n (a • f) i j x = (HolSheaf X).holScalar a x () • A.read1 n f i j x :=
  (A.patch i).read_smul (U := A.face n i j) a (f i j) ⟨hi,hj⟩

/-- Ordinary Čech cocycles, with all ordered triples included. -/
def Z (n : ℕ) : Submodule ℂ (A.C1 n) where
  carrier := { f | ∀ i j k x, x ∈ A.U n i → x ∈ A.U n j → x ∈ A.U n k →
    A.read1 n f i j x + A.read1 n f j k x = A.read1 n f i k x }
  zero_mem' := by
    intro i j k x hi hj hk
    rw [A.zero1 i j x hi hj, A.zero1 j k x hj hk, A.zero1 i k x hi hk, add_zero]
  add_mem' := by
    intro f g hf hg i j k x hi hj hk
    rw [A.add1 f g i j x hi hj, A.add1 f g j k x hj hk, A.add1 f g i k x hi hk,
      add_add_add_comm, hf i j k x hi hj hk, hg i j k x hi hj hk]
  smul_mem' := by
    intro a f hf i j k x hi hj hk
    rw [A.smul1 a f i j x hi hj, A.smul1 a f j k x hj hk, A.smul1 a f i k x hi hk,
      ← smul_add, hf i j k x hi hj hk]

lemma closed_Z (hv : M.VB) (n : ℕ) : IsClosed (A.Z n : Set (A.C1 n)) := by
  let v := fun (i j k : Fin A.size) (f : A.C1 n) =>
    A.read1 n f i j + A.read1 n f j k - A.read1 n f i k
  have eq : (A.Z n : Set (A.C1 n)) = ⋂ i, ⋂ j, ⋂ k,
      {f | ∀ x ∈ A.face n i j ⊓ A.U n k, v i j k f x = 0} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq, v, Pi.sub_apply, Pi.add_apply, sub_eq_zero]
    exact ⟨fun h i j k x hx => h i j k x hx.1.1 hx.1.2 hx.2,
      fun h i j k x hi hj hk => h i j k x ⟨⟨hi,hj⟩,hk⟩⟩
  rw [eq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
    closed_zero hv _ (v i j k) ?_ ?_
  · rintro f x ⟨⟨hi,hj⟩,hk⟩
    exact ((A.reg1 f i j hi hj).add (A.reg1 f j k hj hk)).sub (A.reg1 f i k hi hk)
  · rintro x ⟨⟨hi,hj⟩,hk⟩ l
    simp only [v, Pi.sub_apply, Pi.add_apply, map_sub, map_add]
    exact ((A.cont1 id continuous_id i j hi hj l).add (A.cont1 id continuous_id j k hj hk l)).sub
      (A.cont1 id continuous_id i k hi hk l)

theorem restrict_mem (h : m ≤ n) (f : A.C1 n) (hf : f ∈ A.Z n) :
    A.restrict h f ∈ A.Z m := by
  intro i j k x hi hj hk
  rw [A.read_restrict h f i j hi hj, A.read_restrict h f j k hj hk, A.read_restrict h f i k hi hk]
  exact hf i j k x (A.mono h i hi) (A.mono h j hj) (A.mono h k hk)

def restrictZ (h : m ≤ n) : A.Z n →L[ℂ] A.Z m := (A.restrict h).restrict (A.restrict_mem h)

theorem compact_restrictZ [CManifold X] [CompactSpace X] (hv : M.VB) (h : m < n) :
    IsCompactOperator (A.restrictZ h.le) :=
  ((A.compact_restrict h).comp_clm (A.Z n).subtypeL).codRestrict (V := A.Z m)
    (fun x => A.restrict_mem h.le x x.property) (A.closed_Z hv m)
end Positive.Nested42.Atlas
