import PMBanach42
import PMScalar42

/-! # Realizing bounded coordinates as regular germs on chart domains -/
noncomputable section
open Filter Function Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open HolRing Positive.CartanPerturbation
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Positive.Nested42
variable {X : Type} [TopologicalSpace X] [Plots X] {M : ModSh.{0,0,0} (HolSheaf X)}
  {U V : Opens X} {x : X}
namespace Patch
variable (P : Patch M)

def read (U : Opens X) (f : P.J → BH U) : M.Raw :=
  fun x => P.synth x (fun k => germBH U (f k) x)

lemma read_reg (f : P.J → BH U) (hx : x ∈ U) (hy : x ∈ P.e.source) : M.RegAt x (P.read U f) :=
  P.synth_reg hy (fun k => germBH U (f k)) fun _ => germBH_reg _ hx

lemma read_zero (hx : x ∈ U) : P.read U 0 x = 0 := by
  unfold read
  simp only [Pi.zero_apply, germBH_zero hx]
  exact map_zero (P.synth x)

lemma read_add (f g : P.J → BH U) (hx : x ∈ U) :
    P.read U (f+g) x = P.read U f x + P.read U g x := by
  unfold read
  simp only [Pi.add_apply, germBH_add _ _ hx]
  exact map_add (P.synth x) (fun k => germBH U (f k) x) (fun k => germBH U (g k) x)

lemma read_smul (a : ℂ) (f : P.J → BH U) (hx : x ∈ U) :
    P.read U (a • f) x = (HolSheaf X).holScalar a x () • P.read U f x := by
  unfold read
  simp only [Pi.smul_apply, germBH_smul _ _ hx]
  exact map_smul (P.synth x) (algebraMap ℂ (HolSheaf X x) a) (fun k => germBH U (f k) x)

lemma read_pull (h : U ≤ V) (f : P.J → BH V) (hx : x ∈ U) :
    P.read U (fun k => BH.pull (holInclusion h) (f k)) x = P.read V f x := by
  unfold read
  simp only [germBH_pull h _ hx]

lemma read_continuous {E : Type} [TopologicalSpace E] (f : E → P.J → BH U)
    (hf : Continuous f) (hx : x ∈ U) (l : M x →ₗ[HolSheaf X x] HolSheaf X x) :
    Continuous (fun a => value (l (P.read U (f a) x))) := by
  simp only [read, P.synth_value, germBH_val _ hx]
  refine continuous_finsetSum _ fun k _ => Continuous.mul ?_ continuous_const
  exact (continuous_subtype_val.comp ((continuous_apply k).comp hf)).eval continuous_const

lemma read_lift [CompactSpace X] (h : closure (U : Set X) ⊆ V)
    (hV : (V : Set X) ⊆ P.e.source) (s : M.Raw) (hs : ∀ x ∈ V, M.RegAt x s) :
    ∃ f : P.J → BH U, ∀ x ∈ U, P.read U f x = s x := by
  obtain ⟨g,hg,he⟩ := P.coordinates hV s hs
  choose f hf using fun k => germBH_lift h (g k) (hg k)
  refine ⟨f,fun x hx => ?_⟩
  exact (congrArg (P.synth x) (funext fun k => hf k x hx)).trans (he x (h (subset_closure hx)))
end Patch

namespace Atlas
variable (A : Atlas M) {n m : ℕ}

abbrev read0 (n : ℕ) (f : A.C0 n) (i : Fin A.size) := (A.patch i).read (A.U n i) (f i)
abbrev read1 (n : ℕ) (f : A.C1 n) (i j : Fin A.size) := (A.patch i).read (A.face n i j) (f i j)

lemma reg0 (f : A.C0 n) (i : Fin A.size) (hi : x ∈ A.U n i) : M.RegAt x (A.read0 n f i) :=
  (A.patch i).read_reg _ hi (A.sub n i hi)
lemma reg1 (f : A.C1 n) (i j : Fin A.size) (hi : x ∈ A.U n i) (hj : x ∈ A.U n j) :
    M.RegAt x (A.read1 n f i j) :=
  (A.patch i).read_reg _ (show x ∈ A.face n i j from ⟨hi,hj⟩) (A.sub n i hi)

lemma read_restrict (h : m ≤ n) (f : A.C1 n) (i j : Fin A.size)
    (hi : x ∈ A.U m i) (hj : x ∈ A.U m j) :
    A.read1 m (A.restrict h f) i j x = A.read1 n f i j x :=
  (A.patch i).read_pull (A.face_le h i j) (f i j) ⟨hi,hj⟩

lemma cont0 {E : Type} [TopologicalSpace E] (f : E → A.C0 n) (hf : Continuous f)
    (i : Fin A.size) (hi : x ∈ A.U n i) (l : M x →ₗ[HolSheaf X x] HolSheaf X x) :
    Continuous (fun a => value (l (A.read0 n (f a) i x))) :=
  (A.patch i).read_continuous (fun a => f a i) ((continuous_apply i).comp hf) hi l

lemma cont1 {E : Type} [TopologicalSpace E] (f : E → A.C1 n) (hf : Continuous f)
    (i j : Fin A.size) (hi : x ∈ A.U n i) (hj : x ∈ A.U n j)
    (l : M x →ₗ[HolSheaf X x] HolSheaf X x) :
    Continuous (fun a => value (l (A.read1 n (f a) i j x))) :=
  (A.patch i).read_continuous (fun a => f a i j)
    ((continuous_apply j).comp ((continuous_apply i).comp hf))
    (show x ∈ A.face n i j from ⟨hi,hj⟩) l
end Atlas
end Positive.Nested42
