import PMCocycles42

/-! # The closed relation of a middle cocycle and an inner primitive

Project from this closed subspace rather than trying to norm the cohomology
or to show that Čech coboundaries form a closed subspace. On a smaller
cover every individual regular primitive is bounded in each coordinate.
This avoids a bounded splitting theorem and bounds on changes of frame.
-/
noncomputable section
open Function Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open HolRing Positive.CartanPerturbation
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Positive.Nested42.Atlas
variable {X : Type} [TopologicalSpace X] [Plots X] {M : ModSh.{0,0,0} (HolSheaf X)} (A : Atlas M)

lemma inner (i : Fin A.size) : A.U 0 i ≤ A.U 1 i := A.mono (Nat.zero_le 1) i

/-- A closed relation, not the image of a continuous linear map. -/
def relations : Submodule ℂ (A.C0 0 × A.Z 1) where
  carrier := {p | ∀ i j x, x ∈ A.U 0 i → x ∈ A.U 0 j →
    A.read0 0 p.1 i x - A.read0 0 p.1 j x = A.read1 1 p.2.val i j x}
  zero_mem' := by
    intro i j x hi hj
    change (A.patch i).read (A.U 0 i) 0 x - (A.patch j).read (A.U 0 j) 0 x = A.read1 1 0 i j x
    rw [(A.patch i).read_zero hi, (A.patch j).read_zero hj, sub_self,
      A.zero1 i j x (A.inner i hi) (A.inner j hj)]
  add_mem' := by
    rintro ⟨s,f⟩ ⟨t,g⟩ hs ht i j x hi hj
    have h (k : Fin A.size) (hk : x ∈ A.U 0 k) :
        A.read0 0 (s + t) k x = A.read0 0 s k x + A.read0 0 t k x :=
      (A.patch k).read_add (s k) (t k) hk
    change A.read0 0 (s + t) i x - A.read0 0 (s + t) j x = A.read1 1 (f.val + g.val) i j x
    rw [h i hi, h j hj, add_sub_add_comm, A.add1 f.val g.val i j x (A.inner i hi) (A.inner j hj)]
    exact congrArg₂ (· + ·) (hs i j x hi hj) (ht i j x hi hj)
  smul_mem' := by
    rintro a ⟨s,f⟩ hs i j x hi hj
    have h (k : Fin A.size) (hk : x ∈ A.U 0 k) :
        A.read0 0 (a • s) k x = (HolSheaf X).holScalar a x () • A.read0 0 s k x :=
      (A.patch k).read_smul a (s k) hk
    change A.read0 0 (a • s) i x - A.read0 0 (a • s) j x = A.read1 1 (a • f.val) i j x
    rw [h i hi, h j hj, ← smul_sub, A.smul1 a f.val i j x (A.inner i hi) (A.inner j hj)]
    exact congrArg (fun z : M x => (HolSheaf X).holScalar a x () • z) (hs i j x hi hj)

lemma closed_relations (hv : M.VB) : IsClosed (A.relations : Set (A.C0 0 × A.Z 1)) := by
  let v := fun (i j : Fin A.size) (p : A.C0 0 × A.Z 1) =>
    A.read0 0 p.1 i - A.read0 0 p.1 j - A.read1 1 p.2.val i j
  have eq : (A.relations : Set (A.C0 0 × A.Z 1)) = ⋂ i, ⋂ j,
      {p | ∀ x ∈ A.face 0 i j, v i j p x = 0} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq, v, Pi.sub_apply, sub_eq_zero]
    exact ⟨fun h i j x hx => h i j x hx.1 hx.2, fun h i j x hi hj => h i j x ⟨hi,hj⟩⟩
  rw [eq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => closed_zero hv _ (v i j) ?_ ?_
  · rintro p x ⟨hi,hj⟩
    exact ((A.reg0 p.1 i hi).sub (A.reg0 p.1 j hj)).sub
      (A.reg1 p.2.val i j (A.inner i hi) (A.inner j hj))
  · rintro x ⟨hi,hj⟩ l
    simp only [v, Pi.sub_apply, map_sub]
    exact ((A.cont0 Prod.fst continuous_fst i hi l).sub (A.cont0 Prod.fst continuous_fst j hj l)).sub
      (A.cont1 (fun p : A.C0 0 × A.Z 1 => p.2.val) (continuous_subtype_val.comp continuous_snd)
        i j (A.inner i hi) (A.inner j hj) l)

/-- No claim that the projected subspace is closed. -/
def projection : A.relations →L[ℂ] A.Z 1 :=
  (ContinuousLinearMap.snd ℂ (A.C0 0) (A.Z 1)).comp A.relations.subtypeL

lemma in_range [CompactSpace X] (f : A.Z 1) (s : Fin A.size → M.Raw)
    (hs : ∀ i, ∀ x ∈ A.U 1 i, M.RegAt x (s i))
    (hd : ∀ i j x, x ∈ A.U 1 i → x ∈ A.U 1 j → s i x - s j x = A.read1 1 f.val i j x) :
    f ∈ Set.range A.projection := by
  choose g hg using fun i => (A.patch i).read_lift (U := A.U 0 i) (V := A.U 1 i)
    (A.step 0 i) (A.sub 1 i) (s i) (hs i)
  refine ⟨⟨(g,f),?_⟩,rfl⟩
  intro i j x hi hj
  exact (congrArg₂ (· - ·) (hg i x hi) (hg j x hj)).trans (hd i j x (A.inner i hi) (A.inner j hj))

lemma of_range (f : A.Z 1) (h : f ∈ Set.range A.projection) :
    ∃ s : Fin A.size → M.Raw, (∀ i, ∀ x ∈ A.U 0 i, M.RegAt x (s i)) ∧
      (∀ i j x, x ∈ A.U 0 i → x ∈ A.U 0 j → s i x - s j x = A.read1 1 f.val i j x) := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨A.read0 0 p.val.1,fun i _ hi => A.reg0 p.val.1 i hi,p.property⟩
end Positive.Nested42.Atlas
