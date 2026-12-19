import DengWeightStalk
import Mathlib.Algebra.DirectSum.Module

/-! # Deng, Lemma 2.9(i): finite orthogonal splitting at weight zero

In block coordinates the only metric input is Pythagoras on the punctured germ.
The total and component measurements may have different, varying target fibres.
The equivalence projects actual representatives and reconstructs them by concatenation.
No extension of a metric, or identification of sheaves in different charts, is assumed.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped DirectSum
namespace Positive.Active.Deng
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι]

/-- The zero term in the finite sum only needs a nonnegative radius. -/
theorem Slow.sum_of_nonneg_radius {X : Type*} {l : Filter X} {r : X → ℝ} {f : ι → X → ℝ}
    (hr : ∀ᶠ x in l, 0 ≤ r x) (hf : ∀ i, Slow l r (f i)) :
    Slow l r (fun x ↦ ∑ i, f i x) := by
  classical
  suffices h : ∀ t : Finset ι, Slow l r (fun x ↦ ∑ i ∈ t, f i x) from h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro ε _
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hr] with x hx
    simpa only [Finset.sum_empty, one_mul] using Real.rpow_nonneg hx (-ε)
  | @insert i t hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

/-- Compare each component with the total, and the total with the sum of components.
This includes the empty orthogonal sum. -/
theorem slow_iff_of_sq_eq_sum_sq {X : Type*} {l : Filter X} {r f : X → ℝ} {g : ι → X → ℝ}
    (hr : ∀ᶠ x in l, 0 ≤ r x) (hf : ∀ x, 0 ≤ f x) (hg : ∀ i x, 0 ≤ g i x)
    (he : ∀ᶠ x in l, f x ^ 2 = ∑ i, g i x ^ 2) :
    Slow l r f ↔ ∀ i, Slow l r (g i) := by
  constructor
  · intro h i
    apply h.mono
    filter_upwards [he] with x hx
    apply (sq_le_sq₀ (hg i x) (hf x)).mp
    rw [hx]
    exact Finset.single_le_sum (f := fun j ↦ g j x ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  intro h
  apply (Slow.sum_of_nonneg_radius hr h).mono
  filter_upwards [he] with x hx
  apply (sq_le_sq₀ (hf x) (Finset.sum_nonneg fun i _ ↦ hg i x)).mp
  rw [hx]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hg i x

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {V : OffOn D U → Type*} {W : ι → OffOn D U → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ i p, SeminormedAddCommGroup (W i p)] [∀ i p, NormedSpace ℂ (W i p)]
  {m : (p : OffOn D U) → ((ι × κ) → ℂ) →ₗ[ℂ] V p}
  {n : (i : ι) → (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] W i p}
  {s : OffOn D U → (ι × κ) → ℂ}

/-- Growth for one equation splits even if Pythagoras is known only along `s`. -/
theorem slow_split_iff (a : Equation D y) (he : ∀ᶠ p in punctOn D y U,
    ‖m p (s p)‖ ^ 2 = ∑ i, ‖n i p (fun k ↦ s p (i, k))‖ ^ 2) :
    Slow (punctOn D y U) (fun p ↦ a.radius p.val.val) (fun p ↦ ‖m p (s p)‖) ↔
      ∀ i, Slow (punctOn D y U) (fun p ↦ a.radius p.val.val)
        (fun p ↦ ‖n i p (fun k ↦ s p (i, k))‖) :=
  slow_iff_of_sq_eq_sum_sq (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _) he

/-- On a fixed chart with pointwise orthogonality, zero-weight sections split. -/
theorem zeroWeight_split_iff (he : ∀ p, ‖m p (s p)‖ ^ 2 =
    ∑ i, ‖n i p (fun k ↦ s p (i, k))‖ ^ 2) :
    ZeroWeight m s ↔ ∀ i, ZeroWeight (n i) (fun p k ↦ s p (i, k)) := by
  constructor
  · intro h i
    exact ⟨fun k p ↦ h.hol (i, k) p, fun z hz a ↦
      (slow_split_iff a (Eventually.of_forall he)).mp (h.slow z hz a) i⟩
  intro h
  exact ⟨fun j p ↦ (h j.1).hol j.2 p, fun z hz a ↦
    (slow_split_iff a (Eventually.of_forall he)).mpr fun i ↦ (h i).slow z hz a⟩

/-- A single punctured neighbourhood suffices. Finiteness allows intersecting the
neighbourhoods of holomorphy and, separately, the neighbourhoods of centres. -/
theorem weightNear_split_iff (he : ∀ᶠ p in punctOn D y U,
    ‖m p (s p)‖ ^ 2 = ∑ i, ‖n i p (fun k ↦ s p (i, k))‖ ^ 2) :
    WeightNear m y s ↔ ∀ i, WeightNear (n i) y (fun p k ↦ s p (i, k)) := by
  have hnear : ∀ᶠ z in 𝓝 y, ∀ᶠ p in punctOn D z U,
      ‖m p (s p)‖ ^ 2 = ∑ i, ‖n i p (fun k ↦ s p (i, k))‖ ^ 2 := by
    simp only [punctOn, punct, comap_comap, away, eventually_comap] at he ⊢
    exact eventually_nhds_nhdsWithin.mpr he
  constructor
  · intro h i
    constructor
    · filter_upwards [h.1] with p hp k using hp (i, k)
    filter_upwards [hnear, h.2] with z hz hslow a
    exact (slow_split_iff a hz).mp (hslow a) i
  intro h
  constructor
  · filter_upwards [eventually_all.mpr (fun i ↦ (h i).1)] with p hp j using hp j.1 j.2
  filter_upwards [hnear, eventually_all.mpr (fun i ↦ (h i).2)] with z hz hslow a
  exact (slow_split_iff a hz).mpr fun i ↦ hslow i a

variable (horth : ∀ᶠ p in punctOn D y U, ∀ v,
  ‖m p v‖ ^ 2 = ∑ i, ‖n i p (fun k ↦ v (i, k))‖ ^ 2)

/-- Block projection descends to germs and commutes with restriction of analytic scalars. -/
def weightSplitMap : weightStalk m y →ₗ[HolOs y] ((i : ι) → weightStalk (n i) y) where
  toFun g i := ⟨Germ.map (fun v k ↦ v (i, k)) g.val, by
    obtain ⟨t, ht, he⟩ := g.property
    rw [← he]
    exact ⟨_, (weightNear_split_iff (horth.mono fun p hp ↦ hp (t p))).mp ht i, rfl⟩⟩
  map_add' := by
    rintro ⟨_, t, _, rfl⟩ ⟨_, u, _, rfl⟩
    funext i
    apply Subtype.ext
    rfl
  map_smul' := by
    rintro a ⟨_, t, _, rfl⟩
    funext i
    apply Subtype.ext
    rfl

/-- The finite product form of the stalk decomposition. Surjectivity uses a single
representative made by concatenating representatives for all component germs. -/
def weightSplit : weightStalk m y ≃ₗ[HolOs y] ((i : ι) → weightStalk (n i) y) :=
  LinearEquiv.ofBijective (weightSplitMap horth) (by
    constructor
    · rintro ⟨_, t, _, rfl⟩ ⟨_, u, _, rfl⟩ he
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      have hh (i : ι) : (fun p k ↦ t p (i, k)) =ᶠ[punctOn D y U] (fun p k ↦ u p (i, k)) :=
        Germ.coe_eq.mp (congrArg Subtype.val (congrFun he i))
      filter_upwards [eventually_all.mpr hh] with p hp
      funext ⟨i, k⟩
      exact congrFun (hp i) k
    intro g
    choose t ht he using fun i ↦ (g i).property
    let u : OffOn D U → (ι × κ) → ℂ := fun p j ↦ t j.1 p j.2
    have hu : WeightNear m y u :=
      (weightNear_split_iff (horth.mono fun p hp ↦ hp (u p))).mpr ht
    refine ⟨⟨_, u, hu, rfl⟩, ?_⟩
    funext i
    exact Subtype.ext (he i))

theorem weightSplit_apply (g : weightStalk m y) (i : ι) :
    (weightSplit horth g i).val = Germ.map (fun v k ↦ v (i, k)) g.val := rfl

theorem weightSplit_symm_rep {t : ι → OffOn D U → κ → ℂ}
    (ht : ∀ i, WeightNear (n i) y (t i)) :
    ((weightSplit horth).symm (fun i ↦ ⟨_, t i, ht i, rfl⟩)).val =
      ↑(fun (p : OffOn D U) (j : ι × κ) ↦ t j.1 p j.2) := by
  let u : OffOn D U → (ι × κ) → ℂ := fun p j ↦ t j.1 p j.2
  have hu : WeightNear m y u := (weightNear_split_iff (horth.mono fun p hp ↦ hp (u p))).mpr ht
  exact congrArg Subtype.val ((weightSplit horth).symm_apply_apply ⟨_, u, hu, rfl⟩)

/-- Deng 2.9(i) at zero weight in block coordinates, as a literal direct sum. -/
def weightSplitDirectSum : weightStalk m y ≃ₗ[HolOs y] ⨁ i, ↥(weightStalk (n i) y) := by
  classical
  exact (weightSplit horth).trans (DirectSum.linearEquivFunOnFintype (HolOs y) ι _).symm

theorem weightSplitDirectSum_apply (g : weightStalk m y) (i : ι) :
    ((weightSplitDirectSum horth g) i).val = Germ.map (fun v k ↦ v (i, k)) g.val := by
  classical
  exact weightSplit_apply horth g i

#print axioms zeroWeight_split_iff
#print axioms weightNear_split_iff
#print axioms weightSplit
#print axioms weightSplit_symm_rep
#print axioms weightSplitDirectSum
end Positive.Active.Deng
end
