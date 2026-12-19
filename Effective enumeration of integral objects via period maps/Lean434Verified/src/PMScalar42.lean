import PMNested42

/-! # Bounded scalar coordinates and germs of the holomorphic sheaf

Zero extension supplies a total representative; only its germ inside the
open is used. Compact containment gives a bounded representative even when
the smaller open is empty.
-/

noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open HolRing Positive.CartanPerturbation
open Set Filter Topology TopologicalSpace
set_option autoImplicit false

namespace Positive.Nested42

variable {X : Type} [TopologicalSpace X] [Plots X] {U V : Opens X} {x : X}

open scoped Classical in
private def extendBH (U : Opens X) (f : BH U) (x : X) : ℂ :=
  if hx : x ∈ U then f.val ⟨x, hx⟩ else 0

private lemma extendBH_apply (f : BH U) (hx : x ∈ U) :
    extendBH U f x = f.val ⟨x, hx⟩ := by
  unfold extendBH
  exact dite_eq_left hx

private lemma hol_extendBH (f : BH U) (hx : x ∈ U) : HolAt (extendBH U f) x := by
  apply (regAt_restrict (s := (U : Set X)) (x := ⟨x, hx⟩) (f := extendBH U f)
    (U.isOpen.mem_nhds hx)).mp
  apply (f.property ⟨x, hx⟩).congr
  exact Eventually.of_forall fun y => (extendBH_apply f y.property).symm

/-- Germ assignment of a scalar coordinate, regular on its open domain. -/
def germBH (U : Opens X) (f : BH U) : (HolSheaf X).Raw :=
  HolSheaf.germ (extendBH U f)

theorem germBH_reg (f : BH U) (hx : x ∈ U) : (HolSheaf X).RegAt x (germBH U f) :=
  HolSheaf.regAt_germ (hol_extendBH f hx)

theorem germBH_val (f : BH U) (hx : x ∈ U) :
    value (germBH U f x) = f.val ⟨x, hx⟩ :=
  (value_holGerm (hol_extendBH f hx)).trans (extendBH_apply f hx)

private lemma germBH_eq (f : BH U) (hx : x ∈ U) (g : X → ℂ)
    (hg : ∀ y : U, f.val y = g y.val) : germBH U f x = holGerm x g := by
  change holGerm x (extendBH U f) = holGerm x g
  apply holGerm_congr
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  exact (extendBH_apply f hy).trans (hg ⟨y, hy⟩)

theorem germBH_zero (hx : x ∈ U) : germBH U 0 x = 0 := by
  refine (germBH_eq 0 hx (fun _ => 0) (fun _ => rfl)).trans ?_
  exact (holGerm_const (x := x) 0).trans (map_zero _)

theorem germBH_add (f g : BH U) (hx : x ∈ U) :
    germBH U (f + g) x = germBH U f x + germBH U g x := by
  refine (germBH_eq (f + g) hx (fun y => extendBH U f y + extendBH U g y) ?_).trans
    (holGerm_add (hol_extendBH f hx) (hol_extendBH g hx))
  intro y
  rw [extendBH_apply f y.property, extendBH_apply g y.property]
  rfl

theorem germBH_smul (a : ℂ) (f : BH U) (hx : x ∈ U) :
    germBH U (a • f) x = algebraMap ℂ (HolSheaf X x) a * germBH U f x := by
  refine (germBH_eq (a • f) hx (fun y => a * extendBH U f y) ?_).trans ?_
  · intro y
    rw [extendBH_apply f y.property]
    rfl
  · rw [holGerm_mul (regAt_const (c := a)) (hol_extendBH f hx), holGerm_const]
    rfl

theorem germBH_pull (h : U ≤ V) (f : BH V) (hx : x ∈ U) :
    germBH U (BH.pull (holInclusion h) f) x = germBH V f x := by
  apply germBH_eq _ hx (extendBH V f)
  intro y
  exact (extendBH_apply f (h y.property)).symm

/-- The values of a regular section on the larger open are bounded on the
smaller one by compactness of its ambient closure. -/
theorem germBH_lift [CompactSpace X] (h : closure (U : Set X) ⊆ V)
    (s : (HolSheaf X).Raw) (hs : ∀ x ∈ V, (HolSheaf X).RegAt x s) :
    ∃ f : BH U, ∀ x ∈ U, germBH U f x = s x := by
  let g : X → ℂ := fun y => value (s y)
  have hg (y : X) (hy : y ∈ V) : HolAt g y := (HolSheaf.regAt_values (hs y hy)).1
  have hu (y : U) : HolAt (fun z : U => g z.val) y :=
    (hg y (h (subset_closure y.property))).comp regAt_subtype_val
  have hc : IsCompact (closure (U : Set X)) := isClosed_closure.isCompact
  have hgc : ContinuousOn g (closure (U : Set X)) :=
    fun y hy => (hg y (h hy)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (hc.image_of_continuousOn hgc).isBounded.exists_norm_le
  let f : BH U := ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun y : U => g y.val)
    (continuous_iff_continuousAt.mpr fun y => (hu y).continuousAt) C
    (fun y => hC _ ⟨y.val, subset_closure y.property, rfl⟩), hu⟩
  refine ⟨f, fun x hx => (germBH_eq f hx g (fun _ => rfl)).trans ?_⟩
  exact (HolSheaf.regAt_values (hs x (h (subset_closure hx)))).2

end Positive.Nested42
