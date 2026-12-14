import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.NormalCrossings
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
The open on which the labelled hypersurfaces are smooth and disjoint.
The labels are retained for extension on the simultaneous graph model.
-/

open CategoryTheory AlgebraicGeometry Filter Topology
open AlgebraicGeometry.Scheme.Hom

namespace Q474.Geometry

variable {X S : Scheme.{0}} {ι : Type} {f : X ⟶ S} {D : ι → X.IdealSheafData}

/-- At most one active label, including points off the whole divisor. -/
def isolatedAt (D : ι → X.IdealSheafData) (x : X) : Prop :=
  ∀ i j, x ∈ (D i).support → x ∈ (D j).support → i = j

/-- The labelled SNC locus with every pairwise collision deleted. -/
def isolatedOpen (f : X ⟶ S) (D : ι → X.IdealSheafData) : X.Opens :=
  ⟨{x | f.SNCAt x D ∧ isolatedAt D x}, by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    obtain ⟨h, hd⟩ := hx
    obtain ⟨z, hz⟩ := h.exists_raw
    filter_upwards [h.eventually, hz] with y hy hzy
    exact ⟨hy, fun i j hi hj => hd i j (hzy.2.2 i hi) (hzy.2.2 j hj)⟩⟩

theorem isolatedOpen_snc [Finite ι] (f : X ⟶ S) (D : ι → X.IdealSheafData) :
    ((isolatedOpen f D).ι ≫ f).SNC (fun i => (D i).comap (isolatedOpen f D).ι) :=
  (snc_iff_on _).mpr fun _ hx => hx.1

theorem isolatedOpen_disjoint (f : X ⟶ S) (D : ι → X.IdealSheafData)
    {i j : ι} (hij : i ≠ j) (x : X) (hx : x ∈ isolatedOpen f D) :
    x ∈ (D i).support → x ∉ (D j).support :=
  fun hi hj => hij (hx.2 i j hi hj)

theorem mem_isolatedOpen_of_inactive [Finite ι] [Smooth f] {x : X}
    (h : ∀ i, x ∉ (D i).support) : x ∈ isolatedOpen f D :=
  ⟨SNCAt.of_inactive h (f.smoothAt x), fun i _ hi _ => (h i hi).elim⟩

theorem mem_isolatedOpen_of_one [Finite ι] {x : X} (i : ι)
    (hi : f.SNCAt x (fun _ : Unit => D i))
    (h : ∀ j, x ∈ (D j).support → j = i) : x ∈ isolatedOpen f D := by
  have hd : isolatedAt D x := fun j k hj hk => (h j hj).trans (h k hk).symm
  refine ⟨hi.of_eventually_eq (e := fun _ => ()) ?_ ?_, hd⟩
  · intro a b _
    exact Subtype.ext (hd a b a.property b.property)
  · intro a
    exact .of_forall fun y => congrArg (fun j => (D j).stalk y) (h a a.property)

/-- A Cartier equation at a smooth point of its closed subscheme is one
relative coordinate. The strict drop in dimension follows from regularity
of the local equation, without a dimension hypothesis. -/
theorem singletonSNCAt_of_smooth {Z : Scheme.{0}} (i : Z ⟶ X)
    [IsClosedImmersion i] {z : Z} (h : (i ≫ f).SmoothAt z)
    (hf : f.SmoothAt (i z)) (hc : i.ker.IsCartier) :
    f.SNCAt (i z) (fun _ : Unit => i.ker) := by
  obtain ⟨a, ha, he⟩ := hc.exists_stalk (i z)
  have hlt : (i ≫ f).rdim z < f.rdim (i z) := by
    by_contra! hle
    obtain ⟨t, _, ht⟩ := h.exists_coord_closed hf
    have hb : Ideal.span (Set.range t) ≤ (⊥ : Ideal (X.Os (i z))) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨u, rfl⟩
      have hu := u.isLt
      omega
    rw [← ht, he, Ideal.span_singleton_le_iff_mem, Ideal.mem_bot] at hb
    exact nonZeroDivisors.ne_zero ha hb
  have hcoord : f.Coord (i z) (fun _ : Unit => a) := by
    apply coord_of_closed h hf
    · simpa using he
    · simpa using Nat.succ_le_iff.mpr hlt
  exact SNCAt.of_coord (fun _ => hc.fg.fgAt _) hcoord
    (e := fun b => b.val) Subtype.val_injective (fun _ => he)

/-- On each hypersurface the retained points are precisely its smooth points
away from all other labels. -/
theorem image_mem_isolatedOpen_iff [Finite ι] [Smooth f] {Z : ι → Scheme.{0}}
    (j : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (j i)]
    (i : ι) (hc : (j i).ker.IsCartier) (z : Z i) :
    j i z ∈ isolatedOpen f (fun l => (j l).ker) ↔
      (j i ≫ f).SmoothAt z ∧ ∀ l, j i z ∈ (j l).ker.support → l = i := by
  constructor
  · rintro ⟨hs, hd⟩
    have hi : j i z ∈ (j i).ker.support :=
      (j i).support_ker.ge (subset_closure ⟨z, rfl⟩)
    refine ⟨?_, fun l hl => hd l i hl hi⟩
    obtain ⟨t, ht, he⟩ := hs.coord
    let a : active (j i z) (fun l => (j l).ker) := ⟨i, hi⟩
    have hfp : LocallyOfFinitePresentation (j i) := fp_iff_fg_ker.mpr hc.fg
    have hcoord := ht.restrict (Function.injective_of_subsingleton (fun _ : Unit => a))
    apply hcoord.closed ((j i).fpAt z)
    simpa [Function.comp_def, a] using he a
  · rintro ⟨hs, hd⟩
    exact mem_isolatedOpen_of_one i (singletonSNCAt_of_smooth (j i) hs (f.smoothAt _) hc) hd

section Generic

variable {k : Type} [Field k] [CharZero k] {π : X ⟶ Sp k} [Smooth π] [Finite ι]

/-- A family of distinct integral Cartier hypersurfaces. Each labelled generic
point survives the deletion of singularities and all pairwise collisions. -/
theorem generic_mem_isolatedOpen {Z : ι → Scheme.{0}} [∀ i, IsIntegral (Z i)]
    (j : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (j i)]
    (hc : ∀ i, (j i).ker.IsCartier)
    (hd : ∀ i l, i ≠ l → ¬ Set.range (j i) ⊆ Set.range (j l)) (i : ι) :
    j i (genericPoint (Z i)) ∈ isolatedOpen π (fun l => (j l).ker) := by
  have hfp : LocallyOfFinitePresentation (j i) := fp_iff_fg_ker.mpr (hc i).fg
  have hs : (j i ≫ π).SmoothAt (genericPoint (Z i)) :=
    ⟨fpAt _ _, mem_smoothLocus.mp (j i ≫ π).genericPoint_mem_smoothLocus_of_perfectField⟩
  refine mem_isolatedOpen_of_one i
    (singletonSNCAt_of_smooth (j i) hs (π.smoothAt _) (hc i)) ?_
  intro l hl
  by_contra hne
  apply hd i l (Ne.symm hne)
  have hclosed := (j l).isClosedEmbedding.isClosed_range
  have he := (j l).support_ker.trans hclosed.closure_eq
  have hmem : j i (genericPoint (Z i)) ∈ Set.range (j l) := he.le hl
  rintro _ ⟨z, rfl⟩
  exact ((genericPoint_specializes z).map (j i).continuous).mem_closed hclosed hmem

/-- Each deleted point lies at the end of a strict specialization chain of
length two through a retained generic point of a labelled hypersurface. -/
theorem deletedPoint_chain [IsIntegral X] {Z : ι → Scheme.{0}} [∀ i, IsIntegral (Z i)]
    (j : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (j i)]
    (hc : ∀ i, (j i).ker.IsCartier)
    (hd : ∀ i l, i ≠ l → ¬ Set.range (j i) ⊆ Set.range (j l))
    (hp : ∀ i, Set.range (j i) ≠ Set.univ) {x : X}
    (hx : x ∉ isolatedOpen π (fun l => (j l).ker)) :
    ∃ y : X, y ∈ isolatedOpen π (fun l => (j l).ker) ∧
      genericPoint X ⤳ y ∧ genericPoint X ≠ y ∧ y ⤳ x ∧ y ≠ x := by
  obtain ⟨i, hi⟩ : ∃ i, x ∈ (j i).ker.support := by
    by_contra! h
    exact hx (mem_isolatedOpen_of_inactive h)
  have hclosed := (j i).isClosedEmbedding.isClosed_range
  have he := (j i).support_ker.trans hclosed.closure_eq
  obtain ⟨z, rfl⟩ := he.le hi
  have hy := generic_mem_isolatedOpen (π := π) j hc hd i
  refine ⟨_, hy, genericPoint_specializes _, ?_,
    (genericPoint_specializes z).map (j i).continuous, ?_⟩
  · intro h
    apply hp i
    have hg : genericPoint X ∈ Set.range (j i) := ⟨_, h.symm⟩
    exact Set.eq_univ_of_forall fun y => (genericPoint_specializes y).mem_closed hclosed hg
  · intro h
    exact hx (h ▸ hy)

end Generic

theorem isolatedOpen_dense [IsIntegral X] [Finite ι] [Smooth f] (D : ι → X.IdealSheafData)
    (h : ∀ i, (D i).support ≠ ⊤) :
    Dense (isolatedOpen f D : Set X) := by
  apply (isolatedOpen f D).isOpen.dense
  refine ⟨genericPoint X, mem_isolatedOpen_of_inactive ?_⟩
  intro i hi
  apply h i
  exact top_le_iff.mp fun y _ =>
    (genericPoint_specializes y).mem_closed (D i).support.isClosed hi

/-- The dense open immersion and the labelled divisor required by the
compactification theorem, with no extra hypotheses on singular points. -/
theorem isolatedOpen_dominant [IsIntegral X] [Finite ι] [Smooth f]
    (D : ι → X.IdealSheafData) (h : ∀ i, (D i).support ≠ ⊤) :
    IsDominant (isolatedOpen f D).ι := by
  constructor
  change Dense (Set.range (isolatedOpen f D).ι)
  rw [(isolatedOpen f D).range_ι]
  exact isolatedOpen_dense D h

end Q474.Geometry
