import Mathlib

/-!
For a transitive set of embeddings I with a chosen embedding i₀, the group
fixing i₀ plays the role of the Galois group over the extension. The geometric
points of the Weil restriction are tuples indexed by I. Its rational points
are the equivariant tuples. Only the action on points is used here.
-/

namespace Q473.Height

section Descent

variable (G : Type*) [Group G] (I X : Type*) [MulAction G I] [MulAction G X]

/-- Rational tuples for the permutation and coefficient actions together. -/
def weilTuples : Set (I → X) := {f | ∀ (g : G) (i : I), f (g • i) = g • f i}

/-- Points rational over the field corresponding to a chosen embedding. -/
def stabilizerPoints (i₀ : I) : Set X :=
  {x | ∀ g : G, g • i₀ = i₀ → g • x = x}

variable {I X}

/-- Evaluation at one embedding recovers a point, including for a
non-normal extension. Transitivity does not require the action to be free. -/
theorem weilTuples_eval_bijOn (i₀ : I) (transitive : ∀ i : I, ∃ g : G, g • i₀ = i) :
    Set.BijOn (fun f : I → X => f i₀) (weilTuples G I X) (stabilizerPoints G I X i₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf g hg
    exact (hf g i₀).symm.trans (congrArg f hg)
  · intro f hf k hk heq
    change f i₀ = k i₀ at heq
    funext i
    obtain ⟨g, rfl⟩ := transitive i
    rw [hf g i₀, hk g i₀, heq]
  · intro x hx
    choose rep hrep using transitive
    refine ⟨fun i => rep i • x, ?_, ?_⟩
    · intro g i
      change rep (g • i) • x = g • rep i • x
      have hfix : ((rep (g • i))⁻¹ * (g * rep i)) • i₀ = i₀ := by
        rw [mul_smul, mul_smul, hrep i]
        exact (congrArg (fun j : I => (rep (g • i))⁻¹ • j) (hrep (g • i)).symm).trans
          (inv_smul_smul (rep (g • i)) i₀)
      have heq := hx _ hfix
      rw [mul_smul, mul_smul] at heq
      exact ((congrArg (fun y : X => rep (g • i) • y) heq.symm).trans
        (smul_inv_smul (rep (g • i)) (g • rep i • x)))
    · exact hx _ (hrep i₀)

end Descent

/-- A bound tested on arbitrary lists of distinct points. This formulation
also applies before finiteness of the ambient type has been proved. -/
def PointBound (X : Type*) (bound : ℕ) : Prop :=
  ∀ k : ℕ, ∀ f : Fin k → X, Function.Injective f → k ≤ bound

namespace PointBound

variable {X Y Z : Type*} {a b c : ℕ}

theorem mono (h : PointBound X a) (hab : a ≤ b) : PointBound X b :=
  fun k f hf => (h k f hf).trans hab

theorem of_injective (h : PointBound Y b) (f : X → Y) (hf : Function.Injective f) :
    PointBound X b :=
  fun k p hp => h k (f ∘ p) (hf.comp hp)

theorem of_surjective (h : PointBound X a) (f : X → Y) (hf : Function.Surjective f) :
    PointBound Y a := by
  intro k p hp
  choose q hq using fun i => hf (p i)
  apply h k q
  intro i j hij
  apply hp
  rw [← hq i, ← hq j, hij]

theorem finset_card_le (h : PointBound Y b) (s : Finset X)
    (f : ↥s → Y) (hf : Function.Injective f) : s.card ≤ b := by
  have he := h _ (f ∘ (Fintype.equivFin ↥s).symm)
    (hf.comp (Fintype.equivFin ↥s).symm.injective)
  simpa using he

/-- Count over an auxiliary parameter scheme. A bound on the number of
parameters and independent bounds on all its fibres multiply. -/
theorem of_fibres (π : X → Y) (base : PointBound Y b)
    (fibres : ∀ y : Y, PointBound {x : X // π x = y} a) : PointBound X (b * a) := by
  classical
  intro k p hp
  let parameters := (Finset.univ : Finset (Fin k)).image (π ∘ p)
  let fibre (y : Y) := (Finset.univ : Finset (Fin k)).filter fun i => π (p i) = y
  have hbase : parameters.card ≤ b :=
    base.finset_card_le parameters Subtype.val Subtype.val_injective
  have hcount (y : Y) : (fibre y).card ≤ a := by
    apply (fibres y).finset_card_le (fibre y)
      (fun i => ⟨p i.val, (Finset.mem_filter.mp i.property).2⟩)
    intro i j hij
    exact Subtype.ext (hp (congrArg Subtype.val hij))
  have cover : (Finset.univ : Finset (Fin k)) ⊆ parameters.biUnion fibre := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨π (p i), Finset.mem_image.mpr ⟨i, hi, rfl⟩,
      Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  calc
    k = (Finset.univ : Finset (Fin k)).card := by simp
    _ ≤ (parameters.biUnion fibre).card := Finset.card_le_card cover
    _ ≤ ∑ y ∈ parameters, (fibre y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ parameters, a := Finset.sum_le_sum fun y _ => hcount y
    _ = parameters.card * a := by simp
    _ ≤ b * a := Nat.mul_le_mul_right a hbase

/-- Two levels of parameter spaces, for example a branch followed by
a geometric component. No disjointness between their images is required. -/
theorem of_two_maps (π : X → Y) (ρ : Y → Z) (base : PointBound Z c)
    (middle : ∀ z : Z, PointBound {y : Y // ρ y = z} b)
    (fibres : ∀ y : Y, PointBound {x : X // π x = y} a) :
    PointBound X (c * b * a) :=
  of_fibres π (of_fibres ρ base middle) fibres

/-- A unique geometric component through a fixed point is itself fixed.
Here uniqueness is expressed by a component map commuting with the action. -/
theorem fixed_of_equivariant (G : Type*) [Group G] [MulAction G X] [MulAction G Y]
    (π : X → Y) (equivariant : ∀ (g : G) (x : X), π (g • x) = g • π x)
    {x : X} (fixed : ∀ g : G, g • x = x) (g : G) : g • π x = π x :=
  (equivariant g x).symm.trans (congrArg π (fixed g))

end PointBound

section Degree

variable (G : Type*) [Group G] {I X : Type*} [MulAction G I] [MulAction G X]

/-- Transfer a bound for a rational fibre of the restriction of scalars
to points over the corresponding extension. -/
theorem stabilizerPoints_bound (i₀ : I) (transitive : ∀ i : I, ∃ g : G, g • i₀ = i)
    {bound : ℕ} (h : PointBound ↥(weilTuples G I X) bound) :
    PointBound ↥(stabilizerPoints G I X i₀) bound := by
  have he := weilTuples_eval_bijOn G (X := X) i₀ transitive
  apply h.of_surjective (fun f => ⟨f.val i₀, he.mapsTo f.property⟩)
  intro x
  obtain ⟨f, hf, heq⟩ := he.surjOn x.property
  exact ⟨⟨f, hf⟩, Subtype.ext heq⟩

/-- The parameters may range over an infinite set of fields. Only the
degree takes finitely many values. The input is a uniform fibre theorem
for each single degree of the restriction of scalars. -/
theorem bounded_degree_points {T : Type*} (embeddings : T → Type*)
    [∀ t, Fintype (embeddings t)] [∀ t, MulAction G (embeddings t)]
    (chosen : ∀ t, embeddings t)
    (transitive : ∀ t, ∀ i : embeddings t, ∃ g : G, g • chosen t = i)
    (degree : ℕ)
    (perDegree : ∀ e : Fin (degree + 1), ∃ bound : ℕ, ∀ t : T,
      Fintype.card (embeddings t) = e.val → PointBound ↥(weilTuples G (embeddings t) X) bound) :
    ∃ bound : ℕ, ∀ t : T, Fintype.card (embeddings t) ≤ degree →
      PointBound ↥(stabilizerPoints G (embeddings t) X (chosen t)) bound := by
  choose bound hbound using perDegree
  refine ⟨Finset.univ.sup bound, ?_⟩
  intro t ht
  let e : Fin (degree + 1) := ⟨Fintype.card (embeddings t), Nat.lt_succ_of_le ht⟩
  exact (stabilizerPoints_bound G (chosen t) (transitive t) (hbound e t rfl)).mono
    (Finset.le_sup (f := bound) (Finset.mem_univ e))

end Degree

namespace PointBound

variable {X Y : Type*} {a b : ℕ}

/-- A closed exceptional locus and its open complement can be estimated
separately, for instance by the two inductions in the fibre argument. -/
theorem of_partition (P : X → Prop) (inside : PointBound {x : X // P x} a)
    (outside : PointBound {x : X // ¬ P x} b) : PointBound X (a + b) := by
  classical
  intro k p hp
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin k => P (p i))
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  rw [← hsum]
  apply Nat.add_le_add
  · apply inside.finset_card_le (Finset.univ.filter fun i => P (p i))
      (fun i => ⟨p i.val, (Finset.mem_filter.mp i.property).2⟩)
    intro i j hij
    exact Subtype.ext (hp (congrArg Subtype.val hij))
  · apply outside.finset_card_le (Finset.univ.filter fun i => ¬ P (p i))
      (fun i => ⟨p i.val, (Finset.mem_filter.mp i.property).2⟩)
    intro i j hij
    exact Subtype.ext (hp (congrArg Subtype.val hij))

/-- For the smooth locus, the unique component through a point gives
an equivariant map. Count only over the rational components, even when
some geometric components are permuted nontrivially. -/
theorem of_equivariant_fibres (G : Type*) [Group G] [MulAction G X] [MulAction G Y]
    (π : X → Y) (equivariant : ∀ (g : G) (x : X), π (g • x) = g • π x)
    (components : PointBound Y b)
    (fibres : ∀ y : Y, (∀ g : G, g • y = y) →
      PointBound {x : X // π x = y ∧ ∀ g : G, g • x = x} a) :
    PointBound {x : X // ∀ g : G, g • x = x} (b * a) := by
  let component : {x : X // ∀ g : G, g • x = x} → {y : Y // ∀ g : G, g • y = y} :=
    fun x => ⟨π x.val, fixed_of_equivariant G π equivariant x.property⟩
  have hbase : PointBound {y : Y // ∀ g : G, g • y = y} b :=
    components.of_injective Subtype.val Subtype.val_injective
  apply of_fibres component hbase
  intro y
  apply (fibres y.val y.property).of_injective
    (fun x => ⟨x.val.val, congrArg Subtype.val x.property, x.val.property⟩)
  intro x z hxz
  have hval := congrArg
    (fun a : {x : X // π x = y.val ∧ ∀ g : G, g • x = x} => a.val) hxz
  exact Subtype.ext (Subtype.ext hval)

end PointBound

end Q473.Height
