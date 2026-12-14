import Mathlib
import Q476.GeomArithmeticBridge
import Q476.GeomKernelHeight
import Q476.GeomClosure

/-!
# Q476. Detection on a triple graph

The exceptional projection is taken on the first coordinate only. The
chart variant also allows taking the closure of the exceptional locus
in the surface, without a closed-map assumption on the projection.
-/

namespace Q476.GeomDetection

open Algo GeomKernelHeight

variable {K L X Z S : Type*} [Field K] [Field L] {d : ℕ}

/-- Transfer the geometric vector and its cross equations to a ground-field
triple. The family used by the arithmetic test has exactly one member. -/
theorem detects_of_nonzero (φ : K →+* L) (P : GeomArithmeticBridge.Vector L d 2)
    (power : ℕ) (p q r : NormalPoint K d) (x : Fin 2 → Fin d → L) (y : Fin d → L)
    (hx : x = ![φ ∘ p.val, φ ∘ r.val]) (hy : y = φ ∘ q.val)
    (hn : vector P x y ≠ 0)
    (hc : ∀ i j, vector P x y i * y j ^ power = vector P x y j * y i ^ power) :
    GeomArithmeticBridge.Detects φ (fun _ : Unit => P) power ![p.val, r.val] q.val := by
  have coords : φ ∘ GeomLocal.coordinates (D := fun _ : Fin 2 => Fin d) ![p.val, r.val] q.val =
      GeomLocal.coordinates (D := fun _ : Fin 2 => Fin d) x y := by
    rw [hx, hy]
    funext a
    rcases a with ⟨i, j⟩ | j
    · fin_cases i <;> rfl
    · rfl
  unfold GeomArithmeticBridge.Detects
  rw [coords]
  refine ⟨(), hn, ?_⟩
  intro i j
  have h := hc i j
  rw [hy] at h ⊢
  exact h

variable [TopologicalSpace Z]

/-- Common zeros inside the graph closure. -/
def graphZeros (ι : X → Z) (x : Z → Fin 2 → Fin d → L) (y : Z → Fin d → L)
    (P : GeomArithmeticBridge.Vector L d 2) : Set Z :=
  closure (Set.range ι) ∩ {z | vector P (x z) (y z) = 0}

theorem detects_on_graph (φ : K →+* L) (P : GeomArithmeticBridge.Vector L d 2)
    (m b : ℕ) (p q r : NormalPoint K d)
    (ι : X → Z) (x : Z → Fin 2 → Fin d → L) (y : Z → Fin d → L)
    (first : Z → S) (z : Z) (hz : z ∈ closure (Set.range ι))
    (hx : x z = ![φ ∘ p.val, φ ∘ r.val]) (hy : y z = φ ∘ q.val)
    (off : first z ∉ first '' graphZeros ι x y P)
    (cross : ∀ w ∈ closure (Set.range ι), ∀ i j,
      vector P (x w) (y w) i * y w j ^ (m * (4*b+2+1)) =
      vector P (x w) (y w) j * y w i ^ (m * (4*b+2+1))) :
    GeomArithmeticBridge.Detects φ (fun _ : Unit => P) (m * (4*b+2+1))
      ![p.val, r.val] q.val := by
  refine detects_of_nonzero φ P _ p q r (x z) (y z) hx hy ?_ (cross z hz)
  exact fun h => off ⟨z, ⟨hz, h⟩, rfl⟩

/-- The closedness input in the selected-step theorem is in the higher
degree. Multiplying by every pure power recovers each lower-degree
zero set because the distinguished coordinates never vanish together. -/
theorem coordinate_closed_of_higher_degree
    (x : Z → Fin 2 → Fin d → L) (y : Z → Fin d → L)
    (P : GeomArithmeticBridge.Vector L d 2) (c : Fin 2 → ℕ) (m power : ℕ)
    (hp : ∀ i, GeomLocal.HasDegrees (D := fun _ : Fin 2 => Fin d) (P i) m c)
    (hy : ∀ z, y z ≠ 0)
    (closed : ∀ r : MvPolynomial (Sigma (fun _ : Fin 2 => Fin d) ⊕ Fin d) L,
      GeomGraded.HasDegrees (D := fun _ : Fin 2 => Fin d) r
        (fun i => m * c i) (m + power) →
      IsClosed {z | MvPolynomial.eval
        (GeomLocal.coordinates (D := fun _ : Fin 2 => Fin d) (x z) (y z)) r = 0}) :
    ∀ i, IsClosed {z | vector P (x z) (y z) i = 0} := by
  intro i
  have eq : {z | vector P (x z) (y z) i = 0} =
      ⋂ j, {z | vector P (x z) (y z) i * y z j ^ power = 0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h j
      rw [h, zero_mul]
    · intro h
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (hy z)
      exact (mul_eq_zero.mp (h j)).resolve_right (pow_ne_zero _ hj)
  rw [eq]
  refine isClosed_iInter fun j => ?_
  have hd : GeomGraded.HasDegrees (D := fun _ : Fin 2 => Fin d)
      (P i * MvPolynomial.X (Sum.inr j) ^ power) (fun k => m * c k) (m + power) := by
    simpa only [add_zero] using (GeomGraded.hasDegrees_scaled_iff.mpr (hp i)).mul
      (GeomGraded.y_pow_degrees (K := L) (D := fun _ : Fin 2 => Fin d) j power)
  simpa [vector, GeomLocal.coordinates] using closed _ hd

/-- Closedness of the coordinate zero sets suffices for the common zero set. -/
theorem vector_zero_closed (x : Z → Fin 2 → Fin d → L) (y : Z → Fin d → L)
    (P : GeomArithmeticBridge.Vector L d 2)
    (closed : ∀ j, IsClosed {z | vector P (x z) (y z) j = 0}) :
    IsClosed {z | vector P (x z) (y z) = 0} := by
  have eq : {z | vector P (x z) (y z) = 0} =
      ⋂ j, {z | vector P (x z) (y z) j = 0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iInter, funext_iff, Pi.zero_apply]
  rw [eq]
  exact isClosed_iInter closed

variable [TopologicalSpace S]

/-- When the legal chart itself is the source, the exceptional set in the
surface may include every limit point of the chart zeros. -/
theorem detects_off_chart (φ : K →+* L) (P : GeomArithmeticBridge.Vector L d 2)
    (m b : ℕ) (p q r : NormalPoint K d)
    (x : Z → Fin 2 → Fin d → L) (y : Z → Fin d → L)
    (first : Z → S) (z : Z)
    (hx : x z = ![φ ∘ p.val, φ ∘ r.val]) (hy : y z = φ ∘ q.val)
    (off : first z ∉ closure (first '' {w | vector P (x w) (y w) = 0}))
    (cross : ∀ i j,
      vector P (x z) (y z) i * y z j ^ (m * (4*b+2+1)) =
      vector P (x z) (y z) j * y z i ^ (m * (4*b+2+1))) :
    GeomArithmeticBridge.Detects φ (fun _ : Unit => P) (m * (4*b+2+1))
      ![p.val, r.val] q.val := by
  refine detects_of_nonzero φ P _ p q r (x z) (y z) hx hy ?_ cross
  exact fun h => off (subset_closure ⟨z, h, rfl⟩)

/-- On a projective graph with closed first projection, the nonzero
component supplied on the chart proves properness of the exceptional set. -/
theorem exceptional_proper
    (ι : X → Z) (x : Z → Fin 2 → Fin d → L) (y : Z → Fin d → L)
    (P : GeomArithmeticBridge.Vector L d 2) (j₀ : Fin d)
    (hn : ∃ u, vector P (x (ι u)) (y (ι u)) j₀ ≠ 0)
    (closed : ∀ j, IsClosed {z | vector P (x z) (y z) j = 0})
    (first : Z → S)
    (single : ∀ z ∈ Set.range ι, ∀ w ∈ closure (Set.range ι), first w = first z → w = z)
    (properMap : IsClosedMap first) (target : Set S)
    (irr : IsPreirreducible (Set.univ : Set S)) (ht : IsClosed target)
    (pt : ¬ Set.univ ⊆ target) :
    IsClosed (target ∪ first '' graphZeros ι x y P) ∧
      ¬ Set.univ ⊆ target ∪ first '' graphZeros ι x y P := by
  have hc : IsClosed (graphZeros ι x y P) :=
    isClosed_closure.inter (vector_zero_closed x y P closed)
  have hp := properMap _ hc
  refine ⟨ht.union hp, GeomClosure.union_proper irr ht hp pt ?_⟩
  refine GeomClosure.projection_proper single Set.inter_subset_left hc ?_
  obtain ⟨u, hu⟩ := hn
  intro hall
  have hz : ι u ∈ graphZeros ι x y P := hall (subset_closure (Set.mem_range_self u))
  exact hu (congrFun hz.2 j₀)

/-- For an open chart, a point off a relatively closed locus remains off
the closure of its image in the whole surface. -/
theorem off_chart_closure (first : Z → S) (hinj : Function.Injective first)
    (hopen : IsOpenMap first) {zeros : Set Z} (hc : IsClosed zeros)
    {z : Z} (hz : z ∉ zeros) : first z ∉ closure (first '' zeros) := by
  have hsub : first '' zeros ⊆ (first '' zerosᶜ)ᶜ := by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    exact hb ((hinj he).symm ▸ ha)
  intro h
  exact (closure_minimal hsub (hopen _ hc.isOpen_compl).isClosed_compl h) ⟨z, hz, rfl⟩

/-- The open-chart construction needs no hypothesis on the boundary fibers. -/
theorem chart_proper
    (x : Z → Fin 2 → Fin d → L) (y : Z → Fin d → L)
    (P : GeomArithmeticBridge.Vector L d 2) (j₀ : Fin d)
    (hn : ∃ z, vector P (x z) (y z) j₀ ≠ 0)
    (closed : ∀ j, IsClosed {z | vector P (x z) (y z) j = 0})
    (first : Z → S) (hinj : Function.Injective first) (hopen : IsOpenMap first)
    (target : Set S) (irr : IsPreirreducible (Set.univ : Set S))
    (ht : IsClosed target) (pt : ¬ Set.univ ⊆ target) :
    IsClosed (target ∪ closure (first '' {z | vector P (x z) (y z) = 0})) ∧
      ¬ Set.univ ⊆ target ∪ closure (first '' {z | vector P (x z) (y z) = 0}) := by
  refine ⟨ht.union isClosed_closure, GeomClosure.union_proper irr ht isClosed_closure pt ?_⟩
  obtain ⟨z, hz⟩ := hn
  have off : z ∉ {u | vector P (x u) (y u) = 0} := fun h => hz (congrFun h j₀)
  intro hall
  exact off_chart_closure first hinj hopen (vector_zero_closed x y P closed) off
    (hall (Set.mem_univ (first z)))

end Q476.GeomDetection
