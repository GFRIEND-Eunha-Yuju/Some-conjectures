import Mathlib
import Q476.GeomKernel

/-!
# Cross equations from polynomial restriction spaces

On the dense chart X, V consists of restrictions of polynomials of degree
(mb,m,m) and W uses degree (mb,m+q,m). Here q is the total exponent.
Only the membership of coordinate products in W is needed for the linear maps.
The pivot coordinate can vanish on the boundary of the chart.
-/

namespace Q476.GeomCoordinate

variable {K X J : Type*} [Field K]

/-- Multiplication by one pure coordinate power, with the codomain restricted to W. -/
def mulCoordinate (V W : Submodule K (X → K)) (y : X → J → K) (q : ℕ)
    (mul_mem : ∀ (j : J) {v : X → K}, v ∈ V → (fun x => v x * y x j ^ q) ∈ W)
    (j : J) : V →ₗ[K] W where
  toFun v := ⟨fun x => v.val x * y x j ^ q, mul_mem j v.property⟩
  map_add' v w := by
    apply Subtype.ext
    funext x
    exact add_mul (v.val x) (w.val x) (y x j ^ q)
  map_smul' c v := by
    apply Subtype.ext
    funext x
    exact mul_assoc c (v.val x) (y x j ^ q)

/-- The simultaneous lift supplies a tuple with a specified nonzero component.
No division is made at any point of the boundary. -/
theorem exists_cross [Fintype J]
    (V W : Submodule K (X → K)) [FiniteDimensional K V] [FiniteDimensional K W]
    (y : X → J → K) (q : ℕ) (j₀ : J) (hy : ∀ x, y x j₀ ≠ 0)
    (mul_mem : ∀ (j : J) {v : X → K}, v ∈ V → (fun x => v x * y x j ^ q) ∈ W)
    (hdim : Fintype.card J * (Module.finrank K W - Module.finrank K V) <
      Module.finrank K V) :
    ∃ F : J → V, (∃ x, (F j₀).val x ≠ 0) ∧
      ∀ x i j, (F i).val x * y x j ^ q = (F j).val x * y x i ^ q := by
  have hinj : Function.Injective (mulCoordinate V W y q mul_mem j₀) := by
    intro v w heq
    apply Subtype.ext
    funext x
    exact mul_right_cancel₀ (pow_ne_zero q (hy x))
      (congrArg (fun u : W => u.val x) heq)
  obtain ⟨v, hv, F, hF, hmul⟩ := GeomKernel.exists_simultaneous_lift_at
    (mulCoordinate V W y q mul_mem j₀) (mulCoordinate V W y q mul_mem)
    hinj hdim j₀ rfl
  have hcoord (i : J) (x : X) :
      (F i).val x * y x j₀ ^ q = v.val x * y x i ^ q :=
    congrArg (fun u : W => u.val x) (hmul i)
  refine ⟨F, ?_, ?_⟩
  · rw [hF]
    by_contra! hall
    exact hv (Subtype.ext (funext hall))
  · intro x i j
    apply mul_right_cancel₀ (pow_ne_zero q (hy x))
    rw [mul_right_comm ((F i).val x), mul_right_comm ((F j).val x),
        hcoord i x, hcoord j x, mul_right_comm]

variable {Z : Type*} [TopologicalSpace Z]

/-- Closed equalities extend from any parametrized set to its closure.
In the projective application these are homogeneous zero loci. -/
theorem cross_on_closure (ι : X → Z) (y : Z → J → K) (q : ℕ) (F : J → Z → K)
    (closed : ∀ i j, IsClosed {z | F i z * y z j ^ q = F j z * y z i ^ q})
    (onChart : ∀ x i j, F i (ι x) * y (ι x) j ^ q = F j (ι x) * y (ι x) i ^ q) :
    ∀ z ∈ closure (Set.range ι), ∀ i j, F i z * y z j ^ q = F j z * y z i ^ q := by
  intro z hz i j
  have inside : Set.range ι ⊆ {w | F i w * y w j ^ q = F j w * y w i ^ q} := by
    rintro _ ⟨x, rfl⟩
    exact onChart x i j
  exact closure_minimal inside (closed i j) hz

/-- Choose polynomial representatives of the restricted functions and extend
their equations to the whole graph. The nonvanishing witness remains on X. -/
theorem exists_cross_on_closure [Fintype J] {P : Type*}
    (V W : Submodule K (X → K)) [FiniteDimensional K V] [FiniteDimensional K W]
    (ι : X → Z) (y : Z → J → K) (q : ℕ) (j₀ : J) (hy : ∀ x, y (ι x) j₀ ≠ 0)
    (mul_mem : ∀ (j : J) {v : X → K}, v ∈ V → (fun x => v x * y (ι x) j ^ q) ∈ W)
    (hdim : Fintype.card J * (Module.finrank K W - Module.finrank K V) <
      Module.finrank K V)
    (admissible : P → Prop) (eval : P → Z → K)
    (represent : ∀ v : V, ∃ p, admissible p ∧ ∀ x, eval p (ι x) = v.val x)
    (closed : ∀ p r, admissible p → admissible r → ∀ i j,
      IsClosed {z | eval p z * y z j ^ q = eval r z * y z i ^ q}) :
    ∃ p : J → P, (∀ j, admissible (p j)) ∧ (∃ x, eval (p j₀) (ι x) ≠ 0) ∧
      ∀ z ∈ closure (Set.range ι), ∀ i j,
        eval (p i) z * y z j ^ q = eval (p j) z * y z i ^ q := by
  obtain ⟨F, ⟨x, hx⟩, hcross⟩ :=
    exists_cross V W (fun u => y (ι u)) q j₀ hy mul_mem hdim
  choose p hp heval using fun j => represent (F j)
  refine ⟨p, hp, ⟨x, ?_⟩, ?_⟩
  · rw [heval j₀ x]
    exact hx
  · apply cross_on_closure ι y q (fun j => eval (p j))
    · exact fun i j => closed _ _ (hp i) (hp j) i j
    · intro u i j
      rw [heval i u, heval j u]
      exact hcross u i j

end Q476.GeomCoordinate
