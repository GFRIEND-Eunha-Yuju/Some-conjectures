import Q476.CurveTail
import Q476.CurveRationalGraph
import Q476.CurveAffineGeometry
import Q476.AlgoReturnGeometry

/-! The finite exceptional set contributes additional projected targets. -/

namespace Q476.CurveTail

open Q476.Algo Q476.CurveBranchSearch Filter

variable {L Z : Type*} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] {d e : ℕ}

theorem graph_exists (C : DNF (Fin d) L) (point : Z → Fin e → L) (t : Points C → Z)
    (rational : ∀ i, CurveRationalGraph.Rational (fun P : Points C => P.val)
      (fun P => point (t P) i)) :
    ∃ R : DNF (Fin d ⊕ Fin e) L, ∀ P : Points C, ∀ y,
      DNF.Holds R (Sum.elim P.val.val y) ↔ point (t P) = y := by
  have image (x : NormalPoint L d) : DNF.Holds C x.val ↔ ∃ P : Points C, P.val = x := by
    exact ⟨fun h => ⟨⟨x,h⟩, rfl⟩, by rintro ⟨P,rfl⟩; exact P.property⟩
  have fibers (x : NormalPoint L d) : Set.Finite {P : Points C | P.val = x} :=
    (Set.finite_singleton x).preimage (f := fun P : Points C => P.val)
      Subtype.val_injective.injOn
  obtain ⟨R,hR⟩ := CurveRationalGraph.exists_relation (fun P : Points C => P.val)
    (fun P => point (t P)) C image fibers rational
  refine ⟨R, ?_⟩
  intro P y
  rw [hR]
  exact ⟨by rintro ⟨Q,h,e⟩; exact (Subtype.ext h : Q = P) ▸ e, fun h => ⟨P,rfl,h⟩⟩

theorem complete (v : Verifier L d) (charts : List (Fin d → PolyExpr (Fin d) L))
    (j r : ℕ) (C H : DNF (Fin d) L) (surface : Set (NormalPoint L d))
    (g : ReturnGeometry C H charts j r surface)
    (point : Z → Fin e → L) (inj : Function.Injective point)
    (F : DNF (Fin e ⊕ Fin e) L) (f : Z → Z)
    (graph : ∀ z y, DNF.Holds F (Sum.elim (point z) y) ↔ y = point (f z))
    (t : Points C → Z) (fibers : ∀ z, Set.Finite {P | t P = z})
    (rational : ∀ i, CurveRationalGraph.Rational (fun P : Points C => P.val)
      (fun P => point (t P) i))
    (law : ∀ᶠ P in cofinite, Good charts j C t f P)
    (test : Z → List Z → ℕ → Bool)
    (escape : ∀ z S, Function.Injective (fun n : ℕ => f^[n] z) → ∃ m, test z S m = true)
    (submit : ∀ x R z S s N, s ≤ N → test z S (N - s) = true →
      check charts j r C H x point F R (f^[N-s] z) S N = true →
      ∃ m, v.check charts j r C H x m N = true) :
    v.Complete charts j r C H := by
  classical
  intro notWhole x distinct first run
  have inside (n : ℕ) : DNF.Holds C (x n).val := by
    induction n with
    | zero => exact first
    | succ n ih => exact g.into _ _ ih (run n)
  let y := fun n => (⟨x n, inside n⟩ : Points C)
  have one : Function.Injective y :=
    fun _ _ h => distinct (congrArg Subtype.val h)
  have bad : Set.Finite {P | ¬ Good charts j C t f P} := law
  have missed := (g.finite_target notWhole).preimage
    (f := fun P : Points C => P.val) Subtype.val_injective.injOn
  let S := ((bad.union missed).image t).toFinset.toList
  have guard (P : Points C) (h : t P ∉ S) : Good charts j C t f P := by
    by_contra fail
    exact h (Finset.mem_toList.mpr (((bad.union missed).image t).mem_toFinset.mpr
      ⟨P, Or.inl fail, rfl⟩))
  have cover (P : Points C) (p : NormalPoint L d)
      (move : partialIterate (projectiveStep charts) r P.val = some p)
      (hit : DNF.Holds H p.val) : t P ∈ S :=
    Finset.mem_toList.mpr (((bad.union missed).image t).mem_toFinset.mpr
      ⟨P, Or.inr ⟨P.property, p, move, hit⟩, rfl⟩)
  obtain ⟨last, upper⟩ := (bad.preimage one.injOn).bddAbove
  let s := last + 1
  have step (n : ℕ) : t (y (s + (n + 1))) = f (t (y (s + n))) := by
    have ok : Good charts j C t f (y (s + n)) := by
      by_contra fail
      have bound : s + n ≤ last := upper fail
      unfold s at bound
      omega
    rw [← Nat.add_assoc]
    exact ok _ (run (s + n))
  have projected := CurveAffineCheck.projection_injective (fun n => y (s+n))
    (fun _ _ h => Nat.add_left_cancel (one h)) t fibers f step
  obtain ⟨m, passed⟩ := escape (t (y s)) S projected
  have eq (n : ℕ) : f^[n] (t (y s)) = t (y (s+n)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, step n]
  obtain ⟨R,hR⟩ := graph_exists C point t rational
  have checked := realize charts j r C H y run
    (fun P Q move => g.into _ _ P.property move) point inj F f graph t R hR S
    guard cover (s + m)
  obtain ⟨k,hk⟩ := submit (x 0) R (t (y s)) S s (s + m) (Nat.le_add_right _ _)
    (by simpa only [Nat.add_sub_cancel_left] using passed)
    (by rw [Nat.add_sub_cancel_left, eq m]; exact checked)
  exact ⟨k, s + m, hk⟩

end Q476.CurveTail
