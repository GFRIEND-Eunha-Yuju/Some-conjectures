import Q473.Division.SimpleProjection

/-! The integral endomorphism ring of a simple geometric factor, evaluated
at the base point of the algebraically closed field. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge Q473.Division

variable {L : Type} [Field L] (B : AbelianVariety L)

def simpleOrder : Subring (AddMonoid.End (B.sections (CMBasePoint L))) where
  carrier := {x | ∃ f : GroundMap B B, f.app (CMBasePoint L) = x}
  zero_mem' := ⟨groundZero B B, rfl⟩
  one_mem' := ⟨⟨fun _ => AddMonoidHom.id _, fun _ _ => rfl⟩, rfl⟩
  add_mem' := by
    rintro x y ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨⟨fun T => f.app T + g.app T, ?_⟩, rfl⟩
    intro S T v a
    change f.app S (B.restrict v a) + g.app S (B.restrict v a) =
      B.restrict v (f.app T a + g.app T a)
    rw [f.natural, g.natural, map_add]
  neg_mem' := by
    rintro x ⟨f, rfl⟩
    refine ⟨⟨fun T => -f.app T, ?_⟩, rfl⟩
    intro S T v a
    change -(f.app S (B.restrict v a)) = B.restrict v (-(f.app T a))
    rw [f.natural, map_neg]
  mul_mem' := by
    rintro x y ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f.comp g, rfl⟩

def simpleEnd (f : GroundMap B B) : simpleOrder B :=
  ⟨f.app (CMBasePoint L), f, rfl⟩

theorem simpleOrder_represented (r : simpleOrder B) :
    RepresentedHom B B (𝟙 _) r.val := by
  obtain ⟨f, hf⟩ := r.property
  rw [← hf]
  exact ground_represented f

private theorem simpleOrder_natCast (n : ℕ) (x : B.sections (CMBasePoint L)) :
    (n : ↥(simpleOrder B)).val x = n • x := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_smul]
    rfl
  | succ n ih =>
    rw [Nat.cast_succ, succ_nsmul]
    exact congrArg (· + x) ih

/-- A left quasi-inverse of a nonzero geometric endomorphism gives
an integral left multiple equal to a positive integer. -/
theorem simpleOrder_inverse [IsAlgClosed L] (h : SimpleQuasiInverse L)
    (hs : SimpleOverClosure B) (x : simpleOrder B) (hx : x ≠ 0) :
    ∃ (n : ℕ) (y : simpleOrder B), 0 < n ∧ y * x = (n : ↥(simpleOrder B)) := by
  obtain ⟨f, hf⟩ := x.property
  have hnz : f.app (CMBasePoint L) ≠ 0 := fun hz => hx (Subtype.ext (hf.symm.trans hz))
  obtain ⟨n, r, hn, hr⟩ := h B B hs hs f hnz
  refine ⟨n, simpleEnd B r, hn, Subtype.ext ?_⟩
  change (r.app (CMBasePoint L)).comp x.val = (n : ↥(simpleOrder B)).val
  rw [← hf]
  apply AddMonoidHom.ext
  intro a
  exact (congrArg (fun u : GroundMap B B => u.app (CMBasePoint L) a) hr).trans
    (simpleOrder_natCast B n a).symm

end Q473.ModelBridge
