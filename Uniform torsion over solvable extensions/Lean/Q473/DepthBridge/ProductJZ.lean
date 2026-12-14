import Q473.DepthBridge.ActualFamily
import Q473.PolarBridge.FineUniformisation

/-! The two complementary integral summands of a product-order lattice
are classified independently. Representatives are then chosen inside
the given family for the pairs of classes which occur. -/

noncomputable section
namespace Q473.DepthBridge
open Q473.ModelBridge Q473.PolarBridge

namespace ProductJZ

variable {R : Type} [Ring R]

/-- The fixed-rank theorem supplies finitely many labels for varying
sublattices of a family of free abelian groups of rank n. -/
private theorem summand_labels {n : ℕ}
    (h : ∀ k : ℕ, k ≤ n → JordanZassenhaus.{0} R (Fin k))
    {I : Type} {V : I → Type} [∀ i, AddCommGroup (V i)]
    (basis : ∀ i, Nonempty (V i ≃ₗ[ℤ] (Fin n → ℤ)))
    (W : ∀ i, Submodule ℤ (V i)) (a : ∀ i, R →+* Module.End ℤ ↥(W i)) :
    ∃ C : Type, Finite C ∧ ∃ label : I → C,
      ∀ i j, label i = label j → ∃ e : ↥(W i) ≃ₗ[ℤ] ↥(W j),
        ∀ r x, e (a i r x) = a j r (e x) := by
  classical
  let inclusion (i : I) : ↥(W i) →ₗ[ℤ] (Fin n → ℤ) :=
    (Classical.choice (basis i)).toLinearMap.comp (W i).subtype
  have inj (i : I) : Function.Injective (inclusion i) :=
    (Classical.choice (basis i)).injective.comp (W i).subtype_injective
  have bound (i : I) : Module.finrank ℤ ↥(W i) ≤ n := by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := inclusion i) (inj i)
  let indices (k : Fin (n+1)) := {i : I // Module.finrank ℤ ↥(W i) = k.val}
  have coords (k : Fin (n+1)) (i : indices k) :
      Nonempty (↥(W i.val) ≃ₗ[ℤ] (Fin k.val → ℤ)) := by
    let : Module.Finite ℤ ↥(W i.val) := Module.Finite.of_injective _ (inj i.val)
    let : Module.Free ℤ ↥(W i.val) :=
      Module.Free.of_equiv (LinearEquiv.ofInjective _ (inj i.val)).symm
    exact ⟨(Module.finBasisOfFinrankEq ℤ _ i.property).equivFun⟩
  choose reps finite cover using fun k : Fin (n+1) =>
    h k.val (Nat.le_of_lt_succ k.isLt) (indices k) (fun i => ↥(W i.val))
      (coords k) (fun i => a i.val)
  let : ∀ k, Finite ↥(reps k) := fun k => (finite k).to_subtype
  let C := Σ k, ↥(reps k)
  let index (c : C) : I := c.2.val.val
  have hit (i : I) : ∃ c : C, ∃ e : ↥(W i) ≃ₗ[ℤ] ↥(W (index c)),
      ∀ r x, e (a i r x) = a (index c) r (e x) := by
    let k : Fin (n+1) := ⟨_, Nat.lt_succ_of_le (bound i)⟩
    obtain ⟨j, hj, e, he⟩ := cover k ⟨i, rfl⟩
    exact ⟨⟨k, ⟨j, hj⟩⟩, e, he⟩
  choose label witness using hit
  refine ⟨C, inferInstance, label, ?_⟩
  intro i j hij
  have hj := witness j
  rw [← hij] at hj
  obtain ⟨f, hf⟩ := witness i
  obtain ⟨g, hg⟩ := hj
  refine ⟨f.trans g.symm, fun r x => ?_⟩
  apply g.injective
  simp only [LinearEquiv.trans_apply, g.apply_symm_apply, hf, hg]

variable {V : Type} [AddCommGroup V] (a : R × R →+* Module.End ℤ V)

/-- Restrict the unital diagonal action to either projection image. -/
private def diagonalOn (p : R × R) (hp : ∀ r : R, (r,r) * p = p * (r,r)) :
    R →+* Module.End ℤ ↥(LinearMap.range (a p)) where
  toFun r := (a (r,r)).restrict (p := LinearMap.range (a p)) (q := LinearMap.range (a p)) (by
    rintro _ ⟨x, rfl⟩
    refine ⟨a (r,r) x, ?_⟩
    change (a p * a (r,r)) x = (a (r,r) * a p) x
    rw [← map_mul, ← map_mul, hp])
  map_zero' := LinearMap.ext fun x =>
    Subtype.ext (congrArg (fun T : Module.End ℤ V => T x.val) (map_zero a))
  map_one' := LinearMap.ext fun x =>
    Subtype.ext (congrArg (fun T : Module.End ℤ V => T x.val) (map_one a))
  map_add' r s := LinearMap.ext fun x =>
    Subtype.ext (congrArg (fun T : Module.End ℤ V => T x.val) (map_add a (r,r) (s,s)))
  map_mul' r s := LinearMap.ext fun x =>
    Subtype.ext (congrArg (fun T : Module.End ℤ V => T x.val) (map_mul a (r,r) (s,s)))

private def leftAction := diagonalOn a (1,0) (by intro r; ext <;> simp)
private def rightAction := diagonalOn a (0,1) (by intro r; ext <;> simp)

private def assemble :
    (↥(LinearMap.range (a (1,0))) × ↥(LinearMap.range (a (0,1)))) ≃ₗ[ℤ] V :=
  Submodule.prodEquivOfIsCompl _ _ (by
    have hi : IsIdempotentElem (a (1,0)) := by
      change a (1,0) * a (1,0) = a (1,0)
      rw [← map_mul]
      exact congrArg a (Prod.ext (one_mul _) (zero_mul _))
    have hc : a (0,1) = 1 - a (1,0) := by
      rw [show ((0,1) : R × R) = 1 - (1,0) by ext <;> simp, map_sub, map_one]
    rw [hc, ← LinearMap.IsIdempotentElem.ker_eq_range_one_sub hi]
    exact LinearMap.IsIdempotentElem.isCompl hi)

private theorem assemble_action (r : R × R)
    (x : ↥(LinearMap.range (a (1,0))) × ↥(LinearMap.range (a (0,1)))) :
    assemble a (leftAction a r.1 x.1, rightAction a r.2 x.2) = a r (assemble a x) := by
  have action (p s : R × R) (v : ↥(LinearMap.range (a p))) (hs : s * p = r * p) :
      a s v.val = a r v.val := by
    obtain ⟨z, hz⟩ := v.property
    rw [← hz]
    change (a s * a p) z = (a r * a p) z
    rw [← map_mul, ← map_mul, hs]
  change a (r.1,r.1) x.1.val + a (r.2,r.2) x.2.val = a r (x.1.val + x.2.val)
  rw [map_add]
  exact congrArg₂ (· + ·) (action (1,0) (r.1,r.1) x.1 (by ext <;> simp))
    (action (0,1) (r.2,r.2) x.2 (by ext <;> simp))

/-- No freeness or semisimplicity hypothesis on the ring is needed for
the transfer from one copy to the product. -/
theorem paired {n : ℕ} (h : ∀ k : ℕ, k ≤ n → JordanZassenhaus.{0} R (Fin k)) :
    JordanZassenhaus.{0} (R × R) (Fin n) := by
  intro I V _ basis a
  obtain ⟨C, _, left, sameLeft⟩ := summand_labels h basis
    (fun i => LinearMap.range (a i (1,0))) (fun i => leftAction (a i))
  obtain ⟨D, _, right, sameRight⟩ := summand_labels h basis
    (fun i => LinearMap.range (a i (0,1))) (fun i => rightAction (a i))
  let pair (i : I) : C × D := (left i, right i)
  have finite : (pair '' Set.univ).Finite := Set.toFinite _
  obtain ⟨s, _, hs, image⟩ := finite.exists_subset_finite_image_eq
    (f := pair) (s := Set.univ) (Set.Subset.refl _)
  refine ⟨s, hs, fun i => ?_⟩
  have hi : pair i ∈ pair '' s := by
    rw [image]
    exact ⟨i, Set.mem_univ i, rfl⟩
  obtain ⟨j, hj, he⟩ := hi
  obtain ⟨f, hf⟩ := sameLeft i j (congrArg Prod.fst he.symm)
  obtain ⟨g, hg⟩ := sameRight i j (congrArg Prod.snd he.symm)
  refine ⟨j, hj, ((assemble (a i)).symm.trans (f.prodCongr g)).trans (assemble (a j)), ?_⟩
  intro r v
  obtain ⟨x, rfl⟩ := (assemble (a i)).surjective v
  rw [← assemble_action]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply,
    hf, hg]
  exact assemble_action (a j) r (f x.1, g x.2)

end ProductJZ

/-- For each product entry the bottom intermediate field gives its
ground endomorphism order. The opposite-order theorem covers both blocks. -/
theorem productJordanZassenhaus_of_opposite (h : OppositeOrderJZ) : ProductJordanZassenhaus := by
  intro a D i
  exact ProductJZ.paired (h i.K i.variety ⊥ inferInstance)

end Q473.DepthBridge
