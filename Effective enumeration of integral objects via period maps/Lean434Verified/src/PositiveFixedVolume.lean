import VolumeValid

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence Bridge434.Jac MvPolynomial

namespace Q478.External
set_option synthInstance.maxSize 1000
set_option maxHeartbeats 3600000

def VolumeInput.FixedValid {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K}
    (c : VolumeInput) (α : K) (e : ProjectiveEmbedding π) : Prop :=
  ∀ i : Fin e.n, patchIndex c.1 c.2.1 = i.val →
    ∃ (m : ℕ) (v : Fin m → X.Raw)
      (ps : List (Fin m → Poly)),
    c.2.2.2 = ps.map List.ofFn ∧ (pullLine e).Generates (pullCoords e) ∧
    (∀ {F : Type} [Field F] [Algebra K F] (y : X.pt F),
      π.pt y = Sp.pt (algebraMap K F) → y.support ∈ (e.patch i).U →
      e.Rep y (fun j => y.eval (pullCoords e j))) ∧
    ∃ hp : (Geometry.canonical π * pullLine e ^ c.2.2.1).Generates v,
      (rawGenerator hp).Realizes (𝟙 X) (e.patch i) α (guardedRecipe (ps.map List.ofFn))

theorem VolumeInput.FixedValid.valid {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K}
    {c : VolumeInput} {α : K} {e : ProjectiveEmbedding π}
    (h : VolumeInput.FixedValid c α e) : VolumeInput.Valid c α e :=
  fun i hi => ⟨pullLine e, pullCoords e, h i hi⟩

section
variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}
    {β r : Type} [Fintype r] [DecidableEq r] {n m : ℕ}

/-- Stalk relations, coverage by Jacobian minors and polynomial evaluation
are the three obligations on the list of computed determinant blocks. -/
theorem fixed_valid_of_jacobian_blocks (h : SmoothN π n) (e : ProjectiveEmbedding π)
    (α : k) (c : Coeff) (eqs : EqProjective)
    (ρ : r ⊕ Fin n ≃ Fin e.n)
    (ord : Fin m ≃ (Fin n → (r ⊕ Fin n) × (r ⊕ Fin n)))
    (blocks : List β) (q : β → Fin m → Poly)
    (g : β → r → MvPolynomial (r ⊕ Fin n) k)
    (he : ∀ i : Fin e.n, patchIndex c eqs = i.val →
      ∀ {F : Type} [Field F] [Algebra k F] (y : X.pt F),
      π.pt y = Sp.pt (algebraMap k F) → y.support ∈ (e.patch i).U →
      letI := (π.spOs y.support).toAlgebra
      let z := fun j => e.ratio i (ρ j) y.support
      let G := fun l => (Matrix.of fun a j => aeval z (pderiv j (g l a))).map y.evalOs
      (∀ l ∈ blocks, ∀ a, aeval z (g l a) = 0) ∧
      (∃ l ∈ blocks, ∃ a : r → r ⊕ Fin n, ((G l).submatrix id a).det ≠ 0) ∧
      (∀ l ∈ blocks, ∀ j, (q l j).eval (algebraMap k F α) ((e.patch i).coord y) =
        (stack (G l) (pairRows (y.evalOs ∘ z) (ord j))).det)) :
    VolumeInput.FixedValid (c, eqs, 2*n, (blocks.map q).map List.ofFn) α e := by
  intro i hi
  refine ⟨m, fun j => rawVolume h (pullCoords e ∘ ρ) (ord j),
    blocks.map q, rfl, pullCoords_generates e, pullCoords_rep e i,
    projective_generates h e ρ ord, ?_⟩
  apply guarded_raw_realizes
  intro F _ _ y hy hu
  obtain ⟨b, hu', ht, hs, hz⟩ := projective_chart h e ρ i hu
  obtain ⟨hg, hm, hv⟩ := he i hi y hy hu
  refine positive_blocks h (e.patch i) α y (pullCoords e) ρ (e.ratio i ∘ ρ)
    (ρ.symm i) b ?_ ?_ ?_ hz ord blocks q g hg hm hv
  · simpa only [Equiv.apply_symm_apply] using hu'
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using ht
  · intro j
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hs (ρ j)
end

section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X] {π : X ⟶ Sp k}
    {β r : Type} [Fintype r] [DecidableEq r] {n m : ℕ}

theorem fixed_valid_of_geometric_blocks (h : SmoothN π n) (e : ProjectiveEmbedding π)
    (α : k) (c : Coeff) (eqs : EqProjective)
    (ρ : r ⊕ Fin n ≃ Fin e.n)
    (ord : Fin m ≃ (Fin n → (r ⊕ Fin n) × (r ⊕ Fin n)))
    (blocks : List β) (q : β → Fin m → Poly)
    (g : β → r → MvPolynomial (r ⊕ Fin n) k)
    (hq : ∀ l ∈ blocks, ∀ j, (q l j).val α e.n = rename ρ (jacDet (g l) (ord j)))
    (he : ∀ i : Fin e.n, patchIndex c eqs = i.val →
      ∀ x : X.pt Ω, π.pt x = Sp.pt (algebraMap k Ω) → x.support ∈ (e.patch i).U →
      (∀ l ∈ blocks, ∀ a, aeval ((e.patch i).ev x ∘ ρ) (g l a) = 0) ∧
      (∃ l ∈ blocks, ∃ a : r → r ⊕ Fin n,
        aeval ((e.patch i).ev x ∘ ρ) (minorPoly (g l) id a) ≠ 0)) :
    VolumeInput.FixedValid (c, eqs, 2*n, (blocks.map q).map List.ofFn) α e := by
  apply fixed_valid_of_jacobian_blocks h e α c eqs ρ ord blocks q g
  intro i hi F _ _ y hy hu
  letI := (π.spOs y.support).toAlgebra
  obtain ⟨hg, hm⟩ := geometric_relations (Ω := Ω) (e.patch i) ρ blocks g (he i hi) y hy hu
  refine ⟨hg, hm, ?_⟩
  intro l hl j
  change (q l j).eval _ (List.ofFn ((e.patch i).ev y)) = _
  rw [Poly.eval_ofFn]
  let xy : Fin e.n → F := fun a => y.eval (e.ratio i a)
  change aeval xy ((q l j).val α e.n) = _
  rw [hq l hl j, aeval_rename, jacDet_eval]
  apply congrArg Matrix.det
  ext a b
  cases a with
  | inl a =>
    exact (evalOs_aeval y hy (fun u => e.ratio i (ρ u) y.support)
      (pderiv b (g l a))).symm
  | inr a => rfl
end

section
variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} {π : X ⟶ Sp k}
    {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

theorem jacInput_fixed_valid [AlgebraicGeometry.IsReduced X] {n : ℕ}
    (h : SmoothN π n) (e : ProjectiveEmbedding π) (α : k)
    (c : Coeff) (eqs : EqProjective) (ps : List Poly) (hd : eqs.1 = e.n)
    (hgeo : FullJacobian Ω e α c eqs n ps) :
    VolumeInput.FixedValid (jacInput (c, eqs, n, ps)) α e := by
  let r := e.n - n
  have hr : r+n = e.n := Nat.sub_add_cancel hgeo.1
  let ρ := volumeIndex hr
  obtain ⟨blocks, hb, hm⟩ := relationRows_spec ps r
  obtain ⟨m, order, ho⟩ := orderedPairs_spec e.n n
  let ord := order.trans (Equiv.arrowCongr (Equiv.refl (Fin n)) (Equiv.prodCongr ρ.symm ρ.symm))
  let q := fun (b : Fin r → Poly) (j : Fin m) =>
    jacCode e.n (List.ofFn b) (List.ofFn fun l => ((order j l).1.val, (order j l).2.val))
  let g := fun (b : Fin r → Poly) (a : Fin r) => rename ρ.symm ((b a).val α e.n)
  have hrows : jacBlocks eqs.1 n ps = (blocks.map q).map List.ofFn := by
    rw [hd, jacBlocks, hb, ho, List.map_map, List.map_map]
    apply congrArg (fun f => blocks.map f)
    funext b
    simp only [Function.comp_apply, List.map_ofFn]
    rfl
  change VolumeInput.FixedValid (c, eqs, 2*n, jacBlocks eqs.1 n ps) α e
  rw [hrows]
  refine fixed_valid_of_geometric_blocks (Ω := Ω) h e α c eqs ρ ord blocks q g ?_ ?_
  · intro b _ j
    exact jacCode_val α hr b (order j)
  · intro i hi x hx hu
    obtain ⟨hz, b, hmem, a, ha⟩ := hgeo.2 i hi x hx hu
    constructor
    · intro l hl j
      have ht := hz (l j) ((hm l).mp hl j)
      let xy : Fin e.n → Ω := fun a => x.eval (e.ratio i a)
      change aeval (xy ∘ ρ) (rename ρ.symm ((l j).val α e.n)) = 0
      rw [aeval_rename, Function.comp_assoc, ρ.self_comp_symm, Function.comp_id]
      exact ht
    · refine ⟨b, (hm b).mpr hmem, ρ.symm ∘ a, ?_⟩
      exact (minor_rename_equiv ρ (fun j => (b j).val α e.n) a
        ((e.patch i).ev x)).trans_ne ha
end

#print axioms jacInput_fixed_valid
end Q478.External
