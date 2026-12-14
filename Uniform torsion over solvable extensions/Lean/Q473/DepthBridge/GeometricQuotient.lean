import Q473.DepthBridge.GroundMap

/-! Factorization through the quotient by a finite Galois-stable subgroup. -/

namespace Q473.DepthBridge

open Q473.Variety

/-- The geometric input consists of a quotient over the ground field and
the factorization property for maps over the same field. -/
def HasFiniteQuotients : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (W : AddSubgroup A.Points), (W : Set A.Points).Finite →
    (∀ z : Field.absoluteGaloisGroup K,
      Set.MapsTo (z • ·) (W : Set A.Points) (W : Set A.Points)) →
    ∃ (B : AbelianVariety K) (f : GroundMap A B),
      B.dim = A.dim ∧ Function.Surjective f.pts ∧ f.pts.ker = W ∧
      ∀ (D : AbelianVariety K) (h : GroundMap A D), W ≤ h.pts.ker →
        ∃ u : GroundMap B D, ∀ x, u.pts (f.pts x) = h.pts x

/-- A subgroup killed by n gives a reverse ground-field map whose
composition with the quotient is multiplication by n. -/
theorem quotient_factors (hq : HasFiniteQuotients)
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    {X : Type} [AddCommGroup X] (E : A.Points ≃+ X) (L : AddSubgroup X)
    (hf : (L : Set X).Finite)
    (hs : ∀ z : Field.absoluteGaloisGroup K, ∀ x : A.Points, E x ∈ L → E (z • x) ∈ L)
    (n : ℕ) (hn : ∀ x ∈ L, n • x = 0) :
    ∃ (B : AbelianVariety K) (f : GroundMap A B) (u : GroundMap B A),
      B.dim = A.dim ∧ Function.Surjective f.pts ∧
      (∀ x : A.Points, f.pts x = 0 ↔ E x ∈ L) ∧
      ∀ x : A.Points, u.pts (f.pts x) = n • x := by
  let W := L.comap E.toAddMonoidHom
  have hfin : (W : Set A.Points).Finite := by
    change (E ⁻¹' (L : Set X)).Finite
    exact hf.preimage E.injective.injOn
  have hstable : ∀ z : Field.absoluteGaloisGroup K,
      Set.MapsTo (z • ·) (W : Set A.Points) (W : Set A.Points) := by
    intro z x hx
    exact hs z x hx
  obtain ⟨B, f, hd, hsurj, hker, hfactor⟩ := hq A W hfin hstable
  have hkill : W ≤ (GroundMap.times A n).pts.ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker, GroundMap.times_pts]
    apply E.injective
    rw [map_nsmul, map_zero]
    exact hn (E x) hx
  obtain ⟨u, hu⟩ := hfactor A (GroundMap.times A n) hkill
  refine ⟨B, f, u, hd, hsurj, ?_, fun x => (hu x).trans (GroundMap.times_pts A n x)⟩
  intro x
  change f.pts x = 0 ↔ x ∈ W
  rw [← AddMonoidHom.mem_ker, hker]

end Q473.DepthBridge
