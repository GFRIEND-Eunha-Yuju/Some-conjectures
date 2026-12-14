import Q473.HeightBridge.ChartPresentations

/-!
# The projective point attached to coordinates is independent of the chart

The point on the overlap is obtained by localizing at the product.
Its two restrictions agree with the original evaluations by uniqueness
of the extension to a localization.
-/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

noncomputable section

namespace Q473.Height

variable {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedRing 𝒜] (t : S →+* k)

def chartPointMap (f : S) (hf : t f ≠ 0) :
    CommRingCat.of (Away 𝒜 f) ⟶ CommRingCat.of k :=
  CommRingCat.ofHom
    ((IsLocalization.Away.lift f (S := Localization.Away f) (g := t)
      (isUnit_iff_ne_zero.mpr hf)).comp
      (algebraMap (Away 𝒜 f) (Localization.Away f)))

set_option backward.isDefEq.respectTransparency false in
theorem chartPointMap_restrict {f g z : S} {e : ℕ} (hg : g ∈ 𝒜 e)
    (hz : z = f * g) (hf : t f ≠ 0) (ht : t z ≠ 0) :
    CommRingCat.ofHom (awayMap 𝒜 hg hz) ≫ chartPointMap 𝒜 t z ht =
      chartPointMap 𝒜 t f hf := by
  ext a
  unfold chartPointMap
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_awayMap]
  simp only [← RingHom.comp_apply]
  congr 1
  apply IsLocalization.ringHom_ext (M := .powers f)
  ext i
  simp [Localization.awayLift]

private theorem awayι_degree_eq {f : S} {d e : ℕ} (h : d = e)
    (hf : f ∈ 𝒜 d) (hd : 0 < d) (hf' : f ∈ 𝒜 e) (he : 0 < e) :
    Proj.awayι 𝒜 f hf hd = Proj.awayι 𝒜 f hf' he := by
  subst e
  rfl

/-- The two chart descriptions of a projective point agree. -/
theorem chartPoint_overlap {f g : S} {d e : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (hg : g ∈ 𝒜 e) (he : 0 < e) (htf : t f ≠ 0) (htg : t g ≠ 0) :
    Spec.map (chartPointMap 𝒜 t f htf) ≫ Proj.awayι 𝒜 f hf hd =
    Spec.map (chartPointMap 𝒜 t g htg) ≫ Proj.awayι 𝒜 g hg he := by
  have ht : t (f * g) ≠ 0 := (map_mul t f g).trans_ne (mul_ne_zero htf htg)
  rw [← chartPointMap_restrict 𝒜 t hg rfl htf ht,
    ← chartPointMap_restrict 𝒜 t hf (mul_comm f g) htg ht,
    Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
  exact congrArg (fun l => Spec.map (chartPointMap 𝒜 t (f * g) ht) ≫ l)
    (awayι_degree_eq 𝒜 (Nat.add_comm d e) _ _ _ _)

/-- Compatibility for two homogeneous polynomials on a fixed quotient. -/
theorem quotient_chart_overlap {D : Type} (I : Ideal (MvPolynomial D k))
    [GradedRing (quotientPieces I)] (x : D → k)
    (hI : ∀ g ∈ I, MvPolynomial.eval x g = 0)
    (Q T : MvPolynomial D k) {d e : ℕ}
    (hQ : Q.IsHomogeneous d) (hd : 0 < d)
    (hT : T.IsHomogeneous e) (he : 0 < e)
    (hq : MvPolynomial.eval x Q ≠ 0) (ht : MvPolynomial.eval x T ≠ 0) :
    Spec.map (gradedChartHom (quotientPieces I) (Ideal.Quotient.mkₐ k I) Q
      (quotientPointLift I x hI Q hq)) ≫
      Proj.awayι (quotientPieces I) _ (quotientPieces_mem I hQ) hd =
    Spec.map (gradedChartHom (quotientPieces I) (Ideal.Quotient.mkₐ k I) T
      (quotientPointLift I x hI T ht)) ≫
      Proj.awayι (quotientPieces I) _ (quotientPieces_mem I hT) he := by
  let t := Ideal.Quotient.lift I (MvPolynomial.eval x) hI
  have h₁ : t (Ideal.Quotient.mkₐ k I Q) ≠ 0 :=
    (Ideal.Quotient.lift_mk I (MvPolynomial.eval x) hI).trans_ne hq
  have h₂ : t (Ideal.Quotient.mkₐ k I T) ≠ 0 :=
    (Ideal.Quotient.lift_mk I (MvPolynomial.eval x) hI).trans_ne ht
  exact chartPoint_overlap (quotientPieces I) t
    (quotientPieces_mem I hQ) hd (quotientPieces_mem I hT) he h₁ h₂

end Q473.Height
