import Q474.Counter.CofiniteReduction
import Q474.Counter.HomogeneousReduction
import OAI.NumberTheory.Transcendence.Geo.Proj.Equations

/-! The equations on the actual closed graph over the affine base, and
the radical identity furnished by the support of the lifted boundary. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Transcendence.Arith
open scoped NumberField Classical

namespace Q474.Counter
noncomputable section

theorem coordinates_of_rep {ι F : Type} [Field F] (x : (PSpace ι).pt F)
    (u : ι → F) (h : PSpace.Rep x u) : PSpace.HasCoordinates x u := by
  have heq : @PSpace.coordinateRatio ι = fun i j => ⟨PSpace.chart i, PSpace.ratio i j⟩ := by
    funext i j
    exact (eq_of_heq (Sigma.mk.inj (PSpace.chart_ratio_eq_proj i j)).2).symm
  unfold PSpace.HasCoordinates
  rw [heq]
  refine ⟨h.unimod, ?_⟩
  intro T _ _ f i j _ hi
  have h' : PSpace.InChart (x.map f) i := hi
  have hv := h.on_chart f i h' j
  rwa [PSpace.normVec, dite_eq_left h'] at hv

variable {k R : Type} [Field k] [NumberField k] [CommRing R]
    {X Y : Scheme.{0}} {π : X ⟶ Sp k} {D : Set X}

def graphIdealSet (c : Homogeneous π D) (b : k →+* R) (p : Y ⟶ X) (g : Y ⟶ Sp R) :
    Set (MvPolynomial c.embedding.ι R) :=
  PSpace.polys (prod.lift g (p ≫ c.embedding.j)) ∪
    {q | ∃ a ∈ c.equations, q = MvPolynomial.rename c.embedding.index (MvPolynomial.map b a)}

set_option maxHeartbeats 800000 in
theorem graph_radical (c : Homogeneous π D) (b : k →+* R) (p : Y ⟶ X) (g : Y ⟶ Sp R)
    [IsClosedImmersion (prod.lift g (p ≫ c.embedding.j))] (a : R)
    (hbase : ∀ (F : Type) [Field F] (y : Y.pt F),
      (π.pt (p.pt y)).toRingHom = (g.pt y).toRingHom.comp b)
    (hs : ∀ (F : Type) [Field F] (y : Y.pt F), (p.pt y).support ∈ D →
      (g.pt y).toRingHom a = 0)
    (i : c.embedding.ι) :
    MvPolynomial.X i * MvPolynomial.C a ∈ (Ideal.span (graphIdealSet c b p g)).radical := by
  letI : Finite c.embedding.ι := Finite.of_equiv _ c.embedding.index
  apply radical_of_fields
  intro F _ e he
  let r := e.comp MvPolynomial.C
  let w (j : c.embedding.ι) := e (MvPolynomial.X j)
  have heq : e = MvPolynomial.eval₂Hom r w := by
    apply MvPolynomial.ringHom_ext
    · intro u
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      rfl
    · intro j
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      rfl
  rw [map_mul]
  by_cases hi : w i = 0
  · exact mul_eq_zero_of_left hi _
  have hu : PSpace.Unimod w := PSpace.unimod_of_isUnit (i := i) (isUnit_iff_ne_zero.mpr hi)
  obtain ⟨z, hz⟩ := hu.exists_pt
  obtain ⟨y,hg,hj⟩ := (PSpace.Rep.exists_lift_iff g (p ≫ c.embedding.j) (Sp.pt r) hz).mpr
    (by
      intro q hq
      rw [Sp.toRingHom_pt, ← heq]
      exact he q (Or.inl hq))
  have hr : (g.pt y).toRingHom = r := by rw [hg, Sp.toRingHom_pt]
  have hw : PSpace.Rep (c.embedding.j.pt (p.pt y)) w := by
    rw [← Scheme.pt.pt_comp, hj]
    exact hz
  have hcoord : c.embedding.HasCoordinates (p.pt y) (w ∘ c.embedding.index) := by
    apply coordinates_of_rep
    simpa [Function.comp_assoc] using hw
  have hd : (p.pt y).support ∈ D := by
    apply (c.cuts.2 (p.pt y) _ hcoord).mpr
    intro q hq
    have hq' := he (MvPolynomial.rename c.embedding.index (MvPolynomial.map b q))
      (Or.inr ⟨q,hq,rfl⟩)
    rw [heq, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map] at hq'
    rw [hbase F y, hr]
    exact hq'
  have ha := hs F y hd
  rw [hr] at ha
  exact mul_eq_zero_of_right _ ha

end
end Q474.Counter
