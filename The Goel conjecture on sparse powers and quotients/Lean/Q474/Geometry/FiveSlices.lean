import Q474.Geometry.SegreTuple
import Q474.Geometry.ThreeSlices

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
variable {K : Type} [Field K] {n m k l p a : ℕ}

private theorem pair_generates {X : Scheme.{0}} {R U : X.Line}
    (r : Fin n → X.Raw) (u : Fin m → X.Raw) (hr : R.Generates r) (hu : U.Generates u) :
    (R*U).Generates (fun i : Fin (n*m) =>
      r (finProdFinEquiv.symm i).1 * u (finProdFinEquiv.symm i).2) := by
  have h := hr.mul hu
  refine ⟨fun i => h.reg (finProdFinEquiv.symm i),?_⟩
  intro y
  obtain ⟨i,hi⟩ := h.exists_isUnit y
  exact ⟨finProdFinEquiv i,by simpa only [Equiv.symm_apply_apply] using hi⟩

private abbrev FiveIndex (a n m k l p : ℕ) :=
  ((Fin a × (Fin n × Fin m)) × (Fin k × Fin l)) × Fin p

private def fiveProduct {X : Scheme.{0}} (q : Fin a → X.Raw)
    (r : Fin n → X.Raw) (u : Fin m → X.Raw) (v : Fin k → X.Raw)
    (w : Fin l → X.Raw) (z : Fin p → X.Raw) (i : FiveIndex a n m k l p) : X.Raw :=
  q i.1.1.1 * (r i.1.1.2.1 * u i.1.1.2.2) * (v i.1.2.1 * w i.1.2.2) * z i.2

set_option maxHeartbeats 1800000 in
private theorem segre_five (Y : SchFT K) [IsProjective Y.π] {R U V W Z : Y.X.Line}
    (r : Fin n → Y.X.Raw) (u : Fin m → Y.X.Raw) (v : Fin k → Y.X.Raw)
    (w : Fin l → Y.X.Raw) (z : Fin p → Y.X.Raw)
    (hr : R.Generates r) (hu : U.Generates u) (hv : V.Generates v)
    (hw : W.Generates w) (hz : Z.Generates z) :
    ∃ (a : ℕ) (q : Fin a → Y.X.Raw) (e : ProjectiveEmbedding Y.π)
      (ρ : e.ι ≃ FiveIndex a n m k l p),
      PSpace.HasCoords e.j (fun i => fiveProduct q r u v w z (ρ i)) := by
  obtain ⟨b,q,e,ρ,h⟩ := segre_tuple Y _ _ z
    (pair_generates r u hr hu) (pair_generates v w hv hw) hz
  exact ⟨b,q,e,ρ.trans (Equiv.prodCongr
    (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
      finProdFinEquiv.symm) (Equiv.refl _)),h⟩

variable {X : Scheme.{0}} {π : X ⟶ Sp K} {e : ProjectiveEmbedding π}

set_option maxHeartbeats 2000000 in
private theorem five_tuple_slices (j : Fin e.n) (q : Fin a → X.Raw)
    (r : Fin n → X.Raw) (u : Fin m → X.Raw) (v : Fin k → X.Raw)
    (w : Fin l → X.Raw) (z : Fin p → X.Raw) (ρ : e.ι ≃ FiveIndex a n m k l p)
    (h : PSpace.HasCoords e.j (fun i => fiveProduct q r u v w z (ρ i))) :
    ∃ b c d f g, PolynomialTuple (e.patch j) r b ∧ PolynomialTuple (e.patch j) u c ∧
      PolynomialTuple (e.patch j) v d ∧ PolynomialTuple (e.patch j) w f ∧
      PolynomialTuple (e.patch j) z g := by
  let t := ρ (e.index j)
  refine ⟨_,_,_,_,_,
    slice_tuple j h r t.1.1.2.1 (fun i => ρ.symm (((t.1.1.1,i,t.1.1.2.2),t.1.2),t.2))
      (q t.1.1.1 * u t.1.1.2.2 * v t.1.2.1 * w t.1.2.2 * z t.2) (ρ.symm_apply_apply _) ?_,
    slice_tuple j h u t.1.1.2.2 (fun i => ρ.symm (((t.1.1.1,t.1.1.2.1,i),t.1.2),t.2))
      (q t.1.1.1 * r t.1.1.2.1 * v t.1.2.1 * w t.1.2.2 * z t.2) (ρ.symm_apply_apply _) ?_,
    slice_tuple j h v t.1.2.1 (fun i => ρ.symm ((t.1.1,i,t.1.2.2),t.2))
      (q t.1.1.1 * r t.1.1.2.1 * u t.1.1.2.2 * w t.1.2.2 * z t.2) (ρ.symm_apply_apply _) ?_,
    slice_tuple j h w t.1.2.2 (fun i => ρ.symm ((t.1.1,t.1.2.1,i),t.2))
      (q t.1.1.1 * r t.1.1.2.1 * u t.1.1.2.2 * v t.1.2.1 * z t.2) (ρ.symm_apply_apply _) ?_,
    slice_tuple j h z t.2 (fun i => ρ.symm (t.1,i))
      (q t.1.1.1 * (r t.1.1.2.1 * u t.1.1.2.2) * (v t.1.2.1 * w t.1.2.2))
      (ρ.symm_apply_apply _) ?_⟩
  all_goals intro i; simp only [Equiv.apply_symm_apply,fiveProduct]; try ring

set_option maxHeartbeats 2200000 in
private theorem marked_patch [IsIntegral X] (q : Fin a → X.Raw)
    (r : Fin n → X.Raw) (u : Fin m → X.Raw) (v : Fin k → X.Raw)
    (w : Fin l → X.Raw) (z : Fin p → X.Raw) (ρ : e.ι ≃ FiveIndex a n m k l p)
    (h : PSpace.HasCoords e.j (fun i => fiveProduct q r u v w z (ρ i)))
    (i : Fin k) (hi : X.atGen (v i) ≠ 0) :
    ∃ j : Fin e.n, ((e.patch j).U : Set X).Nonempty ∧
      ∀ (F : Type) [Field F] (x : X.pt F), x.support ∈ (e.patch j).U → x.eval (v i) ≠ 0 := by
  have rep (F : Type) [Field F] (x : X.pt F) :
      e.Rep x ((fun t => x.eval (fiveProduct q r u v w z (ρ t))) ∘ e.index) :=
    ProjectiveEmbedding.rep_comp (h.rep x)
  obtain ⟨Q,hQ,hx⟩ := e.patches_cover X.ptFn.support
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hQ
  let t := ρ (e.index j)
  let b := e.index.symm (ρ.symm ((t.1.1,i,t.1.2.2),t.2))
  have he := ((rep X.Fn X.ptFn).mem_patch_iff j).mp hx
  have hne : X.ptFn.eval (v i) ≠ 0 := by rw [Scheme.eval_ptFn]; exact hi
  simp only [Function.comp_apply,fiveProduct,map_mul,IsUnit.mul_iff] at he
  refine ⟨b,⟨X.ptFn.support,((rep X.Fn X.ptFn).mem_patch_iff b).mpr ?_⟩,?_⟩
  · simp only [Function.comp_apply,b,Equiv.apply_symm_apply,fiveProduct,map_mul,IsUnit.mul_iff]
    exact ⟨⟨he.1.1,isUnit_iff_ne_zero.mpr hne,he.1.2.2⟩,he.2⟩
  · intro F _ x hx
    have hx' := ((rep F x).mem_patch_iff b).mp hx
    simp only [Function.comp_apply,b,Equiv.apply_symm_apply,fiveProduct,map_mul,IsUnit.mul_iff] at hx'
    exact hx'.1.2.1.ne_zero

set_option maxHeartbeats 3000000 in
theorem five_slices [NumberField K] (Y : SchFT K) [IsIntegral Y.X] [IsProjective Y.π] {R U V W Z : Y.X.Line}
    (r : Fin n → Y.X.Raw) (u : Fin m → Y.X.Raw) (v : Fin k → Y.X.Raw)
    (w : Fin l → Y.X.Raw) (z : Fin p → Y.X.Raw)
    (hr : R.Generates r) (hu : U.Generates u) (hv : V.Generates v)
    (hw : W.Generates w) (hz : Z.Generates z) (i : Fin k) (hi : Y.X.atGen (v i) ≠ 0) :
    ∃ (t : Shape) (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
      (j : Fin t.n) (b : Fin n → MvPolynomial (Fin t.n) K)
      (c : Fin m → MvPolynomial (Fin t.n) K) (d : Fin k → MvPolynomial (Fin t.n) K)
      (f : Fin l → MvPolynomial (Fin t.n) K) (h : Fin p → MvPolynomial (Fin t.n) K),
      (((shapeEmbedding g hg).patch j).U : Set Y.X).Nonempty ∧
      PolynomialTuple ((shapeEmbedding g hg).patch j) r b ∧
      PolynomialTuple ((shapeEmbedding g hg).patch j) u c ∧
      PolynomialTuple ((shapeEmbedding g hg).patch j) v d ∧
      PolynomialTuple ((shapeEmbedding g hg).patch j) w f ∧
      PolynomialTuple ((shapeEmbedding g hg).patch j) z h ∧
      ∀ (F : Type) [Field F] (x : Y.X.pt F),
        x.support ∈ ((shapeEmbedding g hg).patch j).U → x.eval (v i) ≠ 0 := by
  obtain ⟨a,q,e,ρ,h⟩ := segre_five Y r u v w z hr hu hv hw hz
  obtain ⟨t,g,hg,rfl⟩ := shape_of_embedding (X := Y) e
  obtain ⟨j,hj,hn⟩ := marked_patch (e := shapeEmbedding g hg) q r u v w z ρ h i hi
  obtain ⟨b,c,d,f,p,hb,hc,hd,hf,hp⟩ :=
    five_tuple_slices (e := shapeEmbedding g hg) j q r u v w z ρ h
  exact ⟨t,g,hg,j,b,c,d,f,p,hj,hb,hc,hd,hf,hp,hn⟩

end
end Q474.Geometry

