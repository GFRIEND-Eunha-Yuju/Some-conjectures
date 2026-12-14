import Q474.Geometry.MixedGraph
import Q474.Geometry.EffectiveFiberChart
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP AtlasProof Q474.Decision Q474.Decision.FieldCode
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data

def joinIndex (n m : ℕ) : Fin n ⊕ Fin m → Fin (n + m) :=
  Sum.elim (Fin.castAdd m) (Fin.natAdd n)

theorem effective_joinIndex :
    Can (INPUT (n m : ℕ), getE (joinIndex n m)) := by
  eff_intro n m
  unfold joinIndex
  eff_change getE (Sum.elim (fun i : Fin n => (⟨i.val,by omega⟩ : Fin (n + m)))
    (fun j : Fin m => (⟨n + j.val,by omega⟩ : Fin (n + m))))
  eff

variable {K : Type} [Field K] {X Y : SchFT K} {s t : Shape}
    (f : X ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom)
    (p : Y ⟶ X) (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
    (k : Fin s.n) (j : Fin t.n)

set_option maxHeartbeats 2200000 in
theorem standard_graph_values (a : K) {ps : List (MvPolynomial (Fin s.n ⊕ Fin t.n) K)}
    {qs : List Poly}
    (hc : Codes (equations ps) (fiberPred (standardAP K s k) (standardAP K t j)
      (standardMap K s k) (p ≫ f) (standardMap K t j) g))
    (h : qs.map (fun q => q.val a (s.n+t.n)) = ps.map (MvPolynomial.rename (joinIndex s.n t.n))) :
    GraphEqs ((shapeEmbedding f hf).patch k) ((shapeEmbedding g hg).patch j) p.hom a qs := by
  intro F _ _ x hx hu ys hl
  let w : Fin s.n → F := ((shapeEmbedding f hf).patch k).ev x
  obtain ⟨z,hz,hv⟩ := (standard_iff K s k (f.hom.pt x) w).mpr
    ⟨ProjectiveEmbedding.patch_ev_self hu,by
      rw [← Scheme.pt.pt_comp]; exact ProjectiveEmbedding.rep_patch hu⟩
  have hb : (standardAP K s k).obj.π.pt z = Sp.pt (algebraMap K F) := by
    rw [← (standardMap K s k).pt_over,hz,f.pt_over,hx]
  obtain ⟨v,rfl⟩ : ∃ v : Fin t.n → F, List.ofFn v = ys := by
    change ys.length = t.n at hl
    rw [← hl]
    exact ⟨_,List.ofFn_get ys⟩
  have ei : Fin.append w v ∘ joinIndex s.n t.n = Sum.elim w v := by
    funext i
    cases i <;> simp [joinIndex]
  have eq : (∀ q ∈ qs, Poly.eval q (algebraMap K F a) (List.ofFn w ++ List.ofFn v) = 0) ↔
      fiberPred (standardAP K s k) (standardAP K t j)
        (standardMap K s k) (p ≫ f) (standardMap K t j) g (algebraMap K F) (Sum.elim w v) := by
    have hz' : (∀ q ∈ qs, Poly.eval q (algebraMap K F a) (List.ofFn (Fin.append w v)) = 0) ↔
        ∀ u ∈ ps.map (MvPolynomial.rename (joinIndex s.n t.n)),
          MvPolynomial.eval₂ (algebraMap K F) (Fin.append w v) u = 0 := by
      rw [← h,List.forall_mem_map]
      simp only [Poly.eval_ofFn']
    rw [← List.ofFn_fin_append,hz',← hc (algebraMap K F) (Sum.elim w v),
      holds_equations,List.forall_mem_map]
    simp only [MvPolynomial.eval₂_rename,ei]
  refine eq.trans ?_
  simp only [fiberPred,Subtype.ext_iff,pt_val,comp_hom,Scheme.pt.pt_comp,
    Sum.elim_comp_inl,Sum.elim_comp_inr]
  constructor
  · rintro ⟨u,y,r,he,hy,hw,hr⟩
    have heq : u.val = z := (standardAP K s k).pt_ext (u.property.trans hb.symm)
      (hw.symm.trans hv.symm)
    rw [heq,hz] at he
    obtain ⟨hj,rep⟩ := (standard_iff K t j (g.hom.pt r.val) v).mp ⟨y.val,hy.symm,hr.symm⟩
    rw [← Scheme.pt.pt_comp] at rep
    obtain ⟨hm,hn⟩ := (ProjectiveEmbedding.patch_iff (e := shapeEmbedding g hg)
      (x := r.val) (i := j) (u := v)).mpr ⟨rep,hj⟩
    letI := hf
    exact ⟨r.val,hm,f.hom.pt_injective he,congrArg List.ofFn hn⟩
  · rintro ⟨y,hy,he,hc'⟩
    have hp : Y.π.pt y = Sp.pt (algebraMap K F) := by rw [← p.pt_over,he,hx]
    obtain ⟨hr,hj⟩ := (ProjectiveEmbedding.patch_iff (e := shapeEmbedding g hg)
      (x := y) (i := j) (u := v)).mp ⟨hy,List.ofFn_inj.mp hc'⟩
    obtain ⟨u,hu',hv'⟩ := (standard_iff K t j (g.hom.pt y) v).mpr
      ⟨hj,by rw [← Scheme.pt.pt_comp]; exact hr⟩
    have hq : (standardAP K t j).obj.π.pt u = Sp.pt (algebraMap K F) := by
      rw [← (standardMap K t j).pt_over,hu',g.pt_over,hp]
    exact ⟨⟨z,hb⟩,⟨u,hq⟩,⟨y,hp⟩,by rw [he,hz],hu'.symm,hv.symm,hv'.symm⟩

set_option maxHeartbeats 2200000 in
theorem standard_graph (a : K) {ps : List (MvPolynomial (Fin s.n ⊕ Fin t.n) K)}
    {qs : List Poly}
    (hc : Codes (equations ps) (fiberPred (standardAP K s k) (standardAP K t j)
      (standardMap K s k) (p ≫ f) (standardMap K t j) g))
    (h : EncodesPolys a (ps.map (MvPolynomial.rename (joinIndex s.n t.n))) qs) :
    GraphEqs ((shapeEmbedding f hf).patch k) ((shapeEmbedding g hg).patch j) p.hom a qs := by
  exact standard_graph_values f hf p g hg k j a hc h.values

end
end Q474.Geometry
