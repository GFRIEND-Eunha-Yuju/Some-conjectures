import Q474.Counter.GraphPlace
import Q474.Counter.GraphEmbedding

/-! Contact above an affine parameter space mapped to a separated base.
The point on the model can be any lift of the given parameter. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Transcendence.Arith
open scoped NumberField Classical

namespace Q474.Counter
variable {k R K : Type} [Field k] [NumberField k] [CommRing R] [Field K] [NumberField K]
    {X Y : Scheme.{0}} {D : Set X}

theorem sp_map_comp (b : k →+* R) {F : Type} [Field F] (u : (Sp R).pt F) :
    ((Sp.map b).pt u).toRingHom = u.toRingHom.comp b := by
  obtain ⟨r,rfl⟩ := Sp.ptEquiv.symm.surjective u
  have h : (Sp.map b).pt (Sp.pt r) = Sp.pt (r.comp b) := by
    apply Scheme.pt.ext
    rw [Scheme.pt.hom_pt, Sp.hom_pt, Sp.hom_pt, Sp.map_comp]
  change ((Sp.map b).pt (Sp.pt r)).toRingHom = (Sp.pt r).toRingHom.comp b
  rw [h, Sp.toRingHom_pt, Sp.toRingHom_pt]

set_option maxHeartbeats 900000 in
theorem pullback_contact (π : Y ⟶ Sp k) [IsSeparated π] (φ : X ⟶ Y)
    (c : Homogeneous (φ ≫ π) D)
    (t : Sp R ⟶ Y) (b : k →+* R) (ht : t ≫ π = Sp.map b) (a : R)
    (hs : ∀ (F : Type) [Field F] (x : X.pt F) (r : R →+* F),
      φ.pt x = t.pt (Sp.pt r) → x.support ∈ D → r a = 0)
    (test : FinPlace K → (R →+* K) → Prop)
    (hb : ∀ a, ∀ᶠ v in cofinite, ∀ e, test v e → v.valuation K (e a) ≤ 1) :
    ∀ᶠ v in cofinite, ∀ (x : X.pt K) (r : R →+* K), φ.pt x = t.pt (Sp.pt r) →
      test v r → c.hit x v → v.valuation K (r a) < 1 := by
  letI := c.embedding.closed
  letI := closed_graph_embedding π φ t c.embedding.j
  have hbase (F : Type) [Field F] (y : (pullback φ t).pt F) :
      ((φ ≫ π).pt ((pullback.fst φ t).pt y)).toRingHom =
        ((pullback.snd φ t).pt y).toRingHom.comp b := by
    rw [← Scheme.pt.pt_comp, ← Category.assoc, pullback.condition, Category.assoc, ht,
      Scheme.pt.pt_comp, sp_map_comp]
  have hsupport (F : Type) [Field F] (y : (pullback φ t).pt F)
      (hy : ((pullback.fst φ t).pt y).support ∈ D) :
      ((pullback.snd φ t).pt y).toRingHom a = 0 := by
    apply hs F _ _ _ hy
    rw [Sp.pt_toRingHom, ← Scheme.pt.pt_comp, pullback.condition, Scheme.pt.pt_comp]
  filter_upwards [closed_graph_contact c b (pullback.fst φ t) (pullback.snd φ t)
    a hbase hsupport test hb] with v hv x r hx hr hit
  let y : (pullback φ t).pt K :=
    ⟨pullback.lift x.hom (Sp.pt r).hom (congrArg Scheme.pt.hom hx)⟩
  have h₁ : (pullback.fst φ t).pt y = x := Scheme.pt.ext (pullback.lift_fst ..)
  have h₂ : (pullback.snd φ t).pt y = Sp.pt r := Scheme.pt.ext (pullback.lift_snd ..)
  have h := hv y
  rw [h₁, h₂, Sp.toRingHom_pt] at h
  exact h hr hit

end Q474.Counter
