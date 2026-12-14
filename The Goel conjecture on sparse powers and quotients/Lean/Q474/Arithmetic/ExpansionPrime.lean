import Q474.Arithmetic.ExpansionGraph
import Q474.Arithmetic.ExpansionData

namespace Q474.Arithmetic
open Q474.Geometry Q474.Counter Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open scoped NumberField Classical
noncomputable section
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] {n : ℕ}
  [NumberField K] [NumberField L]
local notation "A" => AddMonoidAlgebra K (Option ι → ℤ)

theorem expansion_patch_rate {a : K} {rel : List Rational.Code}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (hr : Rational.Relation a rel) (g : ι → K) (p : Fin n → A)
    (w : List FieldCode.Code × ℕ × ℕ) (hw : ExpansionData a rel g p 1 w) (l : ℕ) :
    PatchRate a rel g p l (w.1,errorDen (fieldScale rel) l w.2.1) := by
  obtain ⟨⟨xs,hps,hx⟩,hgr⟩ := hw
  refine ⟨⟨1 :: xs,hps,?_⟩,?_,errorDen_pos (fieldScale_pos hgen hr) _ _⟩
  · exact ⟨fun i hi => List.mem_cons_of_mem _ (hx.1 i hi),hx.2.1.trans (Nat.le_succ _),
      fun i hi u hu => List.mem_cons_of_mem _ (hx.2.2.1 i hi u hu),hx.2.2.2.trans (Nat.le_succ _)⟩
  · simp only [familyGraphRate,hgr,Part.map_some]

theorem expansion_patch_multiply (e : K ≃+* L) (g : ι → K) (hg : ∀ j, g j ≠ 0)
    (p : Fin n → A) (l d P C B H : ℕ) (hP : 0 < P) (hH : 0 < H)
    (htail : PatchGraphTail e g hg p l d P C B) : PatchGraphTail e g hg p l d (H * P) C B := by
  obtain ⟨X,π,U,V,first,second,r,s,us,vs,hb,hc,hgraph⟩ := htail
  exact ⟨X,π,U,V,first,second,r,s,us,vs,
    patchBound_dvd hb (dvd_mul_left _ _) (Nat.mul_pos hH hP),
    patchBound_dvd hc (dvd_mul_left _ _) (Nat.mul_pos hH hP),hgraph⟩

set_option maxHeartbeats 2900000 in
theorem effective_torus_prime_of_patch (hgraph : EffectivePatchGraph) : EffectiveTorusPrime := by
  have hscale : Eff fieldScale := eff_iff_computable.mpr fieldScale_primrec.to_comp
  unfold EffectiveTorusPrime
  unfold EffectivePatchGraph at hgraph
  eff_intro' ι K a rel g n p H hgen ha hr hg hind hp hd hH
  have hp' := fun i => (hp i).ne_zero
  eff_obtain w hw := effective_expansion_data ι K a rel g n p 1 hgen ha hr hp'
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  have hs := fieldScale_pos hgen hr
  eff_have : getE (fieldScale rel)
  · eff_apply hscale rel
    eff
  let d := fun l => errorDen (fieldScale rel) l w.2.1
  have hpos (l : ℕ) : 0 < d l := by unfold d errorDen; positivity
  eff_have : getE d
  · eff_intro l
    eff_apply effective_expansion_den (fieldScale rel,l,w.2.1)
    eff
  eff_obtain t ht := hgraph ι K a rel g n p d hgen ha hr hg hind hp hd hpos
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  obtain ⟨hP,@⟨L,instField,instNumber,e,htail⟩⟩ := ht
  have htail' := expansion_patch_multiply e g hg p _ _ _ _ _ H hP hH htail
  have hrate := expansion_patch_rate hgen hr g p w hw t.1
  eff_apply effective_patch_prime_cut ι K a rel g n p t.1 H (w.1,d t.1) (H * t.2.1)
    t.2.2.1 t.2.2.2 hgen ha hr hg hind hp' hH hrate (Nat.mul_pos hH hP)
    (dvd_mul_right _ _) L e htail' <;> eff

end
end Q474.Arithmetic
