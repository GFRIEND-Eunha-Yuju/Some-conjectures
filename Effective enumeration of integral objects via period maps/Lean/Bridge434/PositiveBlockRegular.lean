import PositiveGlueRegular
import PositiveGenericBlocks
import PositiveBlockEff
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta MvPolynomial
open OAI.NumberTheory.Transcendence.LineBundle OAI.NumberTheory.Vojta.Geometry Bridge434.Jac Q478.External
namespace Positive
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false
variable {M : IntermediateField ℚ ℂ} {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp M} [IsProper π] [Smooth π] {α : M} {e : ProjectiveEmbedding π}

theorem block_regular (i : Fin e.n) [Nonempty (e.patch i).U] (p : List Poly)
    (t : ℕ) {r : ℕ} {v : Fin r → X.Raw}
    (hv : (canonical π * pullLine e ^ t).Generates v)
    {c : X.Fn} (hc : c ≠ 0)
    (h : p.map (fun q => q.eval (π.spFn α) ((e.patch i).coord X.ptFn)) =
      List.ofFn (fun j => c * X.atGen (v j))) :
    GlueExists (e.patch i).ideal t (fun j : Fin p.length => (p.get j).val α e.n) ↔
      HasSection π := by
  letI := π.spFn.toAlgebra
  have he : p.length = r := by simpa using congrArg List.length h
  subst r
  have hb (j : Fin p.length) :
      aeval ((e.patch i).ev X.ptFn) ((p.get j).val α e.n) = c * X.atGen (v j) := by
    have ha := congrArg (fun s : List X.Fn => s[j.val]?) h
    simp only [List.getElem?_map,List.getElem?_ofFn,j.isLt,↓reduceDIte,
      List.getElem?_eq_getElem j.isLt, Option.map_some,Option.some.injEq] at ha
    change (p.get j).eval (algebraMap M X.Fn α) (List.ofFn ((e.patch i).ev X.ptFn)) =
      c * X.atGen (v j) at ha
    rw [Poly.eval_ofFn] at ha
    exact ha
  rw [hasSection_iff_fixed_eff e]
  unfold GlueExists
  refine exists_congr fun m => and_congr_right fun _ => ?_
  rw [glue_regular e i hv _ m (t*m+1) hc hb]
  rw [mul_pow,← pow_mul,pow_succ, mul_comm (pullLine e ^ (t*m)),mul_div_mul_right_eq_div]

theorem block_test_iff {c : VolumeInput} (h : VolumeInput.FixedValid c α e)
    (i : Fin e.n) (hi : patchIndex c.1 c.2.1 = i.val) [Nonempty (e.patch i).U] :
    BlockTest α (e.patch i).ideal c.2.2.1 c.2.2.2 ↔ HasSection π := by
  letI := π.spFn.toAlgebra
  obtain ⟨r,v,hv,⟨p,hp,hne⟩,hall⟩ := generic_blocks h i hi
  constructor
  · rintro ⟨q,hq,hg⟩
    have hn : ∃ f ∈ q, f.eval (π.spFn α) ((e.patch i).coord X.ptFn) ≠ 0 := by
      by_contra! hz
      obtain ⟨m,hm,a,b,ht⟩ := hg
      obtain ⟨w,hw,he,_⟩ := (glueTest_iff (e.patch i) _ _ _ _ _).mp ht
      apply hw
      rw [he]
      apply Finset.sum_eq_zero
      intro j _
      have hf := hz (q.get j) (List.get_mem q j)
      change (q.get j).eval (algebraMap M X.Fn α) (List.ofFn ((e.patch i).ev X.ptFn)) = 0 at hf
      rw [Poly.eval_ofFn] at hf
      rw [hf,zero_pow hm.ne',mul_zero]
    obtain ⟨a,ha,he⟩ := hall q hq hn
    exact (block_regular i q _ hv ha he).mp hg
  · intro hs
    obtain ⟨a,ha,he⟩ := hall p hp hne
    exact ⟨p,hp,(block_regular i p _ hv ha he).mpr hs⟩

#print axioms block_test_iff
end
end Positive
