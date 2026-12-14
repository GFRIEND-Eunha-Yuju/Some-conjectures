import Q476.AlgoZariski

namespace Q476.Algo
open TopologicalSpace MvPolynomial
open scoped Zariski
variable {K : Type*} [Field K] {d : ℕ}

theorem homogeneous_neighbourhood {U : Set (NormalPoint K d)}
    (hu : IsOpen U) (x : NormalPoint K d) (hx : x ∈ U) :
    ∃ p : MvPolynomial (Fin d) K, ∃ n, p.IsHomogeneous n ∧ eval x.val p ≠ 0 ∧
      ∀ y : NormalPoint K d, y ∉ U → eval y.val p = 0 := by
  change TopologicalSpace.GenerateOpen (normalSubbasis K d) U at hu
  induction hu with
  | basic s hs =>
    obtain ⟨p,n,hp,rfl⟩ := hs
    exact ⟨p,n,hp,hx,fun y hy => Classical.byContradiction fun h => hy h⟩
  | univ => exact ⟨1,0, isHomogeneous_one _ _, by simp, by simp⟩
  | inter s t _ _ ih ik =>
    obtain ⟨p,n,hp,hn,hs⟩ := ih hx.1
    obtain ⟨q,m,hq,hm,ht⟩ := ik hx.2
    refine ⟨p*q, n+m, hp.mul hq, by rw [map_mul]; exact mul_ne_zero hn hm, ?_⟩
    intro y hy
    rw [map_mul]
    by_cases ys : y ∈ s
    · rw [ht y (fun h => hy ⟨ys,h⟩), mul_zero]
    · rw [hs y ys, zero_mul]
  | sUnion s _ ih =>
    obtain ⟨t,ht,hxt⟩ := hx
    obtain ⟨p,n,hp,hn,h⟩ := ih t ht hxt
    exact ⟨p,n,hp,hn,fun y hy => h y fun yt => hy ⟨t,ht,yt⟩⟩

noncomputable def outsideIdeal (s : Opens (NormalPoint K d)) :
    Ideal (MvPolynomial (Fin d) K) :=
  vanishingIdeal K (Subtype.val '' (s : Set (NormalPoint K d))ᶜ)

theorem outsideIdeal_mono : StrictMono (outsideIdeal (K := K) (d := d)) := by
  intro s t h
  apply lt_of_le_not_ge
  · exact vanishingIdeal_anti_mono (Set.image_mono (Set.compl_subset_compl.mpr h.le))
  intro bad
  apply h.not_ge
  intro x hx
  obtain ⟨p,n,hp,hn,hz⟩ := homogeneous_neighbourhood t.isOpen x hx
  have hm : p ∈ outsideIdeal t := by
    rintro _ ⟨y,hy,rfl⟩
    rw [aeval_eq_eval]
    exact hz y hy
  by_contra hs
  have zero := (mem_vanishingIdeal_iff.mp (bad hm)) _ ⟨x,hs,rfl⟩
  rw [aeval_eq_eval] at zero
  exact hn zero

namespace Zariski

scoped instance normalNoetherian : NoetherianSpace (NormalPoint K d) :=
  (outsideIdeal_mono (K := K) (d := d)).wellFoundedGT

end Zariski
end Q476.Algo

