import Q476.NormalNoetherian


namespace Q476.Algo
open MvPolynomial TopologicalSpace
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {d : ℕ}

noncomputable def coneIdeal (Z : Set (NormalPoint K d)) : Ideal (MvPolynomial (Fin d) K) :=
  ((vanishingIdeal K (Subtype.val '' Z)).homogeneousCore
    (homogeneousSubmodule (Fin d) K)).toIdeal

theorem cone_vanish {Z : Set (NormalPoint K d)} {p : MvPolynomial (Fin d) K}
    (h : p ∈ coneIdeal Z) (x : NormalPoint K d) (hx : x ∈ Z) :
    eval x.val p = 0 := by
  have v : p ∈ vanishingIdeal K (Subtype.val '' Z) :=
    Ideal.toIdeal_homogeneousCore_le (homogeneousSubmodule (Fin d) K)
      (vanishingIdeal K (Subtype.val '' Z)) h
  exact v _ ⟨x,hx,rfl⟩

theorem cone_mem {Z : Set (NormalPoint K d)} {p : MvPolynomial (Fin d) K} {n : ℕ}
    (hp : p.IsHomogeneous n) (h : ∀ x ∈ Z, eval x.val p = 0) :
    p ∈ coneIdeal Z := by
  apply Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n,hp⟩
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem cone_antitone : Antitone (coneIdeal (K := K) (d := d)) := by
  intro Z W sub
  exact Ideal.homogeneousCore_mono _ (vanishingIdeal_anti_mono (Set.image_mono sub))

theorem cone_strict {Z W : Set (NormalPoint K d)} (hc : IsClosed Z) (h : Z ⊂ W) :
    coneIdeal W < coneIdeal Z := by
  refine lt_of_le_not_ge (cone_antitone h.1) ?_
  intro le
  obtain ⟨x,hx,hn⟩ := Set.exists_of_ssubset h
  obtain ⟨p,n,hp,hne,hz⟩ := homogeneous_neighbourhood hc.isOpen_compl x hn
  exact hne (cone_vanish (le (cone_mem hp (fun y hy => hz y (fun h' => h' hy)))) x hx)

theorem cone_prime {Z : Set (NormalPoint K d)} (h : IsIrreducible Z) :
    (coneIdeal Z).IsPrime := by
  have hg : (coneIdeal Z).IsHomogeneous (homogeneousSubmodule (Fin d) K) :=
    HomogeneousIdeal.isHomogeneous _
  apply hg.isPrime_of_homogeneous_mem_or_mem
  · intro he
    obtain ⟨x,hx⟩ := h.nonempty
    have van := cone_vanish (p := 1) (Z := Z) (by rw [he]; trivial) x hx
    simpa using van
  rintro p q ⟨n,hp⟩ ⟨m,hq⟩ hpq
  change p.IsHomogeneous n at hp
  change q.IsHomogeneous m at hq
  by_contra! bad
  have ex : ∃ x ∈ Z, eval x.val p ≠ 0 := by
    by_contra! hz
    exact bad.1 (cone_mem hp hz)
  have ey : ∃ y ∈ Z, eval y.val q ≠ 0 := by
    by_contra! hz
    exact bad.2 (cone_mem hq hz)
  obtain ⟨x,hx,px⟩ := ex
  obtain ⟨y,hy,qy⟩ := ey
  obtain ⟨z,hz,pz,qz⟩ := h.isPreirreducible _ _ (isOpen_homogeneous_ne hp)
    (isOpen_homogeneous_ne hq) ⟨x,hx,px⟩ ⟨y,hy,qy⟩
  exact mul_ne_zero pz qz ((map_mul (eval z.val) p q).symm.trans (cone_vanish hpq z hz))

theorem cone_vertex {Z : Set (NormalPoint K d)} (h : Z.Nonempty) :
    coneIdeal Z < RingHom.ker (eval (0 : Fin d → K)) := by
  obtain ⟨x,hx⟩ := h
  refine lt_of_le_not_ge ?_ ?_
  · intro p hp
    rw [RingHom.mem_ker]
    have hg : (coneIdeal Z).IsHomogeneous (homogeneousSubmodule (Fin d) K) :=
      HomogeneousIdeal.isHomogeneous _
    rw [← sum_homogeneousComponent p, map_sum]
    apply Finset.sum_eq_zero
    intro n _
    have hv := cone_vanish (homogeneousComponent_mem_of_mem hg hp n) x hx
    have hz := (homogeneousComponent_isHomogeneous n p).eval_smul (0 : K) x.val
    simpa only [zero_smul, hv, mul_zero] using hz
  · intro sub
    obtain ⟨i,hi,_⟩ := x.property
    have hz := cone_vanish (sub (show (X i : MvPolynomial (Fin d) K) ∈
      RingHom.ker (eval (0 : Fin d → K)) by simp [RingHom.mem_ker])) x hx
    rw [eval_X,hi] at hz
    exact one_ne_zero hz

end Q476.Algo

