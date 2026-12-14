import Q474.Counter.ContactEmbedding
import Q474.Counter.FieldCertificate
import Q474.Geometry.EffectiveGraph
import OAI.NumberTheory.Transcendence.Geo.Point.Section

open AlgebraicGeometry CategoryTheory Q474.Geometry
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Counter
noncomputable section

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K}

def contactPatchSystem (a : K) (n : ℕ) (q : EqProjective) (i : Fin n) :
    List (MvPolynomial (Fin n) K) :=
  (MvPolynomial.X i - 1) :: q.2.map (fun p => p.val a n)

set_option maxHeartbeats 1800000 in
theorem contact_patch_test (e : ProjectiveEmbedding π) (a : K) (q : EqProjective)
    (hq : q.Encodes a e) (i : Fin e.n) :
    ((e.patch i).U : Set X).Nonempty ↔
      (1 : MvPolynomial (Fin e.n) K) ∉ Ideal.span {p | p ∈ contactPatchSystem a e.n q i} := by
  classical
  constructor
  · rintro ⟨w,hw⟩ h
    have hx : X.ptFn.support ∈ (e.patch i).U := by
      rw [X.support_ptFn]
      exact (genericPoint_specializes w).mem_open (e.patch i).U.isOpen hw
    let u : Fin e.n → X.Fn := (e.patch i).ev X.ptFn
    have hr : e.Rep X.ptFn u ∧ u i = 1 := ProjectiveEmbedding.patch_iff.mp ⟨hx,rfl⟩
    have hz := (hq.2.sol_iff (π.pt X.ptFn) u ⟨i,by rw [hr.2]; exact one_ne_zero⟩).mpr
      ⟨X.ptFn,rfl,hr.1⟩
    let φ := MvPolynomial.eval₂Hom (π.pt X.ptFn).toRingHom u
    have hle : Ideal.span {p | p ∈ contactPatchSystem a e.n q i} ≤ RingHom.ker φ := by
      apply Ideal.span_le.mpr
      intro p hp
      apply RingHom.mem_ker.mpr
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [map_sub,map_one]
        exact sub_eq_zero.mpr (by unfold φ; rw [MvPolynomial.eval₂Hom_X',hr.2])
      · exact hz _ hp
    exact one_ne_zero ((map_one φ).symm.trans (RingHom.mem_ker.mp (hle h)))
  · intro hn
    by_contra hempty
    let ps := contactPatchSystem a e.n q i
    obtain ⟨d,c,he⟩ := poly_identity_of_fields ps.get 1 (by
      intro F _ r u h
      have hz : ∀ p ∈ ps, MvPolynomial.eval₂ r u p = 0 := by
        intro p hp
        obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
        exact h j
      have hi : u i = 1 := by
        have h' := hz _ (List.mem_cons_self ..)
        simpa only [MvPolynomial.eval₂_sub,MvPolynomial.eval₂_X,MvPolynomial.eval₂_one,
          sub_eq_zero] using h'
      obtain ⟨x,_,hx⟩ := (hq.2.sol_iff (Sp.pt r) u ⟨i,by rw [hi]; exact one_ne_zero⟩).mp
        (by rw [Sp.toRingHom_pt]; exact fun p hp => hz p (List.mem_cons_of_mem _ hp))
      exact (hempty ⟨x.support,(ProjectiveEmbedding.patch_iff.mpr ⟨hx,hi⟩).1⟩).elim)
    apply hn
    rw [one_pow] at he
    rw [← he]
    exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (ps.get_mem j)))

set_option maxHeartbeats 1800000 in
theorem effective_contact_patch :
    Can (EFIELD F, ALL (Y : Scheme.{0}) [IsIntegral Y] (f : Y ⟶ Sp F)
      (e : ProjectiveEmbedding f), getE e.n ⟶ₑ INPUT (a : F) (q : EqProjective),
      ALL (_ : q.Encodes a e), FIND i : Fin e.n, ((e.patch i).U : Set Y).Nonempty) := by
  eff_intro' F Y f e a q hq
  eff_search
  · obtain ⟨p,hp,hx⟩ := e.patches_cover (genericPoint Y)
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hp
    exact ⟨i,_,hx⟩
  · eff
  · eff_intro i
    rw [contact_patch_test e a q hq i]
    eff_apply can_semi_of_decide
    unfold contactPatchSystem
    eff [Relations.mem_mvPoly,effective_graph_polynomial]

end
end Q474.Counter
