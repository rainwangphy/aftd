import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteDenseEndpointExtractLayer
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting

/-!
# finite_dense_endpoints_split_one_vacancy_pair

Topic: graphs   Node: bf735e76ca31

Provenance: helper lemma. Independent routing argument for Conjecture 4.5 of arXiv:2611.06275, OP-1169.

With at least two vacancies and at least two more places per site than vacancies, the labels split into a capacity-two one-vacancy group and a group whose source and target loads are at most s−2.
-/

open Finset TokenCycleBalanced

theorem finite_dense_endpoints_split_one_vacancy_pair (n k s h : ℕ) [NeZero n] (hh : 1<h) (hs : h+1<s)
    (x y : C n k s) (tot : k+h=n*s) :
    ∃ F : Finset (Fin k), F.card+1=n*2 ∧
      (∀ v,pop F x.val v ≤ 2 ∧ pop (univ \ F) x.val v ≤ s-2) ∧
      (∀ v,pop F y.val v ≤ 2 ∧ pop (univ \ F) y.val v ≤ s-2) := by
  classical
  obtain ⟨U,_,uc,ux,uy⟩ := finite_dense_endpoint_extract_layer n k s h (by omega) (by omega)
    univ x.val y.val (by simpa using tot) (fun v => x.property v) (fun v => y.property v) false
  simp only [Bool.false_eq_true,if_false,Nat.add_zero] at uc
  let R := univ \ U
  have size : R.card+U.card=k := by simpa [R] using card_sdiff_add_card_eq_card (subset_univ U)
  have eq : R.card+h=n*(s-1) := by rw [Nat.mul_sub,Nat.mul_one]; omega
  obtain ⟨V,sub,vc,vx,vy⟩ := finite_dense_endpoint_extract_layer n k (s-1) h (by omega) (by omega) R x.val y.val eq
    (fun v => by have := (ux v).2; change pop R x.val v+1 ≤ s at this; omega)
    (fun v => by have := (uy v).2; change pop R y.val v+1 ≤ s at this; omega) true
  simp only [if_true] at vc
  have dis : Disjoint U V := disjoint_left.mpr (fun i iu iv => (mem_sdiff.mp (sub iv)).2 iu)
  have comp : univ \ (U∪V)=R \ V := by ext i; simp [R]
  have bnd (p : Fin k→Fin n) (hu : ∀v,pop U p v ≤ 1 ∧ pop (univ \ U) p v+1 ≤ s)
      (hv : ∀v,pop V p v ≤ 1 ∧ pop (R \ V) p v+1 ≤ s-1) (v : Fin n) :
      pop (U∪V) p v ≤ 2 ∧ pop (univ \ (U∪V)) p v ≤ s-2 := by
    have z : pop (U∪V) p v=pop U p v+pop V p v := by
      simp only [pop,filter_union]; exact card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))
    have a := hu v; have b := hv v; rw [z,comp]; omega
  exact ⟨U∪V,by rw [card_union_of_disjoint dis]; omega,bnd _ ux vx,bnd _ uy vy⟩
