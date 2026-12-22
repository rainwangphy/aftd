import AFTD.Prelude

/-!
# condorcet_opposition_of_joint_scores

Topic: social_choice   Node: 5467d8151043

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

If a nonempty finite family of natural score columns on a finite nonempty electorate beats each nonempty committee of at most four on at least 5/12 of the voters, a finite strict election has opposition at least 5/12 for every committee of at most four, including empty.
-/

open Finset
set_option maxHeartbeats 1800000

theorem condorcet_opposition_of_joint_scores
    {V C : Type} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
    (s : C → V → ℕ)
    (h : ∀ T : Finset C, T.Nonempty → T.card ≤ 4 → ∃ x : C, 5 * Fintype.card V ≤
      12 * (Finset.univ.filter (fun v => ∀ y ∈ T, s y v < s x v)).card) :
    ∃ (n m : ℕ) (P : Fin n → Equiv.Perm (Fin m)), 0 < n ∧
      ∀ S : Finset (Fin m), S.card ≤ 4 → ∃ a, a ∉ S ∧
        5 * n ≤ 12 * (Finset.univ.filter fun v => ∀ b ∈ S, P v a < P v b).card := by
  classical
  let e := (Fintype.equivFin C).symm
  let v := (Fintype.equivFin V).symm
  let f (i : Fin (Fintype.card V)) (x : Fin (Fintype.card C)) := -(s (e x) (v i) : ℤ)
  let P (i : Fin (Fintype.card V)) := (Tuple.sort (f i))⁻¹
  have pref (i x y) (lt : s (e y) (v i) < s (e x) (v i)) : P i x < P i y := by
    by_contra hle
    have a := Tuple.monotone_sort (f i) (not_lt.mp hle)
    change f i ((Tuple.sort (f i)) ((Tuple.sort (f i)).symm y)) ≤
      f i ((Tuple.sort (f i)) ((Tuple.sort (f i)).symm x)) at a
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at a
    unfold f at a
    omega
  refine ⟨_,_,P,Fintype.card_pos,?_⟩
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl|hs
  · refine ⟨⟨0,Fintype.card_pos⟩,by simp,?_⟩
    simp
    omega
  obtain ⟨x,hx⟩ := h (S.image e) (hs.image _) (card_image_le.trans hS)
  letI : DecidablePred (fun u => ∀ y ∈ S.image e, s y u < s x u) := fun _ => Finset.decidableDforallFinset
  have xout : x ∉ S.image e := by
    intro hm
    have emp : (univ.filter fun u => ∀ y ∈ S.image e, s y u < s x u) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun u hu => Nat.lt_irrefl _ ((mem_filter.mp hu).2 x hm)
    rw [emp, card_empty] at hx
    have := Fintype.card_pos (α:=V)
    omega
  refine ⟨e.symm x, fun hh => xout (mem_image.mpr ⟨_,hh,e.apply_symm_apply _⟩), hx.trans ?_⟩
  apply Nat.mul_le_mul_left
  refine card_le_card_of_injOn v.symm ?_ v.symm.injective.injOn
  intro u hu
  refine mem_filter.mpr ⟨mem_univ _,fun y hy => pref _ _ _ ?_⟩
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have z := (@mem_filter V (fun u => ∀ y ∈ S.image e, s y u < s x u) (fun _ => Finset.decidableDforallFinset) univ u).mp hu
  exact z.2 (e y) (mem_image_of_mem _ hy)
