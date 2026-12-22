import AFTD.Prelude

/-!
# condorcet_opposition_of_fractional_scores

Topic: social_choice   Node: bc75d7cc1ad0

Provenance: helper lemma. OP-4157, IN-2563 local scoring approach, 2026-12-22. A fresh reduction using a uniform truncation radius and a high-girth common predecessor graph. Related lower bounds https://hexagonmath.org/pdf/2611.00898v1 and upper bound https://arxiv.org/abs/2506.22133 .

On finite nonempty voters and candidates, natural score columns with a positive fraction a/b of strict wins against each nonempty committee of up to four yield a strict finite election with opposition at least a/b for all such committees, including the empty one.
-/

open Finset
set_option maxHeartbeats 1800000

theorem condorcet_opposition_of_fractional_scores
    {V C : Type} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
    {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (s : C → V → ℕ)
    (h : ∀ T : Finset C, T.Nonempty → T.card ≤ 4 → ∃ x : C, a * Fintype.card V ≤
      b * (Finset.univ.filter (fun v => ∀ y ∈ T, s y v < s x v)).card) :
    ∃ (n m : ℕ) (P : Fin n → Equiv.Perm (Fin m)), 0 < n ∧
      ∀ S : Finset (Fin m), S.card ≤ 4 → ∃ x, x ∉ S ∧
        a * n ≤ b * (Finset.univ.filter fun v => ∀ b ∈ S, P v x < P v b).card := by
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
    exact Nat.mul_le_mul_right _ hab
  obtain ⟨x,hx⟩ := h (S.image e) (hs.image _) (card_image_le.trans hS)
  letI : DecidablePred (fun u => ∀ y ∈ S.image e, s y u < s x u) := fun _ => Finset.decidableDforallFinset
  have xout : x ∉ S.image e := by
    intro hm
    have emp : (univ.filter fun u => ∀ y ∈ S.image e, s y u < s x u) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun u hu => Nat.lt_irrefl _ ((mem_filter.mp hu).2 x hm)
    rw [emp, card_empty] at hx
    have := Nat.mul_pos ha (Fintype.card_pos (α:=V))
    omega
  refine ⟨e.symm x, fun hh => xout (mem_image.mpr ⟨_,hh,e.apply_symm_apply _⟩), hx.trans ?_⟩
  apply Nat.mul_le_mul_left
  refine card_le_card_of_injOn v.symm ?_ v.symm.injective.injOn
  intro u hu
  refine mem_filter.mpr ⟨mem_univ _,fun y hy => pref _ _ _ ?_⟩
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have z := (@mem_filter V (fun u => ∀ y ∈ S.image e, s y u < s x u) (fun _ => Finset.decidableDforallFinset) univ u).mp hu
  exact z.2 (e y) (mem_image_of_mem _ hy)
