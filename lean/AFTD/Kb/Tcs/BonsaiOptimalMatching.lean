import AFTD.Prelude

/-!
# bonsai_optimal_matching

Topic: combinatorics   Node: 1a4ca47f7408

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Auxiliary step for comparing hook moments by the sizes of omitted descendant subtrees.

For any predicate on permutations and vertices of Fin n and positive integer priorities, a permutation sending r to s can be chosen so that any improvement at a vertex by another such permutation costs a loss at some vertex of at least that priority.
-/

theorem bonsai_optimal_matching {n : ℕ} (r s : Fin n) (w : Fin n → ℕ)
    (hw : ∀ i, 0 < w i) (P : Equiv.Perm (Fin n) → Fin n → Prop) :
    ∃ e : Equiv.Perm (Fin n), e r = s ∧
      ∀ f : Equiv.Perm (Fin n), f r = s → ∀ i, ¬ P e i → P f i →
        ∃ j, w i ≤ w j ∧ P e j ∧ ¬ P f j := by
  classical
  let val (e : Equiv.Perm (Fin n)) (i : Fin n) := if P e i then (n+1)^w i else 0
  let C := Finset.univ.filter (fun e : Equiv.Perm (Fin n) => e r = s)
  have mem (e : Equiv.Perm (Fin n)) : e ∈ C ↔ e r = s := by simp [C]
  obtain ⟨e,he,hm⟩ := Finset.exists_max_image C (fun e => ∑ i, val e i)
    ⟨Equiv.swap r s,(mem _).mpr (Equiv.swap_apply_left _ _)⟩
  refine ⟨e,(mem _).mp he,?_⟩
  intro f hf i hi hfi
  by_contra! h
  have hp (j : Fin n) :
      val e j + (if j = i then (n+1)^w i else 0) ≤ val f j + (n+1)^(w i-1) := by
    by_cases hji : j = i
    · subst j; simp [val,hi,hfi]
    rw [if_neg hji,add_zero]
    by_cases hge : w i ≤ w j
    · by_cases hj : P e j
      · simp [val,hj,h j hge hj]
      · simp [val,hj]
    · refine le_trans ?_ (Nat.le_add_left _ _)
      by_cases hj : P e j
      · rw [show val e j = (n+1)^w j by simp [val,hj]]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      · simp [val,hj]
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun j _ => hp j
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin,smul_eq_mul] at ht
  have hf' := hm f ((mem f).mpr hf)
  have hw' : (n+1)^w i = (n+1)^(w i-1)*(n+1) := by
    rw [← pow_succ, Nat.sub_add_cancel (hw i)]
  have hlt : n*(n+1)^(w i-1) < (n+1)^w i := by
    rw [hw',mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  omega
