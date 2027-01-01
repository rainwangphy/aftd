import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitBallotDecomposeRankCounts
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# unit_rank_color_pairs

Topic: social_choice   Node: 917e010257df

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Two-slot analogue of unit_rank_color_triples.

In a table of n pairs of natural numbers, suppose summing any integer-valued function over all entries gives twice its sum over ranks zero through n−1. There are permutations of the two slots within each row making both columns permutations of the ranks.
-/

theorem unit_rank_color_pairs (n : ℕ) (T : Fin n → Fin 2 → ℕ)
    (ht : ∀ f : ℕ → ℤ, (∑ i, ∑ v, f (T i v)) = 2 * ∑ r : Fin n, f r.val) :
    ∃ (C : Fin n → Equiv.Perm (Fin 2)) (P : Fin 2 → Equiv.Perm (Fin n)),
      ∀ i v, T i (C i v) = (P v i).val := by
  classical
  have bound (i v) : T i v < n := by
    by_contra! h
    let f (r : ℕ) : ℤ := if r = T i v then 1 else 0
    have z : ∀ r : Fin n, f r.val = 0 := fun r => if_neg (by omega)
    have nn (j w) : 0 ≤ f (T j w) := by unfold f; split <;> omega
    have one : f (T i v) ≤ ∑ j, ∑ w, f (T j w) :=
      (Finset.single_le_sum (s:=Finset.univ) (f:=fun w => f (T i w))
        (fun w _ => nn i w) (Finset.mem_univ v)).trans
      (Finset.single_le_sum (f:=fun j => ∑ w, f (T j w))
        (fun j _ => Finset.sum_nonneg (fun w _ => nn j w)) (Finset.mem_univ i))
    rw [ht] at one
    simp only [z,Finset.sum_const_zero,mul_zero] at one
    simp [f] at one
  let G (i v) : Fin n := ⟨T i v,bound i v⟩
  let A (i j : Fin n) := ∑ v, if G i v = j then 1 else 0
  have row (i) : ∑ j, A i j = 2 := by
    unfold A
    rw [Finset.sum_comm]
    simp
  have col (j) : ∑ i, A i j = 2 := by
    have e := ht (fun r => if r = j.val then 1 else 0)
    have d (r : Fin n) : r.val = j.val ↔ r = j := Fin.val_inj
    have t (i v) : T i v = j.val ↔ G i v = j := d (G i v)
    simp only [t,d,Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_one] at e
    unfold A
    exact_mod_cast e
  obtain ⟨P,hP⟩ := unit_ballot_decompose_rank_counts n 2 A row col
  have each (i) : ∃ C : Equiv.Perm (Fin 2), ∀ v, T i (C v) = (P v i).val := by
    have eq (j) : Fintype.card {v // P v i = j} = Fintype.card {w // G i w = j} := by
      rw [Fintype.card_subtype,Fintype.card_subtype,Finset.card_filter,Finset.card_filter]
      exact hP i j
    let e j := Fintype.equivOfCardEq (eq j)
    exact ⟨Equiv.ofFiberEquiv e,fun v => congrArg Fin.val (Equiv.ofFiberEquiv_map e v)⟩
  choose C hC using each
  exact ⟨C,P,hC⟩
