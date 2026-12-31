import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrMarginalUnbounded
import AFTD.Kb.GameTheoryEconomics.EjrPavSatisfiesEjr
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_far_from_swap_optimal

Topic: social_choice   Node: c9a16f1c3864

Provenance: original. Related work: IN-3681, OP-22. Use the average representation obstruction ejr_no_constant_average_loss and the PAV loss identities from ejr_pav_satisfies_ejr. Compare arXiv:1810.08799 on proportionality degree and arXiv:2504.15157 on reconfiguration at one fixed size. This concerns distances at some prefix of every ranking.

For every natural c there exist a positive voter count n, a candidate count m, a size K at most m, and an approval profile A such that each ranking has some prefix W of size k with c < k ≤ K and either k = K or W violates EJR at k, with the following property. For every size-k set V containing at most c candidates outside W there is a candidate a outside V such that, for every set F of at most c candidates, some d in V outside F can be replaced by a to strictly increase the harmonic score of V. Harmonic score sums the harmonic numbers of the voters’ approval counts among winners.
-/

namespace EJRGain
open Finset EJRHarm
variable {n m k c : ℕ}

lemma exchange (A : Fin n → Finset (Fin m)) {V : Finset (Fin m)}
    (size : V.card = k) (big : c < k) {a : Fin m} (out : a ∉ V)
    (g : score A V + (n:ℚ)/((k-c:ℕ):ℚ) < score A (insert a V))
    (F : Finset (Fin m)) (few : F.card ≤ c) :
    ∃ d ∈ V \ F, score A V < score A (insert a (V.erase d)) := by
  let U := insert a V
  have sub : V \ F ⊆ U := (sdiff_subset).trans (subset_insert _ _)
  have bound : ∑ d ∈ V \ F, loss A U d ≤ (n:ℚ) := by
    rw [sum_loss A U _ sub]
    have h : ∑ i, ((A i ∩ (V \ F)).card:ℚ)/((A i ∩ U).card:ℚ) ≤ ∑ _ : Fin n, (1:ℚ) := by
      apply sum_le_sum
      intro i _
      by_cases z : (A i ∩ U).card = 0
      · simp [z]
      have e : (A i ∩ (V \ F)).card ≤ (A i ∩ U).card := card_le_card (inter_subset_inter_left sub)
      exact (div_le_one (by positivity : (0:ℚ) < (A i ∩ U).card)).mpr (by exact_mod_cast e)
    simpa using h
  have many : k-c ≤ (V \ F).card := by
    have h := card_sdiff_add_card_inter V F
    have t : (V ∩ F).card ≤ F.card := card_le_card inter_subset_right
    omega
  have p : (0:ℚ) < ((k-c:ℕ):ℚ) := by exact_mod_cast Nat.sub_pos_of_lt big
  have comp : ∑ d ∈ V \ F, loss A U d ≤ ∑ _ ∈ V \ F, (n:ℚ)/((k-c:ℕ):ℚ) := by
    apply bound.trans
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ p,mul_comm (n:ℚ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast many) (by positivity)
  obtain ⟨d,df,le⟩ := exists_le_of_sum_le (card_pos.mp (by omega : 0 < (V \ F).card)) comp
  have ne : a ≠ d := by rintro rfl; exact out (mem_sdiff.mp df).1
  refine ⟨d,df,?_⟩
  rw [loss,show U.erase d = insert a (V.erase d) by ext; simp [U]; grind] at le
  change _ < score A U at g
  linarith

end EJRGain

open EJRGain EJRHarm Finset

theorem ejr_far_from_swap_optimal (c : ℕ) :
    ∃ (n m K : ℕ) (A : Fin n → Finset (Fin m)), 0 < n ∧ K ≤ m ∧
    ∀ σ : Equiv.Perm (Fin m), ∃ k ≤ K,
      let W := univ.filter fun a => (σ a).val < k
      c < k ∧ (k = K ∨ ¬ is_ejr_committee A k W) ∧
      ∀ V : Finset (Fin m), V.card = k → (V \ W).card ≤ c →
        ∃ a ∉ V, ∀ F : Finset (Fin m), F.card ≤ c →
          ∃ d ∈ V \ F, score A V < score A (insert a (V.erase d)) := by
  obtain ⟨n,m,K,A,hn,km,bad⟩ := ejr_marginal_unbounded c
  refine ⟨n,m,K,A,hn,km,?_⟩
  intro σ
  obtain ⟨k,le,ck,whereBad,gain⟩ := bad σ
  refine ⟨k,le,ck,whereBad,?_⟩
  intro V size close
  obtain ⟨a,out,g⟩ := gain V close
  exact ⟨a,out,exchange A size ck out g⟩
