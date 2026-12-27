import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_pav_satisfies_ejr

Topic: social_choice   Node: 664d1969b5ca

Provenance: formalization of a published result. Source: arXiv:1407.8269, Theorem 10. The harmonic sum is the proportional approval voting score. Used for OP-22.

For any approval profile A on a positive number of voters and finitely many candidates, if a committee W has score at least as large as that of every committee of the same cardinality, where the score is the sum over voters of the harmonic number of the number of winners approved by that voter, then W satisfies EJR at its own size.
-/

namespace EJRHarm
open Finset
variable {n m : ℕ} (A : Fin n → Finset (Fin m))

def score (W : Finset (Fin m)) : ℚ := ∑ i, harmonic (A i ∩ W).card

def loss (U : Finset (Fin m)) (c : Fin m) := score A U - score A (U.erase c)

theorem removed (u : ℕ) (hu : 0 < u) :
    harmonic u - harmonic (u-1) = 1 / (u : ℚ) := by
  cases u with
  | zero => omega
  | succ a => rw [Nat.succ_sub_one,harmonic_succ,one_div]; ring

theorem sum_loss (U T : Finset (Fin m)) (sub : T ⊆ U) :
    ∑ c ∈ T, loss A U c = ∑ i, ((A i ∩ T).card : ℚ) / ((A i ∩ U).card : ℚ) := by
  simp only [loss,score,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ c ∈ T, if c ∈ A i then 1 / ((A i ∩ U).card : ℚ) else 0 := by
      apply sum_congr rfl
      intro c hc
      rw [inter_erase]
      split
      · rename_i ha
        have hmem := mem_inter.mpr ⟨ha,sub hc⟩
        rw [card_erase_of_mem hmem,removed _ (card_pos.mpr ⟨c,hmem⟩)]
      · rename_i ha
        have hmem : c ∉ A i ∩ U := fun h => ha (mem_inter.mp h).1
        rw [erase_eq_of_notMem hmem,sub_self]
    _ = _ := by
      have eq : (T.filter fun c => c ∈ A i) = A i ∩ T := by ext; simp [and_comm]
      rw [← sum_filter,eq,sum_const,nsmul_eq_mul]
      ring

theorem all_loss (U : Finset (Fin m)) : ∑ c ∈ U, loss A U c ≤ (n : ℚ) := by
  rw [sum_loss A U U Subset.rfl]
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℚ) := by
      apply sum_le_sum
      intro i _
      by_cases z : (A i ∩ U).card = 0
      · simp [z]
      rw [div_self (by exact_mod_cast z : ((A i ∩ U).card : ℚ) ≠ 0)]
    _ = _ := by simp

theorem trim (U : Finset (Fin m)) (pos : 0 < U.card) :
    ∃ B : Finset (Fin m), B.card = U.card-1 ∧ score A U ≤ score A B + (n : ℚ)/U.card := by
  have bd : ∑ c ∈ U, loss A U c ≤ ∑ _ ∈ U, (n : ℚ)/U.card := by
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (U.card : ℚ) ≠ 0)]
    exact all_loss A U
  obtain ⟨c,hc,le⟩ := exists_le_of_sum_le (card_pos.mp pos) bd
  exact ⟨U.erase c,card_erase_of_mem hc,by unfold loss at le; linarith⟩

theorem next_bound {W : Finset (Fin m)}
    (opt : ∀ U : Finset (Fin m), U.card = W.card → score A U ≤ score A W)
    (V : Finset (Fin m)) (sz : V.card = W.card + 1) :
    score A V ≤ score A W + (n : ℚ)/(W.card+1) := by
  obtain ⟨U,su,h⟩ := trim A V (by omega)
  rw [sz,Nat.cast_add,Nat.cast_one] at h
  exact h.trans (add_le_add_left (opt U (by omega)) _)

theorem breach {k : ℕ} {W : Finset (Fin m)} (hn : 0 < n)
    {r : ℕ} (hr : 1 ≤ r) (G : Finset (Fin n)) (g : is_ejr_cohesive_group A k r G)
    (bad : ∀ i ∈ G, (A i ∩ W).card < r) :
    ∃ c ∉ W, score A W + (n : ℚ)/k ≤ score A (insert c W) := by
  have p := lt_of_lt_of_le (Nat.mul_pos hr hn) g.1
  have pk : 0 < k := Nat.pos_of_mul_pos_left p
  have pg : 0 < G.card := Nat.pos_of_mul_pos_right p
  obtain ⟨v,hv⟩ := card_pos.mp pg
  obtain ⟨c,hc,miss⟩ : ∃ c ∈ (univ.filter fun c => ∀ i ∈ G, c ∈ A i), c ∉ W := by
    apply not_subset.mp
    intro sub
    exact (bad v hv).not_ge (g.2.trans (card_le_card (subset_inter
      (fun x hx => (mem_filter.mp hx).2 v hv) sub)))
  have all := (mem_filter.mp hc).2
  let V := insert c W
  have id : score A V - score A W = ∑ i, ((A i ∩ {c}).card : ℚ) / ((A i ∩ V).card : ℚ) := by
    rw [← sum_loss A V {c} (singleton_subset_iff.mpr (mem_insert_self ..)),sum_singleton,loss]
    rw [show V.erase c = W from erase_insert miss]
  refine ⟨c,miss,?_⟩
  change score A W + _ ≤ score A V
  have h : (n : ℚ)/k ≤ score A V - score A W := by
    rw [id]
    calc
      _ ≤ (G.card : ℚ)/r := by
        apply (div_le_div_iff₀ (by positivity : 0 < (k : ℚ)) (by positivity : 0 < (r : ℚ))).mpr
        exact_mod_cast (show n*r ≤ G.card*k by rw [mul_comm n]; exact g.1)
      _ = ∑ _ ∈ G, (1 : ℚ)/r := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ G, ((A i ∩ {c}).card : ℚ)/((A i ∩ V).card : ℚ) := by
        apply sum_le_sum
        intro i hi
        have ca := all i hi
        have sub := singleton_subset_iff.mpr ca
        rw [inter_eq_right.mpr sub,card_singleton,Nat.cast_one]
        have e : A i ∩ V = insert c (A i ∩ W) := by
          ext x
          simp only [V,mem_inter,mem_insert]
          grind
        rw [e,card_insert_of_notMem (fun hx => miss (mem_inter.mp hx).2)]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast bad i hi)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  linarith

end EJRHarm

open EJRHarm

theorem ejr_pav_satisfies_ejr {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (W : Finset (Fin m)) (opt : ∀ U : Finset (Fin m), U.card = W.card →
      (∑ i, harmonic (A i ∩ U).card) ≤ ∑ i, harmonic (A i ∩ W).card) :
    is_ejr_committee A W.card W := by
  refine ⟨rfl,?_⟩
  intro r hr G g
  by_contra! bad
  obtain ⟨c,hc,le⟩ := breach A hn hr G g bad
  have pos : 0 < W.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.mul_pos hr hn) g.1)
  have strict : (n : ℚ)/(W.card+1) < (n : ℚ)/W.card :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  have bd := next_bound A (W := W) opt (insert c W) (Finset.card_insert_of_notMem hc)
  linarith
