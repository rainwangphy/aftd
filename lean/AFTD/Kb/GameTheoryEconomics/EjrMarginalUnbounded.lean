import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrNoConstantAverageLoss
import AFTD.Kb.GameTheoryEconomics.EjrPavSatisfiesEjr
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_marginal_unbounded

Topic: social_choice   Node: 848b2d6711ce

Provenance: helper lemma. IN-3681, OP-22. Use the average representation obstruction ejr_no_constant_average_loss and the PAV loss identities from ejr_pav_satisfies_ejr. Compare arXiv:1810.08799 on proportionality degree and arXiv:2504.15157 on reconfiguration at one fixed size. This concerns distances at some prefix of every ranking.

For each natural c there is a positive-voter profile with a size K not exceeding the candidate count such that every ranking has some prefix W of size k with c < k ≤ K and either k = K or W violates EJR at k, with the following property. Every set V with at most c elements outside W admits an outside candidate increasing its harmonic score by strictly more than n/(k−c).
-/

namespace EJRGain
open Finset EJRHarm
variable {n m k : ℕ}

lemma weak {A : Fin n → Finset (Fin m)} {W V : Finset (Fin m)} {G : Finset (Fin n)} {l c : ℕ}
    (low : (∑ i ∈ G, (A i ∩ W).card) + (2*c+1)*G.card < l*G.card)
    (close : (V \ W).card ≤ c) :
    (∑ i ∈ G, ((A i ∩ V).card+1)) + c*G.card < l*G.card := by
  have each (i : Fin n) : (A i ∩ V).card+1 ≤ (A i ∩ W).card+(c+1) := by
    have sub : A i ∩ V ⊆ (A i ∩ W) ∪ (V \ W) := by
      intro x hx
      simp only [mem_inter,mem_union,mem_sdiff] at hx ⊢
      tauto
    have h := (card_le_card sub).trans (card_union_le _ _)
    omega
  have h := sum_le_sum (s:=G) (fun i _ => each i)
  rw [sum_add_distrib (f:=fun i => (A i ∩ W).card),sum_const,smul_eq_mul] at h
  apply lt_of_le_of_lt _ low
  rw [show (2*c+1)*G.card = G.card*(c+1)+c*G.card by ring,← add_assoc]
  exact Nat.add_le_add_right h _

lemma reciprocal {G : Finset (Fin n)} (u : Fin n → ℕ) (p : ∀ i, 0 < u i) {d : ℕ}
    (low : (∑ i ∈ G, u i) < d*G.card) :
    (G.card : ℚ)/d < ∑ i ∈ G, (1:ℚ)/(u i) := by
  have pd := Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt low)
  have pos : (0:ℚ) < d := by exact_mod_cast pd
  have step (i : Fin n) : 2*(d:ℚ) - u i ≤ d^2*((1:ℚ)/(u i)) := by
    have pu : (0:ℚ) < u i := by exact_mod_cast p i
    rw [← mul_div_assoc,mul_one,le_div_iff₀ pu]
    nlinarith only [sq_nonneg ((d:ℚ)-u i)]
  have bound := sum_le_sum (s:=G) (fun i _ => step i)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at bound
  have lt : (∑ i ∈ G, (u i:ℚ)) < d*(G.card:ℚ) := by exact_mod_cast low
  apply (div_lt_iff₀ pos).mpr
  apply lt_of_mul_lt_mul_left _ pos.le
  linarith

lemma boost (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    {l c : ℕ} {G : Finset (Fin n)} (co : is_ejr_cohesive_group A k l G)
    (V : Finset (Fin m))
    (low : (∑ i ∈ G, ((A i ∩ V).card+1)) + c*G.card < l*G.card) :
    c < k ∧ ∃ a ∉ V, score A V + (n:ℚ)/((k-c:ℕ):ℚ) < score A (insert a V) := by
  have cl : c < l := lt_of_mul_lt_mul_right ((Nat.le_add_left _ _).trans_lt low) (Nat.zero_le _)
  have gn := card_le_univ G
  rw [Fintype.card_fin] at gn
  have lk : l ≤ k := le_of_mul_le_mul_right
    (co.1.trans ((Nat.mul_le_mul_right k gn).trans_eq (mul_comm n k))) hn
  have ck := cl.trans_le lk
  refine ⟨ck,?_⟩
  let F := univ.filter fun a => ∀ i ∈ G, a ∈ A i
  obtain ⟨a,ha,out⟩ : ∃ a ∈ F, a ∉ V := by
    apply not_subset.mp
    intro sub
    have ge (i : Fin n) (hi : i ∈ G) : l ≤ (A i ∩ V).card+1 :=
      Nat.le_succ_of_le (co.2.trans
        (card_le_card (subset_inter (fun _ h => (mem_filter.mp h).2 i hi) sub)))
    have h := sum_le_sum ge
    rw [sum_const,smul_eq_mul,mul_comm] at h
    omega
  have positive : (∑ i ∈ G, ((A i ∩ V).card+1)) < (l-c)*G.card := by
    rw [Nat.sub_mul]
    omega
  have mass : n*(l-c) ≤ G.card*(k-c) := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_comm n l]
    have a := Nat.mul_le_mul_right c gn
    have b := co.1
    omega
  have frac : (n:ℚ)/((k-c:ℕ):ℚ) ≤ (G.card:ℚ)/((l-c:ℕ):ℚ) := by
    have pc : (0:ℚ) < ((l-c:ℕ):ℚ) := by exact_mod_cast Nat.sub_pos_of_lt cl
    have pk : (0:ℚ) < ((k-c:ℕ):ℚ) := by exact_mod_cast Nat.sub_pos_of_lt ck
    exact (div_le_div_iff₀ pk pc).mpr (by exact_mod_cast mass)
  let U := insert a V
  refine ⟨a,out,?_⟩
  have id : score A U - score A V = ∑ i, ((A i ∩ {a}).card:ℚ)/((A i ∩ U).card:ℚ) := by
    rw [← sum_loss A U {a} (singleton_subset_iff.mpr (mem_insert_self ..)),sum_singleton,loss]
    rw [show U.erase a = V from erase_insert out]
  have gain : (n:ℚ)/((k-c:ℕ):ℚ) < score A U - score A V := by
    rw [id]
    apply (frac.trans_lt (reciprocal (fun i => (A i ∩ V).card+1) (by intro i; omega) positive)).trans_le
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ G) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro i gi
    have app := (mem_filter.mp ha).2 i gi
    have eq : A i ∩ U = insert a (A i ∩ V) := by ext x; simp [U]; grind
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr app),card_singleton,Nat.cast_one,eq,
      card_insert_of_notMem (fun h => out (mem_inter.mp h).2)]
  change score A V + _ < score A U
  linarith

end EJRGain

open Finset EJRHarm EJRGain

theorem ejr_marginal_unbounded (c : ℕ) :
    ∃ (n m K : ℕ) (A : Fin n → Finset (Fin m)), 0 < n ∧ K ≤ m ∧
    ∀ σ : Equiv.Perm (Fin m), ∃ k ≤ K,
      let W := univ.filter fun a => (σ a).val < k
      c < k ∧ (k = K ∨ ¬ is_ejr_committee A k W) ∧
      ∀ V : Finset (Fin m), (V \ W).card ≤ c →
        ∃ a ∉ V, score A V + (n:ℚ)/((k-c:ℕ):ℚ) < score A (insert a V) := by
  obtain ⟨n,m,K,A,hn,km,bad⟩ := ejr_no_constant_average_loss (2*c+1)
  refine ⟨n,m,K,A,hn,km,?_⟩
  intro σ
  obtain ⟨k,hk,l,pl,G,co,low,step⟩ := bad σ
  let W := univ.filter fun a => (σ a).val < k
  have all (V : Finset (Fin m)) (close : (V \ W).card ≤ c) :=
    boost A hn co V (weak low close)
  refine ⟨k,hk,(all W (by simp)).1,?_,fun V close => (all V close).2⟩
  rcases step with h|h
  · exact Or.inl h
  right
  intro ok
  obtain ⟨i,gi,w⟩ := ok.2 _ pl _ co
  have t := h i gi
  omega
