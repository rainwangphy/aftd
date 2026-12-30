import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBoostAfford
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidGainTwo
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_prepaid_gain_double

Topic: social_choice   Node: 361679895e3c

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Constructing a zero-price solution to the prepaid high-demand test using seed surplus.

Suppose K is promotable and another claim avoids the seeds of K with fresh intersection at most 2/t of the fresh part of K. If these two sets of seeds together meet every demand, there is a zero-price completion retaining at least the seed count of K as surplus.
-/

open Finset EJRThree EJRPrepaid EJRBoost

theorem ejr_prepaid_gain_double {n a t : ℕ} {S D K G : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (ht : 4 ≤ t) (ds : D ⊆ S)
    (h : ∀ H ∈ F, H ⊆ S ∧ (t+1)*n ≤ H.card*(t*a))
    (b : K ∈ F) (hw : n ≤ a*(K \ D).card) (g : G ∈ F)
    (sep : Disjoint G (K ∩ D)) (ho : t*(G ∩ (K \ D)).card ≤ 2*(K \ D).card)
    (cover : ∀ H ∈ F, ¬ Disjoint H (K ∩ D) ∨ ¬ Disjoint H (G ∩ D)) :
    EJRBoost.surplus S D F a t (K ∩ D).card := by
  let L := copies [K, G] (t-1)
  have pt : 0 < t-1 := by omega
  have hits (i : Fin n) :
      initial D L i = bonus D i + (t-1)*(jr K i + jr G i) := by
    unfold initial L
    rw [often]
    by_cases ki : i ∈ K <;> by_cases gi : i ∈ G <;> simp [deg, jr, ki, gi]
  have witness (i : Fin n) (di : i ∈ D) (hit : i ∈ K ∨ i ∈ G) :
      t+1 ≤ initial D L i := by
    have one : 1 ≤ jr K i + jr G i := by
      rcases hit with hi | hi
      · rw [jr, if_pos hi]
        omega
      · unfold jr
        rw [if_pos hi]
        omega
    rw [hits, bonus, if_pos di]
    have many := Nat.mul_le_mul_left (t-1) one
    rw [mul_one] at many
    omega
  refine ⟨{K}, L, singleton_subset_iff.mpr b, ejr_boost_afford (h K b).1 hw,
    ?_, ?_, ?_, ?_⟩
  · intro H hH
    have m := ((EJRThree.mem [K, G] (t-1) H).mp hH).2
    rcases List.mem_cons.mp m with he | he
    · exact he.symm ▸ b
    · exact (List.mem_singleton.mp he).symm ▸ g
  · intro H hH
    rw [mem_singleton.mp hH]
    exact (EJRThree.mem [K, G] (t-1) K).mpr ⟨pt, by simp⟩
  · intro H hH
    rcases cover H hH with hk | hg
    · obtain ⟨i, hi, hd⟩ := Finset.not_disjoint_iff.mp hk
      obtain ⟨ik, id⟩ := mem_inter.mp hd
      exact ⟨i, hi, witness i id (.inl ik)⟩
    · obtain ⟨i, hi, hd⟩ := Finset.not_disjoint_iff.mp hg
      obtain ⟨ig, id⟩ := mem_inter.mp hd
      exact ⟨i, hi, witness i id (.inr ig)⟩
  have localPay (i : Fin n) (_ : i ∈ S) :
      (t-1)*(jr K i + jr G i) ≤
        net D {K} L t i + (t-2)*jr (G ∩ (K \ D)) i := by
    have clean : i ∈ G → i ∈ K → i ∉ D :=
      fun ig ik id => Finset.disjoint_left.mp sep ig (mem_inter.mpr ⟨ik, id⟩)
    rw [net, hits]
    by_cases ik : i ∈ K <;> by_cases ig : i ∈ G <;> by_cases id : i ∈ D <;>
      simp [jr, bonus, rest, ik, ig, id] at clean ⊢ <;> omega
  have os : G ∩ (K \ D) ⊆ S := inter_subset_left.trans (h G g).1
  have revenue := Finset.sum_le_sum localPay
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    sumJ (h K b).1, sumJ (h G g).1, sumJ os] at revenue
  have hk : (t+1)*n ≤ t*a*((K \ D).card + (K ∩ D).card) := by
    rw [card_sdiff_add_card_inter, mul_comm (t*a)]
    exact (h K b).2
  have hg : (t+1)*n ≤ t*a*G.card := by
    rw [mul_comm (t*a)]
    exact (h G g).2
  have gain := ejr_prepaid_gain_two ht hk hw hg ho
  rw [card_sdiff_add_card_inter] at gain
  have total := gain.trans (Nat.mul_le_mul_left a revenue)
  have len : L.length = 2*(t-1) := by
    simp [L, EJRThree.long, mul_comm]
  rw [len]
  linarith only [total]
