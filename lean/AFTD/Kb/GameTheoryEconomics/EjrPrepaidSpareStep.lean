import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSpareGlue
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_prepaid_spare_step

Topic: social_choice   Node: dc5a1b6e7177

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. A sufficient condition for ejr_prepaid_schemes_exist based on a choice between extra revenue and saturating seeds in a disjoint family. Motivation from the balanced grid and experiments 94942 and 94948.

An affordable demand H meets the prepaid test together with its disjoint remainder if its full cost overrun is at most w, every demand has seed weight at least w, and the remainder either pays w extra or leaves less than w seed weight unsatisfied with a subsidy of (t−1)/t quota.
-/

open EJRStrip EJRFork EJRThree EJRPrepaid Finset

theorem ejr_prepaid_spare_step {n a t w : ℕ} {S D H : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (ht : 4 ≤ t)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) (b : H ∈ F)
    (fresh : n ≤ (H \ D).card*a)
    (pos : 0 < w) (cap : ∀ G ∈ F, w ≤ (G ∩ D).card*a)
    (gap : (t+1)*n + (D ∩ H).card*a ≤ t*H.card*a + w)
    (restOk : choice (S \ H) (D \ H) (avoid F H) a t w) : possible S D F a t := by
  have hs := (h H b).1
  have e : rest H (D ∩ H) {H} = ∅ := by ext i; simp [rest]
  have aff : afford H (D ∩ H) a {H} := by
    rw [afford,e,card_empty,zero_mul,add_zero,card_singleton,one_mul]
    exact fresh.trans (Nat.mul_le_mul_right _
      (card_le_card (sdiff_subset_sdiff Subset.rfl inter_subset_left)))
  rcases restOk with paid|saturated
  · refine ejr_prepaid_spare_glue ht hs (singleton_subset_iff.mpr b) (block_in b (t+1))
      (by simp [block,EJRThree.mem]) aff ?_ (fun _ => t+1) ?_ ?_ paid
    · intro G g z
      obtain ⟨i,x,y⟩ := not_disjoint_iff.mp z
      exact Or.inl ⟨i,x,by rw [hits D _ y]; omega⟩
    · intro i u
      rw [e,hits D _ u]
      simp only [jr,notMem_empty,if_false]
      omega
    rw [sum_const,smul_eq_mul,block,long,List.length_singleton]
    linarith only [Nat.mul_le_mul_left t gap]
  · refine ejr_prepaid_spare_glue ht hs (singleton_subset_iff.mpr b) (block_in b (t-1))
      (by simp [block,EJRThree.mem,show 0<t-1 by omega]) aff ?_
      (fun i => t+jr (D ∩ H) i) ?_ ?_ saturated
    · intro G g _
      by_cases sep : Disjoint G (D ∩ H)
      · exact Or.inr ⟨pos,cap G g,sep⟩
      obtain ⟨i,x,y⟩ := not_disjoint_iff.mp sep
      obtain ⟨d,u⟩ := mem_inter.mp y
      refine Or.inl ⟨i,x,?_⟩
      rw [hits D _ u,bonus,if_pos d]
      omega
    · intro i u
      rw [e,hits D _ u]
      by_cases d : i ∈ D <;> simp [jr,bonus,d,u] <;> omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,sumJ (show D ∩ H ⊆ H from inter_subset_right),
      block,long,List.length_singleton]
    have sc := (h H b).2
    have ct := congrArg (fun z : ℕ => z*t*H.card*a) (show t-1+1=t by omega)
    linarith only [Nat.mul_le_mul_left (t-1) sc,ct]
