import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBoostAfford
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidOfGain
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidEmptyGain
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidGainAppend
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidGainPairwise
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive

/-!
# ejr_prepaid_two_disjoint

Topic: social_choice   Node: 87a1a80eaa7f

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Constructing a zero-price solution to the prepaid high-demand test using seed surplus.

If every demand contains a fresh quota and no three demands are pairwise disjoint, the prepaid test holds at zero prices with arbitrary seed overlaps.
-/

open Finset EJRPrepaid EJRBoost

theorem ejr_prepaid_two_disjoint {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (hn : 0<n) (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (fresh : ∀ G ∈ F, n ≤ a*(G \ D).card)
    (noThree : ∀ G ∈ F, ∀ H ∈ F, ∀ K ∈ F, Disjoint G H → Disjoint G K → ¬Disjoint H K) :
    ∃ P L r, scheme S D F P a t 1 L (fun _ => 0) r := by
  classical
  rcases F.eq_empty_or_nonempty with empty|ne
  · exact ejr_prepaid_of_gain ht ds (ejr_prepaid_empty_gain ht ds empty (Nat.zero_le _))
  obtain ⟨K,b,best⟩ := F.exists_min_image (fun G => (G ∩ D).card) ne
  by_cases hit : ∀ G ∈ F, ¬Disjoint G K
  · exact ejr_prepaid_of_gain ht ds
      (ejr_prepaid_gain_pairwise hn ht ds h b (fresh K b) best hit)
  push_neg at hit
  obtain ⟨G,g,sep⟩ := hit
  let R := F.filter fun H => Disjoint H K
  have sub : R ⊆ F := filter_subset _ _
  have neR : R.Nonempty := ⟨G,mem_filter.mpr ⟨g,sep⟩⟩
  have eq H (m : H ∈ R) : H ∩ (D \ K) = H ∩ D := by
    have d := (mem_filter.mp m).2
    ext i
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun z => ⟨z.1,z.2.1⟩,fun z => ⟨z.1,z.2,disjoint_left.mp d z.1⟩⟩
  obtain ⟨B,c,low⟩ := R.exists_min_image (fun H => (H ∩ (D \ K)).card) neR
  have dp : D \ K ⊆ S \ K := sdiff_subset_sdiff ds Subset.rfl
  have keep : ∀ H ∈ R, H ⊆ S \ K ∧ (t+1)*n ≤ H.card*(t*a) := by
    intro H m
    obtain ⟨u,v⟩ := h H (sub m)
    exact ⟨fun i a => mem_sdiff.mpr ⟨u a,disjoint_left.mp (mem_filter.mp m).2 a⟩,v⟩
  have fb : n ≤ a*(B \ (D \ K)).card :=
    (fresh B (sub c)).trans (Nat.mul_le_mul_left _
      (card_le_card (sdiff_subset_sdiff Subset.rfl sdiff_subset)))
  have both : ∀ H ∈ R, ¬Disjoint H B := fun H m => noThree K b H (sub m) B (sub c)
    (mem_filter.mp m).2.symm (mem_filter.mp c).2.symm
  obtain ⟨P,L,hp,af,ls,u,w,v⟩ := ejr_prepaid_gain_pairwise hn ht dp keep c fb low both
  have pay : surplus (S \ K) (D \ K) R a t ((K ∩ D).card + 0) := by
    refine ⟨P,L,hp,af,ls,u,w,le_trans (Nat.add_le_add_left ?_ _) v⟩
    apply Nat.mul_le_mul_left
    rw [eq B c,add_zero]
    exact best B (sub c)
  exact ejr_prepaid_of_gain ht ds (ejr_prepaid_gain_append ht ds h b (fresh K b) pay)
