import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive

/-!
# ejr_seed_laminar_list

Topic: social_choice   Node: 96339645806d

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. A sufficient condition for ejr_prepaid_schemes_exist based on a choice between extra revenue and saturating seeds in a disjoint family. Motivation from the balanced grid and experiments 94942 and 94948.

For nonempty demands whose fresh traces are pairwise disjoint or nested, there is a list with at most t purchases on fresh voters and t−1 on seeds which leaves every unwitnessed claim full on its entire fresh trace.
-/

namespace EJRSeedLaminar
open Finset EJRPrepaid EJRThree

variable {n t : ℕ} {D G : Finset (Fin n)}
variable {F : Finset (Finset (Fin n))} {L : Blocks n}

def available (D : Finset (Fin n)) (t : ℕ) (L : Blocks n) (G : Finset (Fin n)) : Prop :=
  ∀ i ∈ G, deg L i + jr D i < t

def uniformFresh (D : Finset (Fin n)) (t : ℕ) (L : Blocks n)
    (G : Finset (Fin n)) : Prop :=
  (∀ i ∈ G, initial D L i ≤ t) →
    ∀ i ∈ G \ D, ∀ j ∈ G \ D, deg L i = deg L j

/-- In a demand without a seed witness, one fresh voter with spare capacity
is enough if the fresh voters have equal counts. -/
lemma available_of_fresh (same : uniformFresh D t L G)
    (active : ∀ i ∈ G, initial D L i ≤ t) {i : Fin n}
    (hi : i ∈ G \ D) (room : deg L i < t) : available D t L G := by
  intro j hj
  by_cases jd : j ∈ D
  · have bj := active j hj
    simp only [initial, bonus, jr, if_pos jd] at bj ⊢
    omega
  have eq := same active i hi j (mem_sdiff.mpr ⟨hj, jd⟩)
  simpa only [jr, if_neg jd, add_zero, ← eq] using room

/-- Buying an available demand with largest fresh trace changes every
still active trace either everywhere or nowhere. -/
lemma uniform_after_purchase
    (lam : ∀ A ∈ F, ∀ B ∈ F, ¬Disjoint (A \ D) (B \ D) →
      (A \ D) ⊆ (B \ D) ∨ (B \ D) ⊆ (A \ D))
    (same : ∀ H ∈ F, uniformFresh D t L H)
    (gf : G ∈ F) (buy : available D t L G)
    (largest : ∀ H ∈ F, available D t L H → (H \ D).card ≤ (G \ D).card) :
    ∀ H ∈ F, uniformFresh D t (G :: L) H := by
  intro H hf active i hi j hj
  have prev : ∀ k ∈ H, initial D L k ≤ t := by
    intro k kh
    have after := active k kh
    unfold initial at after ⊢
    rw [more] at after
    omega
  have eq := same H hf prev i hi j hj
  rw [more, more, eq]
  by_cases sep : Disjoint (H \ D) (G \ D)
  · have miss (k) (kh : k ∈ H \ D) : k ∉ G := by
      intro kg
      exact disjoint_left.mp sep kh (mem_sdiff.mpr ⟨kg, (mem_sdiff.mp kh).2⟩)
    rw [if_neg (miss i hi), if_neg (miss j hj)]
  obtain ⟨k, kh, kg⟩ := not_disjoint_iff.mp sep
  have room : deg L k < t := by
    have := buy k (mem_sdiff.mp kg).1
    omega
  have hb := available_of_fresh (same H hf) prev kh room
  have sub : H \ D ⊆ G \ D := by
    rcases lam H hf G gf sep with hg | gh
    · exact hg
    · intro x hx
      rw [eq_of_subset_of_card_le gh (largest H hf hb)]
      exact hx
  rw [if_pos (mem_sdiff.mp (sub hi)).1, if_pos (mem_sdiff.mp (sub hj)).1]

end EJRSeedLaminar

open Finset EJRPrepaid EJRThree EJRSeedLaminar

theorem ejr_seed_laminar_list {n t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (ht : 4 ≤ t)
    (h : ∀ G ∈ F, G ⊆ S ∧ G.Nonempty)
    (lam : ∀ G ∈ F, ∀ H ∈ F, ¬Disjoint (G \ D) (H \ D) →
      (G \ D) ⊆ (H \ D) ∨ (H \ D) ⊆ (G \ D)) :
    ∃ L : Blocks n, inside F L ∧ (∀ i ∈ S, deg L i + jr D i ≤ t) ∧
      ∀ G ∈ F, (∀ i ∈ G, initial D L i ≤ t) → ∀ i ∈ G, i ∉ D → deg L i = t := by
  classical
  let left (L : Blocks n) := ∑ i ∈ S, (t - (deg L i + jr D i))
  have go (k : ℕ) (L : Blocks n) (ins : inside F L)
      (cap : ∀ i ∈ S, deg L i + jr D i ≤ t)
      (same : ∀ G ∈ F, uniformFresh D t L G) (bd : left L ≤ k) :
      ∃ R : Blocks n, inside F R ∧ (∀ i ∈ S, deg R i + jr D i ≤ t) ∧
        ∀ G ∈ F, (∀ i ∈ G, initial D R i ≤ t) → ∀ i ∈ G, i ∉ D → deg R i = t := by
    induction k using Nat.strong_induction_on generalizing L with
    | h k ih =>
      let U := F.filter (available D t L)
      by_cases ne : U.Nonempty
      · obtain ⟨G, gu, top⟩ := U.exists_max_image (fun A => (A \ D).card) ne
        obtain ⟨gf, buy⟩ := mem_filter.mp gu
        have nextIns : inside F (G :: L) := by
          intro A ha
          rcases List.mem_cons.mp ha with rfl | al
          · exact gf
          · exact ins A al
        have nextCap : ∀ i ∈ S, deg (G :: L) i + jr D i ≤ t := by
          intro i hi
          rw [more]
          by_cases ig : i ∈ G
          · rw [if_pos ig]
            have := buy i ig
            omega
          · simpa only [if_neg ig, add_zero] using cap i hi
        have nextSame := uniform_after_purchase lam same gf buy
          (fun H hf hb => top H (mem_filter.mpr ⟨hf, hb⟩))
        have less : left (G :: L) < left L := by
          apply sum_lt_sum
          · intro i hi
            rw [more]
            omega
          obtain ⟨i, ig⟩ := (h G gf).2
          refine ⟨i, (h G gf).1 ig, ?_⟩
          have := buy i ig
          rw [more, if_pos ig]
          omega
        exact ih _ (less.trans_le bd) _ nextIns nextCap nextSame le_rfl
      refine ⟨L, ins, cap, ?_⟩
      intro G gf active i ig idm
      have bound := cap i ((h G gf).1 ig)
      by_contra bad
      have room : deg L i < t := by omega
      have buy := available_of_fresh (same G gf) active (mem_sdiff.mpr ⟨ig, idm⟩) room
      exact ne ⟨G, mem_filter.mpr ⟨gf, buy⟩⟩
  refine go _ [] (by simp [inside]) ?_ ?_ le_rfl
  · intro i hi
    rw [EJRThree.nil, jr]
    split <;> omega
  · intro G gf active i hi j hj
    rw [EJRThree.nil, EJRThree.nil]
