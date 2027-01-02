import AFTD.Prelude
import AFTD.Kb.NumberTheory.PartitionCountMultsIn
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# partition_count_mults_in_inj

Topic: elementary_number_theory   Node: ef6f3acf9183

Provenance: formalization of a published result. Source: arXiv:2612.49489 line 125

If two sets of multiplicities T and T' both contain 0 and satisfy partition_count_mults_in T n = partition_count_mults_in T' n for all n, then T = T'.
-/

open Classical

lemma partition_count_mults_in_inj_count_mul_le_sum (s : Multiset ℕ) (x : ℕ) : x * s.count x ≤ s.sum := by
  have h : Multiset.replicate (s.count x) x ≤ s := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_replicate]
    split_ifs with h
    · rw [h]
    · exact Nat.zero_le _
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp h
  have hsum : s.sum = (Multiset.replicate (s.count x) x).sum + u.sum := by
    nth_rw 1 [hu]
    rw [Multiset.sum_add]
  rw [Multiset.sum_replicate] at hsum
  change s.sum = s.count x * x + u.sum at hsum
  rw [mul_comm] at hsum
  omega

def partition_count_mults_in_inj_ones (n : ℕ) : Nat.Partition n where
  parts := Multiset.replicate n 1
  parts_pos := by
    intro i hi
    rw [Multiset.mem_replicate] at hi
    omega
  parts_sum := by
    rw [Multiset.sum_replicate, smul_eq_mul, mul_one]

lemma partition_count_mults_in_inj_ones_mem (n : ℕ) (hn : 0 < n) (T : Set ℕ) :
    (∀ m ∈ (partition_count_mults_in_inj_ones n).parts, (partition_count_mults_in_inj_ones n).parts.count m ∈ T) ↔ n ∈ T := by
  constructor
  · intro h
    have h1 : 1 ∈ (partition_count_mults_in_inj_ones n).parts := by
      change 1 ∈ Multiset.replicate n 1
      rw [Multiset.mem_replicate]
      omega
    have := h 1 h1
    change Multiset.count 1 (Multiset.replicate n 1) ∈ T at this
    rw [Multiset.count_replicate_self] at this
    exact this
  · intro h m hm
    change m ∈ Multiset.replicate n 1 at hm
    rw [Multiset.mem_replicate] at hm
    rcases hm with ⟨-, rfl⟩
    change Multiset.count 1 (Multiset.replicate n 1) ∈ T
    rw [Multiset.count_replicate_self]
    exact h

lemma partition_count_mults_in_inj_eq_ones_of_count_ge (n : ℕ) (hn : 0 < n) (p : Nat.Partition n)
    (m : ℕ) (hm : m ∈ p.parts) (hcnt : n ≤ p.parts.count m) :
    p = partition_count_mults_in_inj_ones n := by
  have hm1 : 1 ≤ m := p.parts_pos hm
  have hsum : m * p.parts.count m ≤ p.parts.sum := partition_count_mults_in_inj_count_mul_le_sum p.parts m
  rw [p.parts_sum] at hsum
  have hm_eq_1 : m = 1 := by nlinarith
  subst hm_eq_1
  apply Nat.Partition.ext
  change p.parts = Multiset.replicate n 1
  have h_sub : Multiset.replicate n 1 ≤ p.parts := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_replicate]
    split_ifs with ha
    · subst ha; omega
    · exact Nat.zero_le _
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp h_sub
  have h_sum_u : p.parts.sum = (Multiset.replicate n 1).sum + u.sum := by
    nth_rw 1 [hu]
    rw [Multiset.sum_add]
  rw [p.parts_sum, Multiset.sum_replicate] at h_sum_u
  change n = n * 1 + u.sum at h_sum_u
  have hu_sum : u.sum = 0 := by omega
  have hu_zero : u = 0 := by
    rw [Multiset.sum_eq_zero_iff] at hu_sum
    by_contra hc
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hc
    have hx_zero := hu_sum x hx
    have hx_in_p : x ∈ p.parts := by
      rw [hu]
      exact Multiset.mem_add.mpr (Or.inr hx)
    have : 0 < x := p.parts_pos hx_in_p
    omega
  rw [hu_zero, add_zero] at hu
  exact hu

lemma partition_count_mults_in_inj_card_filter_eq (n : ℕ) (hn : 0 < n) (T : Set ℕ) :
    partition_count_mults_in T n =
      (((@Finset.filter (Nat.Partition n) (fun π => ∀ m ∈ π.parts, π.parts.count m ∈ T) (Classical.decPred _) Finset.univ).erase
        (partition_count_mults_in_inj_ones n)).card + if n ∈ T then 1 else 0) := by
  set s := @Finset.filter (Nat.Partition n) (fun π => ∀ m ∈ π.parts, π.parts.count m ∈ T) (Classical.decPred _) Finset.univ
  set a := partition_count_mults_in_inj_ones n
  have hs_card : partition_count_mults_in T n = s.card := rfl
  rw [hs_card]
  have ha_mem_iff : a ∈ s ↔ n ∈ T := by
    simp only [s, a, Finset.mem_filter, Finset.mem_univ, true_and]
    exact partition_count_mults_in_inj_ones_mem n hn T
  split_ifs with hT
  · have ha : a ∈ s := ha_mem_iff.mpr hT
    rw [Finset.card_erase_of_mem ha]
    have : 1 ≤ s.card := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  · have ha : a ∉ s := fun h => hT (ha_mem_iff.mp h)
    rw [Finset.erase_eq_of_notMem ha, add_zero]

/-- A set of partition multiplicities containing zero is uniquely determined by its partition counts. -/
theorem partition_count_mults_in_inj (T T' : Set ℕ) (h0 : 0 ∈ T) (h0' : 0 ∈ T')
    (h : ∀ n : ℕ, partition_count_mults_in T n = partition_count_mults_in T' n) :
    T = T' := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact iff_of_true h0 h0'
    · have h_erase_eq :
        (@Finset.filter (Nat.Partition n) (fun π => ∀ m ∈ π.parts, π.parts.count m ∈ T) (Classical.decPred _) Finset.univ).erase
          (partition_count_mults_in_inj_ones n) =
        (@Finset.filter (Nat.Partition n) (fun π => ∀ m ∈ π.parts, π.parts.count m ∈ T') (Classical.decPred _) Finset.univ).erase
          (partition_count_mults_in_inj_ones n) := by
        ext p
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hTp⟩
          refine ⟨hne, fun m hm => ?_⟩
          have hlt : p.parts.count m < n := by
            by_contra hc
            have : n ≤ p.parts.count m := by omega
            exact hne (partition_count_mults_in_inj_eq_ones_of_count_ge n hn p m hm this)
          exact (ih (p.parts.count m) hlt).mp (hTp m hm)
        · rintro ⟨hne, hT'p⟩
          refine ⟨hne, fun m hm => ?_⟩
          have hlt : p.parts.count m < n := by
            by_contra hc
            have : n ≤ p.parts.count m := by omega
            exact hne (partition_count_mults_in_inj_eq_ones_of_count_ge n hn p m hm this)
          exact (ih (p.parts.count m) hlt).mpr (hT'p m hm)
      have h1 := partition_count_mults_in_inj_card_filter_eq n hn T
      have h2 := partition_count_mults_in_inj_card_filter_eq n hn T'
      have heq := h n
      rw [h1, h2, h_erase_eq] at heq
      have h_ind : (if n ∈ T then 1 else 0 : ℕ) = if n ∈ T' then 1 else 0 := by omega
      by_cases hT : n ∈ T
      · by_cases hT' : n ∈ T'
        · exact iff_of_true hT hT'
        · simp [hT, hT'] at h_ind
      · by_cases hT' : n ∈ T'
        · simp [hT, hT'] at h_ind
        · exact iff_of_false hT hT'
