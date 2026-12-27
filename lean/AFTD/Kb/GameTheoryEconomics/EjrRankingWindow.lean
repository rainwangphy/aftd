import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.EjrWindowCores
import AFTD.Kb.GameTheoryEconomics.EjrRankingFromCores

/-!
# ejr_ranking_window

Topic: social_choice   Node: a603f09a789a

Provenance: original. Related work: OP-22, arXiv:2007.01795, open question 2. Greedy cohesive groups for one size and the adjacent pair result arXiv:2302.01989, Proposition 8, motivate using nested cores at several sizes.

For all approval profiles with n positive voters and m candidates and any integers 0 ≤ a ≤ t ≤ m with t positive, suppose t ≤ a+2 or every group that is cohesive for a positive demand l at size t satisfies (t−a)l ≤ t. There is one permutation assigning ranks to candidates such that for each k from a to t inclusive, the candidates with ranks below k form a size-k committee satisfying extended justified representation.
-/

open Finset
set_option maxHeartbeats 800000 in

theorem ejr_ranking_window {n m t a : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (ht : 0 < t) (atop : a ≤ t) (top : t ≤ m)
    (range_ok : t ≤ a+2 ∨ ∀ l, 1 ≤ l → ∀ G, is_ejr_cohesive_group A t l G → (t-a)*l ≤ t) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k : ℕ, a ≤ k → k ≤ t →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k) := by
  classical
  by_cases proper : ∀ l G, is_ejr_cohesive_group A t l G → l < t
  · obtain ⟨U,mon,h⟩ := ejr_window_cores A hn ht proper range_ok univ
    let V := fun k => if a ≤ k then U (min k t) else ∅
    have vm : Monotone V := by
      intro j k le
      unfold V
      by_cases a1 : a ≤ j
      · rw [if_pos a1,if_pos (a1.trans le)]
        exact mon (min_le_min_right t le)
      · rw [if_neg a1]
        exact empty_subset _
    have cost (k : ℕ) (_ : k ≤ m) : (V k).card ≤ k := by
      unfold V
      split
      · have x := (h (min k t) (le_min (by assumption) atop) (min_le_right _ _)).1.1
        rw [card_univ,Fintype.card_fin,mul_comm n,← Nat.succ_mul] at x
        exact (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right x)).trans (min_le_left _ _)
      · simp
    have sat (k : ℕ) (_ : k ≤ m) (hk : a ≤ k ∧ k ≤ t) :
        ∀ l, 1 ≤ l → ∀ G, is_ejr_cohesive_group A k l G → ∃ i ∈ G, l ≤ (A i ∩ V k).card := by
      unfold V
      rw [if_pos hk.1,min_eq_left hk.2]
      exact fun l hl G => (h k hk.1 hk.2).2 l hl G (subset_univ _)
    obtain ⟨σ,ok⟩ := ejr_ranking_from_cores A (fun k => a ≤ k ∧ k ≤ t) V vm cost sat
    exact ⟨σ,fun k lo hi => ok k (hi.trans top) ⟨lo,hi⟩⟩
  · push Not at proper
    obtain ⟨l,G,co,big⟩ := proper
    have full : G = univ := by
      have h := (Nat.mul_le_mul_right n big).trans co.1
      rw [mul_comm t n] at h
      exact eq_of_subset_of_card_le (subset_univ G)
        (by rw [card_univ,Fintype.card_fin]; exact Nat.le_of_mul_le_mul_right h ht)
    obtain ⟨C,common,csize⟩ := exists_subset_card_eq (big.trans co.2)
    let I := fun k : ℕ => univ.filter (fun i : Fin t => i.val < k)
    let V := fun k => (I k).image (C.orderEmbOfFin csize)
    have size (k) : (V k).card = min t k := by
      unfold V I
      rw [card_image_of_injective _ (C.orderEmbOfFin csize).injective,Fin.card_filter_val_lt]
    have vm : Monotone V := by
      intro j k le
      apply image_mono
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 le⟩
    have cost (k : ℕ) (_ : k ≤ m) : (V k).card ≤ k := by rw [size]; exact min_le_right _ _
    have sat (k : ℕ) (_ : k ≤ m) (hk : a ≤ k ∧ k ≤ t) (r : ℕ) (hr : 1 ≤ r)
        (H : Finset (Fin n)) (h : is_ejr_cohesive_group A k r H) :
        ∃ i ∈ H, r ≤ (A i ∩ V k).card := by
      have pos := (Nat.mul_pos hr hn).trans_le h.1
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < H.card from Nat.pos_of_ne_zero (fun e => by simp [e] at pos))
      have rk : r ≤ k := by
        have u := h.1.trans (Nat.mul_le_mul_right k (card_le_univ H))
        rw [Fintype.card_fin,mul_comm n k] at u
        exact Nat.le_of_mul_le_mul_right u hn
      refine ⟨i,hi,le_trans (show r ≤ (V k).card by rw [size,min_eq_right hk.2]; exact rk)
        (card_le_card ?_)⟩
      intro c hc
      refine mem_inter.mpr ⟨?_,hc⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hc
      exact (mem_filter.mp (common (C.orderEmbOfFin_mem csize j))).2 i (full.symm ▸ mem_univ _)
    obtain ⟨σ,ok⟩ := ejr_ranking_from_cores A (fun k => a ≤ k ∧ k ≤ t) V vm cost sat
    exact ⟨σ,fun k lo hi => ok k (hi.trans top) ⟨lo,hi⟩⟩
