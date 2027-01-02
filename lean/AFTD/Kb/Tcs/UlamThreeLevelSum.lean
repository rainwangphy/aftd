import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_three_level_sum

Topic: combinatorics   Node: 9366a6dc5051

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let T be a finset in a type α, w a function on α with natural values, and t,L natural. Assume w a ≤ L on T and T.card ≤ 2*t. For every X ⊆ T and Y ⊆ X with 3 ≤ Y.card and with L < w a + w b for every a in Y and b in X, assume X.card ≤ t+1. Let h be natural with h ≤ L, with T.card < 2*t if h is positive, and with at most two a in T satisfying L < h + w a. Then h plus twice the sum over T of w a is at most 2*((t+1)*L).
-/

open Finset

theorem ulam_three_level_sum {α : Type} (T : Finset α) (w : α → ℕ) (t L : ℕ)
    (cap : ∀ a ∈ T, w a ≤ L) (small : T.card ≤ 2*t)
    (triple : ∀ X ⊆ T, ∀ Y ⊆ X, 3 ≤ Y.card →
      (∀ a ∈ Y, ∀ b ∈ X, L < w a + w b) → X.card ≤ t+1)
    (h : ℕ) (hl : h ≤ L) (room : 0 < h → T.card < 2*t)
    (few : (T.filter fun a => L < h + w a).card ≤ 2) :
    h + 2 * (∑ a ∈ T, w a) ≤ 2*((t+1)*L) := by
  let level (i : ℕ) := T.filter fun a => i < w a
  have total : (∑ i ∈ range L, (level i).card) = ∑ a ∈ T, w a := by
    simp only [level,card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    have cut : (range L).filter (fun i => i < w a) = range (w a) := by
      ext i
      simp only [mem_filter,mem_range]
      exact ⟨fun h => h.2,fun h => ⟨h.trans_le (cap a ha),h⟩⟩
    rw [← card_filter,cut,card_range]
  have pair (i j : ℕ) (ij : i ≤ j) (eq : i+j+1 = L) :
      (if i < h then 1 else 0) + ((level i).card + (level j).card) ≤ 2*(t+1) := by
    have sub : level j ⊆ level i := by
      intro x hx
      obtain ⟨xt,xj⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨xt,ij.trans_lt xj⟩
    have ts : level i ⊆ T := filter_subset _ _
    have le := card_le_card ts
    by_cases ih : i < h
    · have sub' : level j ⊆ T.filter (fun a => L < h + w a) := by
        intro a ha
        obtain ⟨ht,hv⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨ht,by omega⟩
      have short := (card_le_card sub').trans few
      have low := room (by omega)
      rw [if_pos ih]
      omega
    rw [if_neg ih]
    by_cases many : 3 ≤ (level j).card
    · have bound := triple (level i) ts (level j) sub many (by
        intro a ha b hb
        have aj : j < w a := (mem_filter.mp ha).2
        have bi : i < w b := (mem_filter.mp hb).2
        omega)
      have le := card_le_card sub
      omega
    omega
  have twice : (∑ i ∈ range L, ((if i < h then 1 else 0) + ((level i).card + (level (L-1-i)).card))) ≤
      ∑ _i ∈ range L, 2*(t+1) := by
    refine sum_le_sum fun i hi => ?_
    have il := mem_range.mp hi
    rcases le_total i (L-1-i) with le|le
    · exact pair i (L-1-i) le (by omega)
    have l := pair (L-1-i) i le (by omega)
    split_ifs at * <;> omega
  have cut : (range L).filter (fun i => i < h) = range h := by
    ext i
    simp only [mem_filter,mem_range]
    exact ⟨fun p => p.2,fun p => ⟨p.trans_le hl,p⟩⟩
  rw [sum_add_distrib,sum_add_distrib,← card_filter,cut,card_range,sum_range_reflect (fun i => (level i).card) L,total,
    sum_const,card_range,Nat.nsmul_eq_mul] at twice
  rw [show L*(2*(t+1)) = 2*((t+1)*L) by ring] at twice
  omega
