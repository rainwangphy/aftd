import AFTD.Prelude
import AFTD.Kb.Tcs.UlamExtensionWeights
import AFTD.Kb.Tcs.UlamThreeCommonOrders
import AFTD.Kb.Tcs.UlamThreeLevelSum
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_heavy_order_selection

Topic: combinatorics   Node: cfaa2f28ac98

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let n,t,L be natural with t≥3, Q a pool of t+1 labels in Fin n, and T a family of words on Fin n for which UBound.Same a b Q implies a=b for a,b in T. Assume T.card < 2*t. Let w be a function from words to natural numbers bounded above by L on T. For each a,b in T with UBound.dist a b Q > 1 assume w a + w b ≤ L. Suppose D is natural and D plus the sum of w on T equals (t+1)*L. Then there exist x in Q and a word p on Fin n such that for every a in T with (4*t+1)*D < w a, UBound.Same a p (Q.erase x).
-/

open Finset UBound
set_option maxHeartbeats 1150000

theorem ulam_heavy_order_selection {n t L D : ℕ} (ht : 3 ≤ t)
    (Q : Pool n) (size : Q.card = t+1) (T : Fam n)
    (sep : ∀ a ∈ T, ∀ b ∈ T, Same a b Q → a = b)
    (small : T.card < 2*t)
    (w : Word n → ℕ) (cap : ∀ a ∈ T, w a ≤ L)
    (pair : ∀ a ∈ T, ∀ b ∈ T, 1 < UBound.dist a b Q → w a + w b ≤ L)
    (mass : D + (∑ a ∈ T, w a) = (t+1)*L) :
    ∃ x ∈ Q, ∃ p : Word n, ∀ a ∈ T, (4*t+1)*D < w a → Same a p (Q.erase x) := by
  classical
  by_cases large : L ≤ (4*t+1)*D
  · obtain ⟨x,xq⟩ := card_pos.mp (show 0 < Q.card by omega)
    exact ⟨x,xq,1,fun a at' h => ((cap a at').trans large |>.not_gt h).elim⟩
  have tiny : 4*D < L := lt_of_le_of_lt (Nat.mul_le_mul_right D (by omega)) (lt_of_not_ge large)
  let X := T.filter (fun a => 2*D < w a)
  let Y := T.filter (fun a => L < (2*D+1)+w a)
  have xt : X ⊆ T := filter_subset _ _
  have yx : Y ⊆ X := by
    intro a ha
    obtain ⟨at',h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨at',by omega⟩
  have big : 3 ≤ Y.card := by
    by_contra! bad
    have e := ulam_three_level_sum T w t L cap small.le (by
      intro A at' B ba bc upper
      by_cases largeA : 4 ≤ A.card
      · rw [← size]
        refine (ulam_three_common_orders Q A B (fun a ha b hb => sep _ (at' ha) _ (at' hb))
          largeA ba bc ?_).1
        intro a ha b hb
        by_contra! d
        exact (upper _ ha _ hb).not_ge (pair _ (at' (ba ha)) _ (at' hb) d)
      omega) (2*D+1) (by omega) (fun _ => small) (show Y.card ≤ 2 by omega)
    omega
  have four : 4 ≤ X.card := by
    by_contra! low
    have up : (∑ a ∈ T, w a) ≤ T.card * (2*D) + X.card * L := by
      calc
        _ ≤ ∑ a ∈ T, (2*D + if 2*D < w a then L else 0) := by
          refine sum_le_sum fun a ha => ?_
          have := cap _ ha
          split <;> omega
        _ = _ := by
          rw [sum_add_distrib,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul]
    have one := Nat.mul_le_mul_right (2*D) small.le
    have two := Nat.mul_le_mul_right L (show X.card ≤ 3 by omega)
    have three := Nat.mul_le_mul_right L (show 4 ≤ t+1 by omega)
    have t1 : (2*t)*(2*D)+D = (4*t+1)*D := by ring
    omega
  have cross (a) (ay : a ∈ Y) (b) (bx : b ∈ X) : UBound.dist a b Q ≤ 1 := by
    by_contra! bad
    have v := pair _ (xt (yx ay)) _ (xt bx) bad
    have wa : L < (2*D+1) + w a := (mem_filter.mp ay).2
    have wb : 2*D < w b := (mem_filter.mp bx).2
    omega
  obtain ⟨_,x,xq,p,agree⟩ := ulam_three_common_orders Q X Y
    (fun a ha b hb => sep _ (xt ha) _ (xt hb)) four yx big cross
  exact ⟨x,xq,p,fun a h e => agree _ (mem_filter.mpr ⟨h,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) e⟩)⟩
