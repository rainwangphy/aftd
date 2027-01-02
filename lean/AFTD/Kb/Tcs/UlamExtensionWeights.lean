import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeCommonOrders
import AFTD.Kb.Tcs.UlamThreeLevelSum
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_extension_weights

Topic: combinatorics   Node: 5b4de95d900e

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let n,t,L be natural with t≥3, Q a pool of t+1 labels in Fin n, and T a family of words on Fin n for which UBound.Same a b Q implies a=b for a,b in T. Assume 0 < L and T.card ≤ 2*t. Let w be a function from words to natural numbers bounded above by L on T. For each a,b in T with UBound.dist a b Q > 1 assume w a + w b < L. Then the sum of w on T is at most (t+1)*L. If the sum equals (t+1)*L then there exist x in Q and a word p on Fin n with UBound.Same a p (Q.erase x) for every a in T.
-/

set_option maxHeartbeats 720000
open Finset UBound

theorem ulam_extension_weights {n t L : ℕ} (ht : 3 ≤ t) (posL : 0 < L)
    (Q : Pool n) (size : Q.card = t+1) (T : Fam n)
    (sep : ∀ a ∈ T, ∀ b ∈ T, Same a b Q → a = b)
    (small : T.card ≤ 2*t)
    (w : Word n → ℕ) (cap : ∀ a ∈ T, w a ≤ L)
    (pair : ∀ a ∈ T, ∀ b ∈ T, 1 < UBound.dist a b Q → w a + w b < L) :
    (∑ a ∈ T, w a) ≤ (t+1)*L ∧ ((∑ a ∈ T, w a) = (t+1)*L →
      ∃ x ∈ Q, ∃ p : Word n, ∀ a ∈ T, Same a p (Q.erase x)) := by
  classical
  have base (v : Word n → ℕ) (bound : ∀ a ∈ T, v a ≤ L)
      (cross : ∀ a ∈ T, ∀ b ∈ T, 1 < UBound.dist a b Q → v a + v b ≤ L) :
      (∑ a ∈ T, v a) ≤ (t+1)*L := by
    have k := ulam_three_level_sum T v t L bound small (by
      intro X xt Y yx big near
      by_cases four : 4 ≤ X.card
      · rw [← size]
        refine (ulam_three_common_orders Q X Y (fun a ha b hb => sep _ (xt ha) _ (xt hb))
          four yx big ?_).1
        intro a ha b hb
        by_contra! d
        exact (near a ha b hb).not_ge (cross _ (xt (yx ha)) _ (xt hb) d)
      omega) 0 (Nat.zero_le _) (by omega) (by
        have p : T.filter (fun a => L < 0 + v a) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro a ha
          have u := bound a ha
          omega
        rw [p,card_empty]; omega)
    omega
  refine ⟨base w cap (fun a ha b hb d => (pair _ ha _ hb d).le),fun tight => ?_⟩
  have large : t+1 ≤ T.card := by
    have le : (t+1)*L ≤ T.card*L := by
      rw [← tight]
      simpa using (sum_le_sum cap : (∑ a ∈ T, w a) ≤ ∑ _ ∈ T, L)
    exact Nat.le_of_mul_le_mul_right le posL
  refine (ulam_three_common_orders Q T T sep (by omega) (Subset.refl _) (by omega) ?_).2
  intro a ha b hb
  by_contra! d
  have less := pair a ha b hb d
  let v (p : Word n) := w p + if p = a then 1 else 0
  have cap' (p) (hp : p ∈ T) : v p ≤ L := by
    by_cases eq : p = a
    · subst p
      simp only [v,if_true]
      omega
    simpa [v,eq] using cap p hp
  have le := base v cap' (by
    intro p hp q hq bad
    have l := pair _ hp _ hq bad
    have diff : p ≠ q := by
      intro e
      subst q
      have z : UBound.dist p p Q ≤ (∅ : Pool n).card := dist_le (by simpa using Same.refl p Q)
      simp only [card_empty] at z
      omega
    have no : ¬(p = a ∧ q = a) := fun h => diff (h.1.trans h.2.symm)
    unfold v
    split_ifs with h i
    · exact (no ⟨h,i⟩).elim
    all_goals omega)
  simp only [v,sum_add_distrib,sum_ite_eq',ha,if_true,tight] at le
  omega
