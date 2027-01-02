import AFTD.Prelude
import AFTD.Kb.Tcs.UlamAdaptiveExtension
import AFTD.Kb.Tcs.UlamPeakPolicy
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_insertion_game

Topic: combinatorics   Node: 6693b954ee85

Provenance: original. Related work: OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Rank sums in ulam_three_anticode. Extend the insertion-branch and paired-level arguments of ulam_cross_extension_deficit using the level slack of OP-2807. See state/campaigns/ulam_three_anticode/rank-game.md.

For n labels and natural numbers p,t with p+2≤t, fix a schedule choosing a missing label from each proper label set. Start from two prescribed orders on the same anchor set S with no common subsequence of length t. Let F and G be families of permutations extending the respective orders, such that every cross pair shares a subsequence of length t. For each family compute a value by inserting the chosen next label into each possible slot and restricting the family to that rank. At full label set use the remaining family size. At each earlier node use the sum of the child values plus p times the largest child value. The two values at S sum to at most (n+p)!/(|S|+p)!.
-/

open Finset UBound
namespace UGapMark
variable {n : ℕ}

noncomputable def play (p : ℕ) (schedule : Pool n → Fin n) :
    ℕ → Fam n → Pool n → ℕ
  | 0, F, _ => F.card
  | k+1, F, S =>
    let rewards := branches (play p schedule k) F S (schedule S)
    (∑ i ∈ range (S.card+1), rewards i) + p * (range (S.card+1)).sup rewards

noncomputable def value (p : ℕ) (schedule : Pool n → Fin n) (F : Fam n) (S : Pool n) :=
  play p schedule (n-S.card) F S

lemma play_empty (p : ℕ) (s : Pool n → Fin n) (k : ℕ) (S : Pool n) :
    play p s k ∅ S = 0 := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    have ev (u : ℕ) : branches (play p s k) ∅ S (s S) u = 0 := by
      rw [branches, slice, filter_empty,ih]
    rw [play]
    simp [funext ev]

lemma legal (p : ℕ) (s : Pool n → Fin n) (hs : ∀ S : Pool n, S.card < n → s S ∉ S) :
    Policy p (value p s) := by
  refine ⟨fun F => by simp [value, play],fun S => play_empty p s _ S,?_⟩
  intro S sn
  have hx := hs S sn
  refine ⟨s S,hx,?_⟩
  intro F
  let R := range (S.card+1)
  let k := n - (insert (s S) S).card
  have eq : n-S.card = k+1 := by dsimp [k]; rw [card_insert_of_notMem hx]; omega
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup (s:=R) ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
    (branches (play p s k) F S (s S))
  refine ⟨i,mem_range.mp hi,?_⟩
  conv_lhs => rw [value,eq,play]
  rw [e]
  exact le_rfl

end UGapMark

theorem ulam_insertion_game {n t p : ℕ} (ht : p+2 ≤ t)
    (s : Pool n → Fin n) (hs : ∀ S : Pool n, S.card < n → s S ∉ S)
    (S : Pool n) (a b : Word n) (bad : S.card < UBound.dist a b S + t)
    (F G : Fam n) (af : ∀ f ∈ F, Same f a S) (bg : ∀ g ∈ G, Same g b S)
    (co : ∀ f ∈ F, ∀ g ∈ G, t ≤ ulam_lcs n f g) :
    UGapMark.value p s F S + UGapMark.value p s G S ≤
      (n+p).descFactorial (n-S.card) := by
  exact ulam_adaptive_extension ht _ (UGapMark.legal p s hs) S a b bad F G af bg co
