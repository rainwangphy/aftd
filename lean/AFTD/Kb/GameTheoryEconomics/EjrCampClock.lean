import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_camp_clock

Topic: social_choice   Node: 5a9d94a0a3c8

Provenance: helper lemma. IN-3637. OP-22, arXiv:2007.01795 §7.1 Question 2. All-prefix approval rankings by recursive voter partitions. The two adjacent sizes of arXiv:2302.01989 Proposition 8 and the single-size Droop-EJR+ guarantee in arXiv:2508.00811 Theorem 1 do not require one ranking at every size. The general question remains open in arXiv:2612.35194 pp. 2 and 19.

Let N be positive, g ≤ a and b < l. If lN < (k+1)g, the remaining demand l−b satisfies (l−b)a < (q−b+1)g where q is the truncated natural quotient ((k+1)a−1)/N.
-/

namespace EJRCamp
open Finset
def quota (N a k : ℕ) := ((k+1)*a-1)/N
def common {n m : ℕ} (A : Fin n → Finset (Fin m)) (G : Finset (Fin n)) :=
  univ.filter fun c => ∀ i ∈ G, c ∈ A i
def meets {n m : ℕ} (A : Fin n → Finset (Fin m)) (S : Finset (Fin n))
    (N k : ℕ) (W : Finset (Fin m)) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ G ⊆ S, l*N < (k+1)*G.card → l ≤ (common A G).card →
    ∃ i ∈ G, l ≤ (A i ∩ W).card
def ready {n m : ℕ} (A : Fin n → Finset (Fin m)) (S : Finset (Fin n)) : Prop :=
  ∃ U : ℕ → Finset (Fin m), Monotone U ∧ ∀ k, k ≤ m →
    (U k).card ≤ k ∧ meets A S S.card k (U k)
lemma mono (N a : ℕ) : Monotone (quota N a) :=
  fun _ _ hi => Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ hi)) _)
lemma below {l N k a : ℕ} (hn : 0 < N) (lt : l*N < (k+1)*a) :
    l ≤ quota N a k :=
  (Nat.le_div_iff_mul_le hn).mpr (by omega)
lemma room {N a k : ℕ} (hn : 0 < N) (ha : a ≤ N) : quota N a k ≤ k := by
  have h := Nat.mul_le_mul_left (k+1) ha
  have pos : 0 < (k+1)*N := Nat.mul_pos (Nat.succ_pos k) hn
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr (by change (k+1)*a-1 < (k+1)*N; omega))
end EJRCamp

open EJRCamp

theorem ejr_camp_clock {N a k l b g : ℕ} (hn : 0 < N) (ga : g ≤ a)
    (due : l*N < (k+1)*g) (lb : b < l) :
    (l-b)*a < (quota N a k-b+1)*g := by
  have pos := Nat.pos_of_mul_pos_right (show 0 < g*(k+1) by rw [mul_comm]; omega)
  have pa := pos.trans_le ga
  have le := below hn (due.trans_le (Nat.mul_le_mul_left _ ga))
  have clock : (k+1)*a ≤ (quota N a k+1)*N := by
    have v := Nat.div_add_mod ((k+1)*a-1) N
    have s := Nat.mod_lt ((k+1)*a-1) hn
    unfold quota
    rw [add_mul _ 1 N,one_mul,mul_comm (_/N)]
    omega
  have h : l*a < (quota N a k+1)*g := by
    by_contra! rev
    linarith only [Nat.mul_le_mul_right N rev,Nat.mul_lt_mul_of_pos_right due pa,Nat.mul_le_mul_right g clock]
  have g1 := Nat.sub_add_cancel lb.le
  have g2 := Nat.sub_add_cancel (lb.le.trans le)
  linarith only [h,congrArg (fun r => r*a) g1,congrArg (fun r => r*g) g2,Nat.mul_le_mul_left b ga]
