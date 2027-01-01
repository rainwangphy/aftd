import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairSelectSlots
import AFTD.Kb.GameTheoryEconomics.UnitRankColorPairs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# rank_pair_from_shifted

Topic: social_choice   Node: 4d1207af7857

Provenance: helper lemma. IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Component-preserving induction for binary X-rays, https://arxiv.org/pdf/2608.01442 §5. Reuses the protected-entry argument from rank_pair_connected_transfer.

For n≥1 let n+1 pairs use the combined stock of labels i−1 truncated at zero and min(i,n−1), for i from zero to n. Adding one to each pair sum gives the sums of two permutations of 0 through n for which the graph joining ranks in each row connects 0 to n.
-/

open Finset
namespace RankShift

def Joined {n} (A B : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, a.val = 0 → b.val+1 = n →
    ∀ R : Fin n → Prop, (∀ i, R (A i) ↔ R (B i)) → (R a ↔ R b)

def Stock (n : ℕ) (f : ℕ → ℤ) :=
   (∑ i : Fin n, f (i.val-1)) + ∑ i : Fin n, f (min i.val (n-2))

lemma lower {n : ℕ} (f : ℕ → ℤ) :
    (∑ i : Fin (n+1), f (i.val-1)) = f 0 + ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_succ]
  simp

lemma upper {n : ℕ} (pos : 1 ≤ n) (f : ℕ → ℤ) :
    (∑ i : Fin (n+1), f (min i.val (n+1-2))) = (∑ i : Fin n, f i.val) + f (n-1) := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    congr 1
    simp
    omega
  · congr 1
    simp

lemma orig {n : ℕ} (f : ℕ → ℤ) :
    (∑ i : Fin (n+1), f i.val) = (∑ i : Fin n, f i.val) + f n := by
  rw [Fin.sum_univ_castSucc]; rfl

lemma incr {n : ℕ} (pos : 1 ≤ n) (f : ℕ → ℤ) :
    (∑ i : Fin (n+1), f (min i.val (n+1-2)+1)) + f 0 =
      (∑ i : Fin (n+1), f i.val) + f n := by
  rw [upper pos (fun r => f (r+1)),Nat.sub_add_cancel pos]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ]
  ring

end RankShift
open RankShift

theorem rank_pair_from_shifted (n : ℕ) (pos : 1 ≤ n) (A B : Fin (n+1) → ℕ)
    (pool : ∀ f : ℕ → ℤ, (∑ i, (f (A i) + f (B i))) = Stock (n+1) f) :
    ∃ C D : Equiv.Perm (Fin (n+1)), Joined C D ∧
      ∀ i, (C i).val + (D i).val = A i + B i + 1 := by
  classical
  let G (i : Fin (n+1)) := min i.val (n+1-2)
  have cap (S : Finset ℕ) :
      (∑ i, if G i ∈ S then (1 : ℤ) else 0) ≤
      ∑ i, if A i ∈ S ∨ B i ∈ S then (1 : ℤ) else 0 := by
    let f (r : ℕ) : ℤ := if r ∈ S then 1 else 0
    let h i : ℤ := if A i ∈ S ∨ B i ∈ S then 1 else 0
    have u : (∑ i, (f (A i) + f (B i))) ≤ 2 * ∑ i, h i := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      by_cases a : A i ∈ S <;> by_cases b : B i ∈ S <;> simp [h,f,a,b]
    rw [pool,Stock,lower,upper pos] at u
    change (∑ i : Fin (n+1), f (min i.val (n+1-2))) ≤ ∑ i, h i
    rw [upper pos]
    have a : 0 ≤ f 0 := by unfold f; split <;> omega
    have b : f (n-1) ≤ 1 := by unfold f; split <;> omega
    omega
  obtain ⟨P,hP⟩ := rank_pair_select_slots (n+1) A B G cap
  let U (i : Fin (n+1)) := if G (P i) = A i then B i else A i
  let V (i : Fin (n+1)) := G (P i) + 1
  have lo (f : ℕ → ℤ) : (∑ i, f (U i)) = f 0 + ∑ i : Fin n, f i.val := by
    have eq (i) : f (U i) + f (G (P i)) = f (A i) + f (B i) := by
      have := hP i
      unfold U
      split_ifs with h
      · rw [h,add_comm]
      · rw [this.resolve_left h]
    have s := sum_congr (s₁:=univ) rfl (fun i _ => eq i)
    rw [sum_add_distrib,Equiv.sum_comp P (fun i => f (G i)),pool,Stock,lower] at s
    exact add_right_cancel s
  have hi (f : ℕ → ℤ) : (∑ i, f (V i)) + f 0 = (∑ i : Fin (n+1), f i.val) + f n := by
    unfold V
    rw [Equiv.sum_comp P (fun i => f (G i + 1))]
    exact incr pos f
  let T i : Fin 2 → ℕ := ![U i,V i]
  have both (f : ℕ → ℤ) : (∑ i, ∑ j, f (T i j)) = 2 * ∑ r : Fin (n+1), f r.val := by
    simp only [Fin.sum_univ_two]
    change (∑ i, (f (U i) + f (V i))) = _
    rw [sum_add_distrib,lo]
    have := hi f
    have k := orig (n:=n) f
    omega
  obtain ⟨C,Q,dec⟩ := unit_rank_color_pairs (n+1) T both
  have same (i) : ((Q 0 i).val = U i ∧ (Q 1 i).val = V i) ∨
      ((Q 0 i).val = V i ∧ (Q 1 i).val = U i) := by
    rw [← dec,← dec]
    have ne := (C i).injective.ne (show (0:Fin 2) ≠ 1 by decide)
    rcases (show C i 0 = 0 ∧ C i 1 = 1 ∨ C i 0 = 1 ∧ C i 1 = 0 by omega) with e|e <;>
      simp [e.1,e.2,T]
  refine ⟨Q 0,Q 1,?_,fun i => ?_⟩
  · intro a b ha hb R eq
    let f (r : ℕ) : ℤ := if ∃ j : Fin (n+1), j.val = r ∧ R j then 1 else 0
    have ev (j : Fin (n+1)) : f j.val = if R j then 1 else 0 := by
      simp [f,Fin.val_inj]
    have val (i) : f (U i) = f (V i) := by
      have h : f (Q 0 i).val = f (Q 1 i).val := by rw [ev,ev,eq i]
      rcases same i with e|e <;> rw [e.1,e.2] at h
      · exact h
      · exact h.symm
    have g := hi f
    simp only [← val,lo] at g
    have t := orig (n:=n) f
    have sa := ev a
    have sb := ev b
    rw [ha] at sa
    rw [show b.val = n by omega] at sb
    split_ifs at sa sb <;> first | omega | tauto
  · rcases same i with h|h <;> rw [h.1,h.2] <;> have q := hP i <;>
      unfold U V <;> split_ifs <;> omega
