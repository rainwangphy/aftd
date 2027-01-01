import AFTD.Prelude
import AFTD.Kb.Tcs.UlamBlockOrderCount
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_ordered_blocks

Topic: combinatorics   Node: 63d9291e350f

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. All-parameter conditional size bound. See the ordered block argument, experiment 97437 and pivot example 97306.

Assign to every member of a permutation family n−d ordered blocks of symbols. All symbols of each block must precede those of all later blocks in that member. Each corresponding pair of blocks must intersect, including comparisons of a member with itself. Then the family has size at most n falling d. The blocks can vary in size and can leave symbols unused.
-/

namespace USeg
open Finset UBound
variable {n t : ℕ}

lemma count (U : Rules n t) (h : Meet U) :
    t.factorial * (accepted U (List.finRange t)).card ≤ n.factorial ∧
    (n.factorial ≤ t.factorial * (accepted U (List.finRange t)).card →
      ∀ a : Word n, ∃ p, p.Perm (List.finRange t) ∧ Fits U a p 0 n) := by
  classical
  let V (ρ : Word t) := accepted U ((List.finRange t).map ρ)
  have dis : (↑(univ : Finset (Word t)) : Set (Word t)).PairwiseDisjoint V := by
    intro ρ _ σ _ ne
    apply disjoint_left.mpr
    intro a ha hb
    have e := USeg.unique h (acc.mp ha) (acc.mp hb)
      ((Equiv.Perm.map_finRange_perm ρ).trans (Equiv.Perm.map_finRange_perm σ).symm)
    apply ne
    exact Equiv.ext fun i => List.map_inj_left.mp e i (List.mem_finRange _)
  have eq : (univ.biUnion V).card = t.factorial * (accepted U (List.finRange t)).card := by
    rw [card_biUnion dis]
    have c (ρ : Word t) : (V ρ).card = (accepted U (List.finRange t)).card :=
      ulam_block_order_count U (Equiv.Perm.map_finRange_perm ρ)
    simp only [c,sum_const,card_univ,Word,Fintype.card_perm,Fintype.card_fin,smul_eq_mul]
  have sz : (univ : Finset (Word n)).card = n.factorial := by simp [Word,Fintype.card_perm]
  rw [← eq,← sz]
  constructor
  · exact card_le_card (subset_univ _)
  intro le a
  have all := eq_of_subset_of_card_le (subset_univ _) le
  obtain ⟨ρ,_,ha⟩ := mem_biUnion.mp (show a ∈ univ.biUnion V by rw [all]; exact mem_univ _)
  exact ⟨_,Equiv.Perm.map_finRange_perm ρ,acc.mp ha⟩

def RulesOf (F : Fam n) (B : Word n → Fin t → Pool n) : Rules n t :=
  fun i S => ∃ w ∈ F, S = B w i

def Ordered (F : Fam n) (B : Word n → Fin t → Pool n) : Prop :=
  ∀ a ∈ F, ∀ i j, i < j → ∀ x ∈ B a i, ∀ y ∈ B a j, pos a x < pos a y
def Overlap (F : Fam n) (B : Word n → Fin t → Pool n) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ i, ∃ x ∈ B a i, x ∈ B b i

lemma from_blocks {F : Fam n} {B : Word n → Fin t → Pool n}
    (ok : Ordered F B) (inter : Overlap F B) :
    Meet (RulesOf F B) ∧ F ⊆ accepted (RulesOf F B) (List.finRange t) := by
  constructor
  · rintro i S T ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact inter a ha b hb i
  intro a ha
  apply acc.mpr
  have aux (p : List (Fin t)) (hp : p.Pairwise (· < ·)) (l : ℕ) (hl : l ≤ n)
      (start : ∀ i ∈ p, ∀ x ∈ B a i, l ≤ pos a x) : Fits (RulesOf F B) a p l n := by
    induction p generalizing l with
    | nil => exact hl
    | cons i p ih =>
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp hp
      let k := (B a i).sup fun x => pos a x + 1
      refine ⟨max l k,le_max_left _ _,⟨B a i,⟨a,ha,rfl⟩,?_⟩,ih tail _ ?_ ?_⟩
      · intro x hx
        exact ⟨start i List.mem_cons_self x hx,lt_of_lt_of_le
          (Nat.lt_succ_self (pos a x)) ((le_sup (f:=fun y => pos a y + 1) hx).trans
            (le_max_right l k))⟩
      · exact max_le hl (Finset.sup_le fun x _ => (a.symm x).isLt)
      · intro j hj y hy
        exact max_le (start j (List.mem_cons_of_mem _ hj) y hy)
          (Finset.sup_le fun x hx => ok a ha i j (first j hj) x hx y hy)
  exact aux _ (List.sortedLT_finRange t).pairwise 0 (Nat.zero_le _) fun _ _ _ _ => Nat.zero_le _

end USeg

open UBound Finset USeg

theorem ulam_ordered_blocks {n d : ℕ} (hd : d ≤ n) (F : Fam n)
    (B : Word n → Fin (n-d) → Pool n)
    (ok : ∀ a ∈ F, ∀ i j, i < j → ∀ x ∈ B a i, ∀ y ∈ B a j, pos a x < pos a y)
    (inter : ∀ a ∈ F, ∀ b ∈ F, ∀ i, ∃ x ∈ B a i, x ∈ B b i) :
    F.card ≤ n.descFactorial d := by
  obtain ⟨meet,sub⟩ := from_blocks (B:=B) ok inter
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (n-d))
  rw [Nat.factorial_mul_descFactorial hd]
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (USeg.count _ meet).1
