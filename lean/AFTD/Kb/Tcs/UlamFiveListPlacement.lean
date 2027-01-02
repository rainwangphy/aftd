import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFiveBlocks
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_five_list_placement

Topic: combinatorics   Node: fd71a90d637d

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/grouping-3959.md

For every t≥39 there exists a five-list placement plan. It divides t+2 source pieces into five lists. After any one of the four allowed mergers, the t+1 output pieces in the four lists have distinct assigned target gaps increasing within each list. Every target gap is at least six below or above every contributing source gap, even when the source index may be one larger than its gap.
-/

set_option maxHeartbeats 2500000
namespace UGapFive
open UFourGaps Finset

def atoms (s : Fin 5 → ℕ) (e g : Fin 4) :=
  ∑ i : Fin 5, if merge e i = g then s i else 0

structure Plan (t : ℕ) where
  count : Fin 5 → ℕ
  base : Fin 5 → ℕ
  dst : Fin 4 → Fin 4 → ℕ → ℕ
  size : ∑ i, count i = t-3
  cover : ∀ x ≤ t+1, ∃ i, base i ≤ x ∧ x ≤ base i + count i
  range : ∀ e g k, k ≤ atoms count e g → dst e g k ≤ t
  strict : ∀ e g k l, k < l → dst e g k < dst e g l
  apart : ∀ e g h k l, g ≠ h → k ≤ atoms count e g → l ≤ atoms count e h →
    dst e g k ≠ dst e h l
  far : ∀ e i k, k ≤ atoms count e (merge e i) →
    dst e (merge e i) k + 7 ≤ base i ∨ base i + count i + 6 ≤ dst e (merge e i) k

def bands (a b : ℕ) : Fin 5 → ℕ := ![a-1,5,5,b-1,a-1]
def starts (a b : ℕ) : Fin 5 → ℕ := ![0,a,a+6+b,a+6,a+12+b]
def place (a b : ℕ) (e g : Fin 4) (i : ℕ) : ℕ :=
  (![![6+b+a+i, i,6+i,6+b+i],
     ![6+b+a+i, if i < 6 then i else 2*a+b+i,6+i,6+b+i],
     ![b+5+a+i,b+5+a+a+i,i,b+5+i],
     ![a+5+i,a+5+a+i,a+5+a+6+i,i]] : Fin 4 → Fin 4 → ℕ) e g

lemma partition (a b : ℕ) (ha : 12 ≤ a) (hb : 5 ≤ b) (hc : b ≤ 6) :
    ∀ x ≤ 2*a+12+b-1, ∃ i, starts a b i ≤ x ∧ x ≤ starts a b i + bands a b i := by
  intro x hx
  by_cases g : x < a
  · exact ⟨0,by simp [starts,bands]; omega⟩
  by_cases h : x < a+6
  · exact ⟨1,by simp [starts,bands]; omega⟩
  by_cases l : x < a+6+b
  · exact ⟨3,by simp [starts,bands]; omega⟩
  by_cases m : x < a+12+b
  · exact ⟨2,by simp [starts,bands]; omega⟩
  exact ⟨4,by simp [starts,bands]; omega⟩

lemma separate (a b : ℕ) (ha : 12 ≤ a) (hb : 5 ≤ b) (hc : b ≤ 6) :
    ∀ e g h k l, g ≠ h → k ≤ atoms (bands a b) e g → l ≤ atoms (bands a b) e h →
    place a b e g k ≠ place a b e h l := by
  intro e g h k l ne u v
  fin_cases e <;> fin_cases g <;> fin_cases h <;>
    simp [atoms,bands,merge,Fin.sum_univ_five,place] at ne u v ⊢ <;>
    (try split_ifs) <;> omega

end UGapFive
open Finset UFourGaps UGapFive

theorem ulam_five_list_placement (t : ℕ) (ht : 39 ≤ t) : Nonempty (UGapFive.Plan t) := by
  let a := (t-15)/2
  let b := t-10-2*a
  have ha : 12 ≤ a := by unfold a; omega
  have hb : 5 ≤ b := by unfold b a; omega
  have hc : b ≤ 6 := by unfold b a; omega
  have eq : t = 2*a+b+10 := by unfold b a; omega
  refine ⟨⟨UGapFive.bands a b,UGapFive.starts a b,UGapFive.place a b,?_,?_,?_,?_,UGapFive.separate a b ha hb hc,?_⟩⟩
  · simp [Fin.sum_univ_five,UGapFive.bands]
    omega
  · intro x hx
    exact UGapFive.partition a b ha hb hc x (by omega)
  · intro e g k h
    fin_cases e <;> fin_cases g <;>
      simp [atoms,UGapFive.bands,merge,Fin.sum_univ_five,UGapFive.place] at h ⊢ <;> (try split_ifs) <;> omega
  · intro e g k l h
    fin_cases e <;> fin_cases g <;> simp [UGapFive.place] <;> (try split_ifs) <;> omega
  intro e i k h
  fin_cases e <;> fin_cases i <;>
    simp [atoms,UGapFive.bands,merge,Fin.sum_univ_five,UGapFive.place,UGapFive.starts] at h ⊢ <;> (try split_ifs) <;> omega
