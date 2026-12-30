import AFTD.Prelude

/-!
# necklace_six_rank_rounding_obstruction

Topic: fair_division   Node: 5bba9a802804

Provenance: helper lemma. OP-3243, arXiv:2612.09956, Conjecture 1.2 and §6.2. Obstruction to extending the two-level circulation to arbitrary rank prefixes.

The two assignments 012012 and 021120 on six beads are fair when the two colors occupy consecutive triples. In their midpoint the count for row 1 on {0,1,3} and for row 2 on {0,1,3,4} is one each. Every fair assignment choosing at each position one of the two offered labels misses at least one of these counts.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace NeckSkew
open Finset

def left : Fin 6 → Fin 3 := ![0,1,2,0,1,2]
def right : Fin 6 → Fin 3 := ![0,2,1,1,2,0]
def first : Finset (Fin 6) := {0,1,3}
def second : Finset (Fin 6) := {0,1,3,4}
def num (s : Fin 6 → Fin 3) (i : Fin 3) (A : Finset (Fin 6)) :=
  (A.filter fun b => s b = i).card

def fair (s : Fin 6 → Fin 3) : Prop :=
  ∀ i, num s i {0,1,2} = 1 ∧ num s i {3,4,5} = 1

instance (s : Fin 6 → Fin 3) : Decidable (fair s) := by unfold fair; infer_instance

lemma block (b c d e f : Fin 3)
    (hb : b = 1 ∨ b = 2) (hc : c = 2 ∨ c = 1)
    (hd : d = 0 ∨ d = 1) (he : e = 1 ∨ e = 2) (hf : f = 2 ∨ f = 0) :
    let s : Fin 6 → Fin 3 := ![0,b,c,d,e,f]
    fair s → num s 1 first ≠ 1 ∨ num s 2 second ≠ 1 := by
  rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;>
    rcases hf with rfl|rfl <;> decide

end NeckSkew

open NeckSkew in
theorem necklace_six_rank_rounding_obstruction :
    fair left ∧ fair right ∧
    num left 1 first + num right 1 first = 2 ∧
    num left 2 second + num right 2 second = 2 ∧
    ∀ s : Fin 6 → Fin 3, fair s → (∀ b, s b = left b ∨ s b = right b) →
      num s 1 first ≠ 1 ∨ num s 2 second ≠ 1 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro s fs hs
  have z : s 0 = 0 := (hs 0).elim id id
  have eq : s = ![0,s 1,s 2,s 3,s 4,s 5] := by
    funext b
    fin_cases b
    · exact z
    all_goals rfl
  have h := block (s 1) (s 2) (s 3) (s 4) (s 5) (hs 1) (hs 2) (hs 3) (hs 4) (hs 5)
  dsimp only at h
  rw [← eq] at h
  exact h fs
