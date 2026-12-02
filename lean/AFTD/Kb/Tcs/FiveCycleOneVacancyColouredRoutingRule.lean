import AFTD.Prelude
import AFTD.Kb.Tcs.FiveCycleOneVacancyRoutingTableFirstRows

/-!
# five_cycle_one_vacancy_coloured_routing_rule

Topic: graphs   Node: 489b83e5a682

Provenance: helper lemma. Independent routing argument for Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

For every sorted board of five pairs whose combined colours are one 0, two copies each of 1 through 4, and one blank 5, the certified rule bounds its score by eighteen and either recognizes the goal at zero or specifies a legal strictly decreasing slide.
-/

namespace FiveCyclePileTable
set_option maxHeartbeats 2500000 in
theorem verify22 : verify 4 ((bag.erase 2).erase 2) [(2,2)]=true := by decide +kernel
end FiveCyclePileTable
namespace FiveCyclePileTable
set_option maxHeartbeats 2500000 in
theorem verify23 : verify 4 ((bag.erase 2).erase 3) [(2,3)]=true := by decide +kernel
end FiveCyclePileTable
namespace FiveCyclePileTable
set_option maxHeartbeats 2500000 in
theorem verify24 : verify 4 ((bag.erase 2).erase 4) [(2,4)]=true := by decide +kernel
end FiveCyclePileTable
namespace FiveCyclePileTable
set_option maxHeartbeats 2500000 in
theorem verify25 : verify 4 ((bag.erase 2).erase 5) [(2,5)]=true := by decide +kernel
end FiveCyclePileTable
namespace FiveCyclePileTable
set_option maxHeartbeats 2500000 in
theorem verify33 : verify 4 ((bag.erase 3).erase 3) [(3,3)]=true := by decide +kernel
end FiveCyclePileTable
namespace FiveCyclePileTable
set_option maxHeartbeats 2500000 in
theorem verify34 : verify 4 ((bag.erase 3).erase 4) [(3,4)]=true := by decide +kernel
end FiveCyclePileTable
namespace FiveCyclePileTable
set_option maxHeartbeats 2500000 in
theorem verify35 : verify 4 ((bag.erase 3).erase 5) [(3,5)]=true := by decide +kernel
end FiveCyclePileTable
namespace FiveCyclePileTable
set_option maxHeartbeats 2500000 in
theorem verify44 : verify 4 ((bag.erase 4).erase 4) [(4,4)]=true := by decide +kernel
end FiveCyclePileTable
namespace FiveCyclePileTable
set_option maxHeartbeats 2500000 in
theorem verify45 : verify 4 ((bag.erase 4).erase 5) [(4,5)]=true := by decide +kernel
end FiveCyclePileTable
open Finset SimpleGraph
namespace FiveCyclePileTable
theorem all_verified : verify 5 bag []=true := by
  rw [verify,List.all_eq_true]
  intro a ha; rw [List.all_eq_true]; intro b hb
  have aa : a∈bag := by simpa using ha
  have bb : b∈bag.erase a := by simpa using hb
  have ba := List.mem_of_mem_erase bb
  have ha' : a<6 := by simp [bag] at aa; omega
  have hb' : b<6 := by simp [bag] at ba; omega
  by_cases lt : b<a
  · simp [lt]
  · simp only [decide_eq_false lt,Bool.false_or]
    have finiteTable (i j : ℕ) (hi : i<6) (hj : j<6) (le : i ≤ j) (mem : j∈bag.erase i) :
        verify 4 ((bag.erase i).erase j) [(i,j)]=true := by
      match i,j with
      | 0,j => exact five_cycle_one_vacancy_routing_table_first_rows _ _ (by decide) hj le mem
      | 1,j => exact five_cycle_one_vacancy_routing_table_first_rows _ _ (by decide) hj le mem
      | 2,0 => omega
      | 2,1 => omega
      | 2,2 => exact verify22
      | 2,3 => exact verify23
      | 2,4 => exact verify24
      | 2,5 => exact verify25
      | 3,0 => omega
      | 3,1 => omega
      | 3,2 => omega
      | 3,3 => exact verify33
      | 3,4 => exact verify34
      | 3,5 => exact verify35
      | 4,0 => omega
      | 4,1 => omega
      | 4,2 => omega
      | 4,3 => omega
      | 4,4 => exact verify44
      | 4,5 => exact verify45
      | 5,0 => omega
      | 5,1 => omega
      | 5,2 => omega
      | 5,3 => omega
      | 5,4 => omega
      | 5,5 => simp [bag] at mem
      | i+6,_ => omega
      | _,j+6 => omega
    exact finiteTable _ _ ha' hb' (by omega) bb

end FiveCyclePileTable
open FiveCyclePileTable

theorem five_cycle_one_vacancy_coloured_routing_rule (b : Board) (sort : ∀ v,(b v).1 ≤ (b v).2) (p : (flat (cols b)).Perm bag) : rule b=true := by
  have eq : board (cols b)=b := by funext i; fin_cases i <;> rfl
  have ok := confirm 5 bag [] (cols b) rfl (by
    intro q h; simp [cols] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> apply sort) p all_verified
  simpa [eq] using ok
