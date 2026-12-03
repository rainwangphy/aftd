import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelTeamFoldPeriod
import AFTD.Kb.Tcs.Rate

/-!
# pinwheel_six_period_proper_subfamilies_and_all_folds_miss

Topic: algorithms   Node: e1c0bf743dba

Provenance: helper lemma. Structural proof route for OP-2742, arXiv:2612.00099 Conjecture 8.1. Exact experiments 48785 and 48788.

The six period groups 4, 6, 7, 9, 11, 16 with respective sizes 1, 1, 3, 1, 1, 3 reach their six-period target 30221/24480. Every nonempty proper subfamily has density strictly below the target for its size. Each of the six whole-team folds has density strictly below the target for its number of distinct residual periods. The targets for one through five types are 1, 1, 13/12, 139/120 and 869/720.
-/

set_option Elab.async false
set_option autoImplicit false
namespace SixCalendar2742
def period : Fin 6 → ℕ := ![4,6,7,9,11,16]
def count : Fin 6 → ℕ := ![1,1,3,1,1,3]
def limit : ℕ → ℚ
  | 0 => 0 | 1 | 2 => 1 | 3 => 13/12 | 4 => 139/120 | 5 => 869/720 | _ => 30221/24480
def rate (s : Finset (Fin 6)) (p : Fin 6 → ℕ) : ℚ := ∑ i ∈ s, (count i : ℚ)/(p i : ℚ)
def rounded (i j : Fin 6) : ℕ := pinwheel_team_fold_period (period i) (count i) (period j)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem obstruction : limit 6 ≤ rate Finset.univ period ∧
    (∀ s : Finset (Fin 6), s.Nonempty → s ≠ Finset.univ → rate s period < limit s.card) ∧
    (∀ i : Fin 6, let s := Finset.univ.erase i
                  rate s (rounded i) < limit (s.image (rounded i)).card) := by decide +kernel
end SixCalendar2742

theorem pinwheel_six_period_proper_subfamilies_and_all_folds_miss :
    let p : Fin 6 → ℕ := ![4,6,7,9,11,16]
    let x : Fin 6 → ℕ := ![1,1,3,1,1,3]
    let t : ℕ → ℚ := fun k => match k with
      | 0 => 0 | 1 | 2 => 1 | 3 => 13/12 | 4 => 139/120 | 5 => 869/720 | _ => 30221/24480
    let rate := fun (s : Finset (Fin 6)) (q : Fin 6 → ℕ) => ∑ i∈s,(x i : ℚ)/q i
    t 6 ≤ rate Finset.univ p ∧
    (∀ s : Finset (Fin 6), s.Nonempty → s≠Finset.univ → rate s p<t s.card) ∧
    (∀ i : Fin 6, let s := Finset.univ.erase i
                  let q : Fin 6 → ℕ := fun j => pinwheel_team_fold_period (p i) (x i) (p j)
                  rate s q<t (s.image q).card) := by exact SixCalendar2742.obstruction
