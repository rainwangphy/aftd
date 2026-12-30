import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapStepSwap
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# kneser_overlap_walk_direction

Topic: combinatorics   Node: 552357d1ee9d

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

Let each sample in S have a signed unit walk P on the m steps from t, with P(t)−P(t+m)=z. For each position among those steps, assume there is an injection from samples descending there and ascending at t into samples with the two directions reversed. Then twice m times the count descending at t is at least |S|(m+z).
-/

open Finset in
theorem kneser_overlap_walk_direction {Ω : Type*} (S : Finset Ω)
    (P : Ω → ℕ → ℤ) (t m : ℕ) (z : ℤ)
    (step : ∀ w ∈ S, ∀ j < m, P w (t+j+1) = P w (t+j)+1 ∨ P w (t+j+1) = P w (t+j)-1)
    (dist : ∀ w ∈ S, P w t - P w (t+m) = z) :
    let d (w : Ω) (i : ℕ) := P w (i+1) < P w i
    (∀ j < m, ∃ f : Ω → Ω,
      Set.InjOn f ↑(S.filter fun w => d w (t+j) ∧ ¬d w t) ∧
      ∀ w ∈ S, d w (t+j) → ¬d w t → f w ∈ S ∧ d (f w) t ∧ ¬d (f w) (t+j)) →
    (S.card : ℤ) * (m+z) ≤ 2 * m * ((S.filter fun w => d w t).card : ℤ) := by
  classical
  intro d flip
  rcases S.eq_empty_or_nonempty with hz|⟨u,hu⟩
  · simp [hz]
  let n (w) (r) := ((range r).filter fun j => d w (t+j)).card
  have diff (w) (hw : w ∈ S) (r : ℕ) (hr : r ≤ m) :
      2*(n w r : ℤ) = r + (P w t - P w (t+r)) := by
    induction r with
    | zero => simp [n]
    | succ i ih =>
      have ih' := ih (by omega)
      have e := step w hw i hr
      have eq : n w (i+1) = n w i + if d w (t+i) then 1 else 0 := by
        simp only [n,range_add_one]
        by_cases he : d w (t+i)
        · rw [filter_insert,if_pos he,card_insert_of_notMem,if_pos he]
          simp
        · rw [filter_insert,if_neg he,if_neg he,add_zero]
      unfold d at eq
      change 2*(n w (i+1) : ℤ) = ((i+1 : ℕ) : ℤ) + (P w t - P w (t+i+1))
      split at eq <;> omega
  have identity (w) (hw : w ∈ S) : 2*(n w m : ℤ) = m + z := by
    rw [diff w hw m le_rfl,dist w hw]
  have count (w) (hw : w ∈ S) : ((range m).filter fun j => d w (t+j)).card = n u m := by
    change n w m = n u m
    have := identity w hw
    have := identity u hu
    omega
  have bound := kneser_overlap_step_swap S d t m (n u m) count flip
  have b : (S.card : ℤ) * n u m ≤ (m : ℤ) * (S.filter fun w => d w t).card := by
    exact_mod_cast bound
  rw [← identity u hu]
  linarith
