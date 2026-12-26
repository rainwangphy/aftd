import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsUniformMixedSptLptNashEquilibrium
import AFTD.Kb.GameTheoryEconomics.IsCentralizedOptimalSchedule
import AFTD.Kb.GameTheoryEconomics.UniformMixedSptLptTotalCompletionTime
import AFTD.Kb.GameTheoryEconomics.UniformMixedSptLptCompletionTime
import AFTD.Kb.GameTheoryEconomics.MixedSptLptCompletionTime
import AFTD.Kb.GameTheoryEconomics.MixedSptLptPriority
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mixed_spt_lpt_total_completion_ratio_counterexample

Topic: equilibria   Node: 7aeaf5459f71

Provenance: original. Related work: arXiv:2612.13182, Sec. 9, para. 2 (OP-3399). The paper proves equality under a sufficient speed condition. This counterexample answers its question of whether the formula holds for every speed vector.

It is false that for all natural m and h with 1 ≤ h < m, positive nondecreasing machine speeds s, any number n of jobs with positive processing requirements p, any pure Nash equilibrium σ under mixed SPT-LPT with h SPT machines and any centralized optimum τ, total completion time at σ is at most (sum of all speeds divided by sum of the first h speeds) times total completion time at τ with all m machines using SPT.
-/

set_option maxHeartbeats 2000000
namespace MixedEleven

def speed (i : Fin 11) : ℕ := if i.val < 5 then 2 else 3
def size (j : Fin 11) : ℕ := if j.val < 5 then 2 else if j.val < 10 then 4 else 5
def assign (j : Fin 11) : Fin 11 :=
  if hj : j.val < 5 then ⟨j.val + 5, by omega⟩ else j

def work (h : ℕ) (x : Fin 11 → Fin 11) (j : Fin 11) : ℕ :=
  size j + ∑ k : Fin 11, if x k = x j ∧
      (if (x j).val < h then size k < size j ∨ (size k = size j ∧ k < j)
       else size j < size k ∨ (size k = size j ∧ k < j)) then size k else 0

noncomputable def s (i : Fin 11) : ℝ := speed i
noncomputable def p (j : Fin 11) : ℝ := size j

lemma time_eq (h : ℕ) (x : Fin 11 → Fin 11) (j : Fin 11) :
    uniform_mixed_spt_lpt_completion_time s h p x j = (work h x j : ℝ) / s (x j) := by
  classical
  simp [uniform_mixed_spt_lpt_completion_time, mixed_spt_lpt_completion_time,
    mixed_spt_lpt_priority, work, p, Nat.cast_ite]

lemma pos : ∀ i, 0 < s i := by
  intro i
  simp only [s, Nat.cast_pos]
  unfold speed
  split <;> decide

lemma pure : is_uniform_mixed_spt_lpt_nash_equilibrium s 10 p assign := by
  have check : ∀ j i : Fin 11,
      work 10 assign j * speed i ≤ work 10 (Function.update assign j i) j * speed (assign j) := by
    decide +kernel
  intro j i
  rw [time_eq, time_eq, Function.update_self, div_le_div_iff₀ (pos _) (pos _)]
  unfold s
  exact_mod_cast check j i

lemma totals :
    uniform_mixed_spt_lpt_total_completion_time s 10 p assign = 15 ∧
    uniform_mixed_spt_lpt_total_completion_time s 11 p id = 40 / 3 ∧
    (∑ i, s i) = 28 ∧ (∑ i : Fin 11, if i.val < 10 then s i else 0) = 25 := by
  have he : ∀ j, work 10 assign j = if j.val < 5 then 2 else if j.val < 10 then 6 else 5 := by
    decide +kernel
  have hd : ∀ j, work 11 id j = size j := by decide +kernel
  simp only [uniform_mixed_spt_lpt_total_completion_time, time_eq, he, hd, id_eq]
  norm_num [Fin.sum_univ_succ, size, s, speed, assign, Fin.val_succ]

end MixedEleven

theorem mixed_spt_lpt_total_completion_ratio_counterexample :
    ¬ (∀ (m h : ℕ) (_ : 1 ≤ h) (_ : h < m)
    (s : Fin m → ℝ) (_ : ∀ i, 0 < s i) (_ : Monotone s)
    (n : ℕ) (p : Fin n → ℝ) (_ : ∀ j, 0 < p j)
    (σ : Fin n → Fin m) (_ : is_uniform_mixed_spt_lpt_nash_equilibrium s h p σ)
    (τ : Fin n → Fin m) (_ : is_centralized_optimal_schedule s p τ),
    uniform_mixed_spt_lpt_total_completion_time s h p σ ≤
      ((∑ i : Fin m, s i) / (∑ i : Fin m, if (i : ℕ) < h then s i else 0)) *
        uniform_mixed_spt_lpt_total_completion_time s m p τ) := by
  classical
  intro claim
  have hs : Monotone MixedEleven.s := by
    intro i j hij
    simp only [MixedEleven.s, Nat.cast_le, MixedEleven.speed]
    split_ifs <;> omega
  have hp : ∀ j, 0 < MixedEleven.p j := by
    intro j
    simp only [MixedEleven.p, Nat.cast_pos, MixedEleven.size]
    split_ifs <;> decide
  obtain ⟨τ, _, hτ⟩ := Finset.exists_min_image Finset.univ
    (uniform_mixed_spt_lpt_total_completion_time MixedEleven.s 11 MixedEleven.p) Finset.univ_nonempty
  have ho : is_centralized_optimal_schedule MixedEleven.s MixedEleven.p τ :=
    fun y => hτ y (Finset.mem_univ y)
  have bad := claim 11 10 (by decide) (by decide) MixedEleven.s MixedEleven.pos hs
    11 MixedEleven.p hp MixedEleven.assign MixedEleven.pure τ ho
  obtain ⟨ha, hb, hc, hd⟩ := MixedEleven.totals
  rw [ha, hc, hd] at bad
  have good := ho id
  rw [hb] at good
  linarith
