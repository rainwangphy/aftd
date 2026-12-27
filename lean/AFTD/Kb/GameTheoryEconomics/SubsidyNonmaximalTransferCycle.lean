import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subsidy_nonmaximal_transfer_cycle

Topic: fair_division   Node: 06ce88fc26f2

Provenance: original. Related work: OP-4525, IN-2862. Four-agent counterexample to the rule allowing any profitable transfer above one. Experiments 80970 and 80990.

There exist four additive agents with each of ten goods worth between zero and one to each agent, and a cyclic sequence of six complete assignments. At every state there are distinct labels a and b and a reassignment of agents to bundle labels using a zero times, b twice and every other label once. Multiplicities are expressed by testing sums of all real functions of the label. This reassignment has welfare strictly larger than one plus the welfare of every permutation. Moving a specified good from b to a gives the next state, including from the last state back to the first.
-/

namespace SubsidyLoop
def asset : Fin 4 → Fin 10 → ℕ := ![![4,0,6,3,0,0,0,6,0,0],![0,0,6,6,0,6,6,5,6,3],![1,6,5,6,6,6,6,5,6,2],![6,6,4,0,0,4,0,6,6,4]]
def state : Fin 6 → Fin 10 → Fin 4 := ![![0,1,0,0,0,1,1,2,3,3],![0,2,0,0,0,1,1,2,3,3],![2,2,0,0,0,1,1,2,3,3],![2,2,3,0,0,1,1,2,3,3],![2,1,3,0,0,1,1,2,3,3],![0,1,3,0,0,1,1,2,3,3]]
def utility : Fin 6 → Fin 4 → ℕ := ![![6,5,11,6],![4,9,9,10],![2,10,10,10],![3,12,12,11],![3,6,12,5],![6,7,13,6]]
def price : Fin 6 → Fin 4 → ℕ := ![![7,7,0,4],![9,3,2,0],![7,2,8,0],![0,0,7,3],![0,6,7,9],![1,5,0,8]]
def dup : Fin 6 → Fin 4 → Fin 4 := ![![0,1,1,3],![0,1,0,3],![0,1,0,2],![2,3,0,2],![2,3,1,2],![2,3,1,3]]
def moved : Fin 6 → Fin 10 := ![1,0,2,1,0,2]
def donor : Fin 6 → Fin 4 := ![1,0,0,2,2,3]
def recipient : Fin 6 → Fin 4 := ![2,2,3,1,0,0]
def w (t : Fin 6) (i j : Fin 4) := ∑ x ∈ bundle_of (state t) j, asset i x
theorem steps (t : Fin 6) : recipient t ≠ donor t ∧ state t (moved t) = donor t ∧
    state (t+1) = Function.update (state t) (moved t) (recipient t) := by
  have h : ∀ k, recipient k ≠ donor k ∧ state k (moved k) = donor k ∧
      ∀ e, state (k+1) e = Function.update (state k) (moved k) (recipient k) e := by decide
  exact ⟨(h t).1,(h t).2.1,funext (h t).2.2⟩
theorem counts (t : Fin 6) (r : Fin 4 → ℝ) :
    (∑ i, r (dup t i)) + r (recipient t) = (∑ i, r i) + r (donor t) := by
  fin_cases t <;> simp [Fin.sum_univ_four,dup,donor,recipient] <;> ring
theorem dual : ∀ t i j, w t i j ≤ utility t i + price t j := by decide
theorem gap : ∀ t, (∑ i, utility t i) + (∑ j, price t j) + 6 < ∑ i, w t i (dup t i) := by
  simp only [Fin.sum_univ_four]
  decide
theorem high (t : Fin 6) (π : Equiv.Perm (Fin 4)) :
    (∑ i, w t i (π i)) + 6 < ∑ i, w t i (dup t i) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => dual t i (π i)
  rw [Finset.sum_add_distrib, Equiv.sum_comp π (price t)] at h
  exact lt_of_le_of_lt (Nat.add_le_add_right h _) (gap t)
end SubsidyLoop

theorem subsidy_nonmaximal_transfer_cycle :
    ∃ (v : Fin 4 → Fin 10 → ℝ) (σ : Fin 6 → Fin 10 → Fin 4)
      (e : Fin 6 → Fin 10) (a b : Fin 6 → Fin 4) (d : Fin 6 → Fin 4 → Fin 4),
      (∀ i x, 0 ≤ v i x ∧ v i x ≤ 1) ∧
      (∀ t, a t ≠ b t ∧ σ t (e t) = b t ∧ σ (t + 1) = Function.update (σ t) (e t) (a t)) ∧
      (∀ t (r : Fin 4 → ℝ), (∑ i, r (d t i)) + r (a t) = (∑ i, r i) + r (b t)) ∧
      ∀ t (π : Equiv.Perm (Fin 4)),
        (∑ i, ∑ x ∈ bundle_of (σ t) (π i), v i x) + 1 <
          ∑ i, ∑ x ∈ bundle_of (σ t) (d t i), v i x := by
  refine ⟨fun i x => (SubsidyLoop.asset i x : ℝ) / 6, SubsidyLoop.state, SubsidyLoop.moved,
    SubsidyLoop.recipient, SubsidyLoop.donor, SubsidyLoop.dup, ?_, SubsidyLoop.steps,
    SubsidyLoop.counts, ?_⟩
  · intro i x
    have h : (SubsidyLoop.asset i x : ℝ) ≤ 6 := by
      exact_mod_cast (show ∀ j y, SubsidyLoop.asset j y ≤ 6 by decide) i x
    exact ⟨by positivity, by linarith only [h]⟩
  · intro t π
    have h : (∑ i, (SubsidyLoop.w t i (π i) : ℝ)) + 6 <
        ∑ i, (SubsidyLoop.w t i (SubsidyLoop.dup t i) : ℝ) := by
      exact_mod_cast SubsidyLoop.high t π
    simp only [SubsidyLoop.w, Nat.cast_sum] at h
    simp only [← Finset.sum_div]
    linarith only [h]
