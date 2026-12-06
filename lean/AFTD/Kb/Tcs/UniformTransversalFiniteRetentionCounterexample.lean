import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalOrdinaryTraceBalancingCounterexample
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Tau
import AFTD.Kb.Tcs.C

/-!
# uniform_transversal_finite_retention_counterexample

Topic: combinatorics   Node: 62f2d0bd39e5

Provenance: original. Related work: ArXiv:2612.00371v1, Conjecture 8.2; experiment 52707 studies a stronger finite-marking comparison.

For the explicit four-cycle row family F on Fin 4, there are four rows, each of size two, its transversal number is two, and its normalization-2 minimal-transversal weight is 1/2. For every two-row subfamily G, the fraction hitCount G/16 of subsets of Fin 4 that hit all rows of G is strictly greater than that weight.
-/

open Finset TransversalTwoBlock
namespace HarvestFiniteRetention

def F : Finset (Finset (Fin 4)) := {{0,1},{2,3},{0,2},{1,3}}
def hits (G : Finset (Finset (Fin 4))) (Q : Finset (Fin 4)) : Prop :=
  ∀ E ∈ G, (Q ∩ E).Nonempty
def hitCount (G : Finset (Finset (Fin 4))) : ℕ :=
  ((univ : Finset (Finset (Fin 4))).filter (fun Q => ∀ E ∈ G, (Q ∩ E).Nonempty)).card

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem counts : ∀ G ∈ F.powerset, G.card = 2 → 9 ≤ hitCount G := by
  have none : F.powerset.filter (fun G => G.card = 2 ∧ hitCount G < 9) = ∅ := by
    decide +kernel
  intro G hg hc
  by_contra! hbad
  have hm : G ∈ F.powerset.filter (fun G => G.card = 2 ∧ hitCount G < 9) :=
    mem_filter.mpr ⟨hg,hc,hbad⟩
  rw [none] at hm
  simp at hm

theorem tau : finset_transversal_number F = 2 := by
  have lower : ∀ T : Finset (Fin 4), hits F T → 2 ≤ T.card := by
    unfold hits F
    decide +kernel
  unfold finset_transversal_number
  let S : Set ℕ := {k | ∃ T : Finset (Fin 4), hits F T ∧ T.card = k}
  change sInf S = 2
  have hm : 2 ∈ S := ⟨{0,3}, by unfold hits F; decide, by decide⟩
  apply le_antisymm (Nat.sInf_le hm)
  obtain ⟨T,hitsT,hcard⟩ := Nat.sInf_mem ⟨2,hm⟩
  rw [←hcard]
  exact lower T hitsT

theorem counterexample :
    F.card = 4 ∧ (∀ E ∈ F, E.card = 2) ∧ finset_transversal_number F = 2 ∧
    uniform_minimal_transversal_weight 2 F = 1/2 ∧
    ∀ G ∈ F.powerset, G.card = 2 →
      uniform_minimal_transversal_weight 2 F < (hitCount G : ℝ) / 16 := by
  have w : private_weight 2 F = 1/2 := by decide +kernel
  have wreal : uniform_minimal_transversal_weight 2 F = 1/2 := by
    rw [←private_weight_cast,w]; norm_num
  refine ⟨by decide,by decide,tau,wreal,?_⟩
  intro G hg hcard
  have c : (9:ℝ) ≤ hitCount G := by exact_mod_cast counts G hg hcard
  rw [wreal]
  linarith
end HarvestFiniteRetention

open Finset HarvestFiniteRetention in
theorem uniform_transversal_finite_retention_counterexample :
    HarvestFiniteRetention.F.card = 4 ∧ (∀ E ∈ HarvestFiniteRetention.F, E.card = 2) ∧ finset_transversal_number HarvestFiniteRetention.F = 2 ∧
    uniform_minimal_transversal_weight 2 HarvestFiniteRetention.F = 1/2 ∧
    ∀ G ∈ HarvestFiniteRetention.F.powerset, G.card = 2 →
      uniform_minimal_transversal_weight 2 HarvestFiniteRetention.F < (HarvestFiniteRetention.hitCount G : ℝ) / 16 := by exact HarvestFiniteRetention.counterexample
