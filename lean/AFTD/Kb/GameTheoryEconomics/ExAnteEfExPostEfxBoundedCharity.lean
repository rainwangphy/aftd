import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.PartialEfxEnvyFreeableFewLeftovers
import AFTD.Kb.GameTheoryEconomics.FiniteScaledSubsidiesGiveExAnteEf

/-!
# ex_ante_ef_ex_post_efx_bounded_charity

Topic: fair_division   Node: 7b42fb9faf9e

Provenance: original. Related work: OP-4563, IN-2947. Uses the new partial allocation theorem in this session and the finite outcome form of arXiv:2610.14994 Theorem 3.1. Compare arXiv:2507.16209 for earlier approximate guarantees. Experiment 82398 tested the deterministic step.

For every positive number n of agents, any finite number of goods, and any monotone real valuations of bundles with value zero on the empty bundle, there is a finite lottery over partial allocations, with nonnegative probabilities summing to one. Every outcome gives pairwise disjoint bundles, leaves fewer than n goods unallocated, gives each agent at least its value of all unallocated goods together and removes any envy upon deletion of any one good from the envied bundle. For every ordered pair the expected value the first agent assigns to its own bundle is at least the expected value it assigns to the second agent's bundle.
-/

theorem ex_ante_ef_ex_post_efx_bounded_charity {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) :
    ∃ (k : ℕ) (B : Fin k → Fin n → Finset (Fin m)) (q : Fin k → ℝ),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a) = 1 ∧
      (∀ a i j, i ≠ j → Disjoint (B a i) (B a j)) ∧
      (∀ a, ((Finset.univ.biUnion (B a))ᶜ).card < n) ∧
      (∀ a i, v i (Finset.univ.biUnion (B a))ᶜ ≤ v i (B a i)) ∧
      (∀ a i j, ∀ g ∈ B a j, v i ((B a j).erase g) ≤ v i (B a i)) ∧
      ∀ i j, (∑ a, q a * v i (B a j)) ≤ ∑ a, q a * v i (B a i) := by
  classical
  let P := fun B : Fin n → Finset (Fin m) =>
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ((Finset.univ.biUnion B)ᶜ).card < n ∧
    (∀ i, v i (Finset.univ.biUnion B)ᶜ ≤ v i (B i)) ∧
    (∀ i j, ∀ g ∈ B j, v i ((B j).erase g) ≤ v i (B i))
  let A := {B : Fin n → Finset (Fin m) // P B}
  let D := fun (a : A) (i j : Fin n) => v i (a.val i) - v i (a.val j)
  have supported (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) :
      ∃ (a : A) (p : Fin n → ℝ), ∀ i j, p j - p i ≤ t i * D a i j := by
    let w := fun i S => t i * v i S
    have mono (i) : w i ∅ = 0 ∧ is_monotone_valuation (w i) := by
      have z : w i ∅ = 0 := by simp [w,(hv i).1]
      exact ⟨z,z.ge,fun S T h => mul_le_mul_of_nonneg_left ((hv i).2.2 S T h) (ht i).le⟩
    obtain ⟨B,p,d,k,pool,efx,_,paid,_⟩ := partial_efx_envy_freeable_few_leftovers hn w mono
    have ok : P B := ⟨d,k,fun i => (mul_le_mul_iff_right₀ (ht i)).mp (pool i),
      fun i j g hg => (mul_le_mul_iff_right₀ (ht i)).mp (efx i j g hg)⟩
    refine ⟨⟨B,ok⟩,p,?_⟩
    intro i j
    change p j - p i ≤ t i * (v i (B i) - v i (B j))
    rw [mul_sub]
    have := paid i j
    unfold w at this
    linarith only [this]
  obtain ⟨q,lo,sum,ef⟩ := finite_scaled_subsidies_give_ex_ante_ef hn D supported
  let e := (Fintype.equivFin A).symm
  refine ⟨Fintype.card A,fun a => (e a).val,fun a => q (e a),
    fun a => lo _,(e.sum_comp q).trans sum,fun a => (e a).property.1,
    fun a => (e a).property.2.1,fun a => (e a).property.2.2.1,
    fun a => (e a).property.2.2.2,?_⟩
  intro i j
  have l := ef i j
  rw [← e.sum_comp (fun a => q a * D a i j)] at l
  simp only [D,mul_sub,Finset.sum_sub_distrib,sub_nonneg] at l
  exact l
