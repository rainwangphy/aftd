import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MultiallocationRareSurjectiveDeletion
import AFTD.Kb.GameTheoryEconomics.MultiallocationFullDemandOfLt
import AFTD.Kb.GameTheoryEconomics.MultiallocationLightItemRequiresAnother

/-!
# multiallocation_bundle_demand_success_bound

Topic: fair_division   Node: f54e89104485

Provenance: original. Related work: OP-4269, arXiv:2612.35816 §1.1 obstacle (3), §2 demand definition and Theorem 3. Refutes the computational guarantee for the stated oracle returning only a maximizing bundle, unrestricted real valuation scale, and a worst-case time bound in n,m alone. Take the power of two d=n=4, m=5, with every input bundle equal to the full item set. No values, utility replies or scale data are supplied. Does not address additional value access or refute the paper’s existential theorem.

Let n,k,T be natural numbers with 4 ≤ n and 0 < k. Use n agents, n+1 items and k seeds, indexed from zero. Fix any function ask taking a seed r in Fin k, a time t in Fin T and a list of subsets of the items to an agent and a real price vector on the items. Fix any function give taking a seed and such a list to an assignment of each item to an agent. There exist strictly positive real item weights w common to all agents with the following properties. For every r and t, at the prices from ask on r, t and the list of t copies of the full set, every proper subset has strictly smaller sum of weights minus sum of prices than the full set. For each seed r consider the assignment from give on r and the list of T copies of the full set. Count the seeds for which every agent i satisfies sum of all weights minus (n−1) times the maximum item weight ≤ n times the sum of the weights of items assigned to i. Then (n+1) times this count is at most 2k.
-/

open Finset in
theorem multiallocation_bundle_demand_success_bound (n k T : ℕ) (hn : 4 ≤ n) (_hk : 0 < k)
    (ask : Fin k → Fin T → List (Finset (Fin (n+1))) → Fin n × (Fin (n+1) → ℝ))
    (give : Fin k → List (Finset (Fin (n+1))) → Fin (n+1) → Fin n) :
    ∃ w : Fin (n+1) → ℝ, (∀ j, 0 < w j) ∧
      (∀ (r : Fin k) (t : Fin T),
        let p := (ask r t (List.replicate t.val univ)).2
        ∀ S : Finset (Fin (n+1)), S ≠ univ →
          (∑ j ∈ S, w j) - (∑ j ∈ S, p j) < (∑ j, w j) - (∑ j, p j)) ∧
      (n+1) * (univ.filter (fun r : Fin k =>
        ∀ i : Fin n, (∑ j, w j) - ((n:ℝ)-1) * univ.sup' univ_nonempty w ≤
          (n:ℝ) * ∑ j ∈ univ.filter (fun j => give r (List.replicate T univ) j = i), w j)).card
        ≤ 2*k := by
  let a := fun r => give r (List.replicate T univ)
  obtain ⟨e,he⟩ := multiallocation_rare_surjective_deletion n k a
  let price := fun z : Fin k × Fin T × Fin (n+1) =>
    (ask z.1 z.2.1 (List.replicate z.2.1.val univ)).2 z.2.2
  let u : ℝ := (∑ z, |price z|) + 1
  have hu : 0 < u := by dsimp [u]; positivity
  let w := fun j => if j = e then u else ((n:ℝ)+1)*u
  have hw : ∀ j, u ≤ w j := by
    intro j
    dsimp [w]
    split
    · exact le_rfl
    · nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨w,fun j => hu.trans_le (hw j),?_,?_⟩
  · intro r t p
    apply multiallocation_full_demand_of_lt
    intro j
    have h := single_le_sum (f := fun z => |price z|) (fun z _ => abs_nonneg (price z))
      (mem_univ (r,t,j))
    have l : p j ≤ ∑ z, |price z| := (le_abs_self _).trans h
    exact lt_of_lt_of_le (show p j < u by unfold u; linarith) (hw j)
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) he
    intro r hr
    exact mem_filter.mpr ⟨mem_univ _,
      multiallocation_light_item_requires_another n hn e u hu (a r) (mem_filter.mp hr).2⟩
