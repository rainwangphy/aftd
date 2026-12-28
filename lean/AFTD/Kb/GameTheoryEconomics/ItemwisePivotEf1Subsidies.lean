import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SharedScoresEf1BoundedCharity
import AFTD.Kb.GameTheoryEconomics.BinaryMarginalsExceptionalTypes
import AFTD.Kb.GameTheoryEconomics.BinaryMarginalsExceptionalAgents
import AFTD.Kb.GameTheoryEconomics.PartialEfxEnvyFreeableFewLeftovers
import AFTD.Kb.GameTheoryEconomics.AllocationIsEf1
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# itemwise_pivot_ef1_subsidies

Topic: fair_division   Node: 9d0cb7fd8cdb

Provenance: original. Related work: OP-4563. Alternative to globally fixed score representatives in shared_scores_ef1_bounded_charity. Compare arXiv:2201.07419 Section 5 and arXiv:2610.14994 Section 5. Related experiments 85239 and 85268.

Consider a positive number n of agents, m goods and normalized monotone nonnegative real valuations v. Let D be any nonnegative upper bound on every marginal gain. Take e equal to zero, or take e equal to one if all values are integers. For each item g fix a vector a indexed by the agents. Assume that at every bundle X missing g there are two real numbers d and c such that for every agent i the new value v_i(X+g) is at least both v_i(X)+d and a_i+c, and either the new value is at most v_i(X)+d+e or it equals a_i+c. There exists a complete allocation which is EF1 and envy-freeable. Subsidies between zero and D eliminate all envy, and from each nonempty bundle a single good can be removed so every agent values the rest at most as much as its own untrimmed bundle before subsidies.
-/

open Finset ExceptionalMarket
set_option maxHeartbeats 2000000

theorem itemwise_pivot_ef1_subsidies {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (e : ℝ) (step : e = 0 ∨ (e = 1 ∧ ∀ i X, ∃ z : ℤ, v i X = z))
    (pivot : ∀ g, ∃ a : Fin n → ℝ, ∀ X : Finset (Fin m), g ∉ X →
      ∃ d c : ℝ, ∀ i,
        v i X + d ≤ v i (insert g X) ∧ a i + c ≤ v i (insert g X) ∧
        (v i (insert g X) ≤ v i X + d + e ∨ v i (insert g X) = a i + c))
    (D : ℝ) (hD : 0 ≤ D)
    (bd : ∀ i S g, g ∉ S → v i (insert g S) ≤ v i S + D) :
    ∃ (A : Fin m → Fin n) (p : Fin n → ℝ),
      allocation_is_ef1 v A ∧ allocation_is_envy_freeable v A ∧
      (∀ i, 0 ≤ p i ∧ p i ≤ D) ∧
      (∀ i j, v i (allocation_bundle A j) + p j ≤ v i (allocation_bundle A i) + p i) ∧
      ∀ j, (allocation_bundle A j).Nonempty → ∃ g ∈ allocation_bundle A j,
        ∀ i, v i ((allocation_bundle A j).erase g) ≤ v i (allocation_bundle A i) := by
  classical
  refine CommonBid.complete v hn hv ?_ D hD bd
  suffices ∃ B : ExceptionalMarket.Menu n m, Charity.Apart B ∧ (Charity.pool B).card < 1 ∧
      ∃ u, Legal v B u by
    obtain ⟨B,apart,few,h⟩ := this
    exact ⟨B,apart,card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ few)),h⟩
  apply CommonBid.partialMenu v hv
  intro B u ok r down enough
  obtain ⟨g,hg⟩ := card_pos.mp enough
  obtain ⟨a,rule⟩ := pivot g
  obtain ⟨b,_,best⟩ := exists_max_image univ (fun i => a i - u i) ⟨⟨0,hn⟩,mem_univ _⟩
  let R (j i) := v i (B j) - u i = v j (B j) - u j
  let Z (j) := v j (B j) = u j
  have gap (i j) (lt : v i (B j) < u i) : v i (B j) + e ≤ u i := by
    rcases step with h|⟨h,whole⟩
    · rw [h,add_zero]; exact lt.le
    have ints : ∀ d, ∀ t, r t ≤ d → Whole (u t) := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro t bound
        by_cases old : v t (B t) = u t
        · rw [← old]; exact whole t _
        obtain ⟨p,eq,lt'⟩ := down t old
        have up := ih _ (lt'.trans_le bound) p le_rfl
        have own : Whole (v t (B t)) := whole t _
        have peer : Whole (v p (B t)) := whole p _
        have w := own.sub (peer.sub up)
        rwa [eq,sub_sub_cancel] at w
    obtain ⟨z,hz⟩ := ints _ i le_rfl
    obtain ⟨y,hy⟩ := whole i (B j)
    rw [hz,hy] at lt
    have less : y < z := by exact_mod_cast lt
    rw [h,hz,hy]
    exact_mod_cast (show y+1 ≤ z by omega)
  obtain ⟨S,non,size,zero,back,target⟩ :=
    CommonBid.centers (k:=1) (by decide) R Z r (fun _ => b) down
  have supply (j) : ∃ i, j ∈ S → Offer v B u j g i ∧ (R j i ∨ i = b) := by
    by_cases hj : j ∈ S
    · have old : v j (B j) = u j := zero j hj
      obtain ⟨i,o⟩ := offer hv j old g
      by_cases ne : v i (B j) = u i
      · exact ⟨i,fun _ => ⟨o,Or.inl (by unfold R; rw [ne,old,sub_self,sub_self])⟩⟩
      have lt : v i (B j) < u i :=
        lt_of_le_of_ne (by linarith only [old,ok.clears i j]) ne
      obtain ⟨d,c,h⟩ := rule (B j) (disjoint_left.mp (Charity.apart_pool B j) hg)
      rcases (h i).2.2 with lim|eq
      · have cmp : v i (insert g (B j)) - u i ≤ v j (insert g (B j)) - u j := by
          linarith only [lim,gap i j lt,(h j).1,old]
        exact ⟨j,fun _ => ⟨⟨old.ge.trans ((hv j).2.2 _ _ (subset_insert g _)),
          fun k => (o.2.1 k).trans cmp,fun h' => (h' old).elim⟩,Or.inl rfl⟩⟩
      have cmp : v i (insert g (B j)) - u i ≤ v b (insert g (B j)) - u b := by
        linarith only [eq,(h b).2.1,best i (mem_univ _)]
      have pos : u b < v b (insert g (B j)) := by linarith only [cmp,o.2.2 ne]
      exact ⟨b,fun _ => ⟨⟨pos.le,fun k => (o.2.1 k).trans cmp,fun _ => pos⟩,Or.inr rfl⟩⟩
    exact ⟨j,fun h => (hj h).elim⟩
  choose f good using supply
  have reach (j) (hj : j ∈ S) : ∃ p ∈ S, Relation.ReflTransGen R (f j) p := by
    rcases (good j hj).2 with h|h
    · exact ⟨j,hj,back j hj _ h⟩
    rw [h]
    exact target 0
  obtain ⟨π,T,active,sub,act,same⟩ := CommonBid.multi R S non f reach
  refine ⟨π,T,fun _ => g,active,?_,?_,?_⟩
  · intro j hj
    rw [act j hj]
    exact ⟨hg,zero j (sub hj),(good j (sub hj)).1⟩
  · exact fun i hi j hj _ => card_le_one.mp size i (sub hi) j (sub hj)
  intro j hj
  rcases same j hj with h|h
  · rw [h]
  exact h
