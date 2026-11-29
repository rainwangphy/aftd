import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelFiniteHiddenOpponentChoicesPositional
import AFTD.Kb.Tcs.PrioritizedBorelPayoffTailCongr
import AFTD.Kb.Tcs.PrioritizedBorelStrategyWins
import AFTD.Kb.Tcs.PrioritizedBorelStrategyHistory
import AFTD.Kb.Tcs.FiniteMemoryStrategy
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.BorelGamePlayer
import AFTD.Kb.Tcs.PrioritizedBorelGame

/-!
# prioritized_borel_reachable_strategy_tail

Topic: automata   Node: 5017dd2510e0

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19 and Proposition 27. Strategy compression for OP-1385.

A legal play that from time K follows a winning strategy from one of its reachable memory-position pairs is won by that strategy’s player.
-/

theorem prioritized_borel_reachable_strategy_tail {Q M : Type} {k : ℕ} (G : PrioritizedBorelGame Q k)
    (pl : BorelGamePlayer) (σ : FiniteMemoryStrategy G pl M) (hw : PrioritizedBorelStrategyWins G pl σ)
    (π : ℕ → TreeGameEdge Q k) (hl : ∀ n, π n ∈ G.edges)
    (hi : (π 0).source_node = [] ∧ (π 0).source_state = G.init_state)
    (hn : ∀ n, (π (n+1)).source_node = (π n).source_node ++ [(π n).dir] ∧
      (π (n+1)).source_state = (π n).target_state) (K : ℕ) (m : ℕ → M)
    (hr : ∃ h, PrioritizedBorelStrategyHistory G pl σ h (m K) (π K).source_node (π K).source_state)
    (hu : ∀ n ≥ K, m (n+1) = σ.update (m n) (π n))
    (hc : ∀ n ≥ K, G.owner ((π n).source_node,(π n).source_state) = pl →
      π n = σ.choice (m n) (π n).source_node (π n).source_state) :
    match pl with | .Eve => op1385Payoff G π | .Adam => ¬ op1385Payoff G π := by
  obtain ⟨h,hh⟩ := hr
  have heval := op1385_eval_history G pl σ _ _ _ _ hh
  have hvis : h.map Prod.fst = op1385FnPrefix (fun j => (π j).dir) K :=
    (op1385_eval_node G pl σ h).symm.trans ((congrArg (fun z => z.2.1) heval).trans
      (op1385_play_nodes π hi.1 (fun j => (hn j).1) K))
  have hlen : h.length = K := by simpa [op1385FnPrefix] using congrArg List.length hvis
  let f (j : ℕ) : op1385Sig Q k := if hj : j < h.length then h[j] else op1385EdgeSig (π j)
  have hprefix : op1385FnPrefix f K = h := by
    apply List.ext_getElem
    · simp [op1385FnPrefix,hlen]
    · intro n h₁ h₂
      simp [op1385FnPrefix,f,h₂]
  have htail (n : ℕ) (hK : K ≤ n) : f n = op1385EdgeSig (π n) := by
    simp [f,hlen,not_lt.mpr hK]
  have hp (n : ℕ) (hK : K ≤ n) :
      PrioritizedBorelStrategyHistory G pl σ (op1385FnPrefix f n) (m n) (π n).source_node (π n).source_state := by
    induction n, hK using Nat.le_induction with
    | base => rwa [hprefix]
    | succ n hK ih =>
      rw [op1385_fn_prefix_succ,htail n hK,hu n hK,(hn n).1,(hn n).2]
      exact PrioritizedBorelStrategyHistory.step (π n) ih (hl n) rfl rfl (hc n hK)
  have hall (n : ℕ) : ∃ mem v q, PrioritizedBorelStrategyHistory G pl σ (op1385FnPrefix f n) mem v q := by
    by_cases hK : K ≤ n
    · exact ⟨_,_,_,hp n hK⟩
    · exact op1385_history_prefix G pl σ _ _ _ _ (hp K le_rfl) _ (op1385_ofFn_prefix f (by omega))
  obtain ⟨hlegal,hinit,hnext,hcons⟩ := op1385_shadow_play_of_histories G pl σ f hall
  let ρ := op1385ShadowEdge G pl σ f
  have win := hw ρ hlegal hinit hnext hcons
  have hdir (n : ℕ) : (ρ n).dir = (π n).dir := by
    change (f n).1 = (π n).dir
    by_cases hK : K ≤ n
    · rw [htail n hK]; rfl
    · have hnh : n < h.length := by omega
      have hv := congrArg (fun l => l[n]?) hvis
      simpa [f,hnh,op1385FnPrefix,List.getElem?_eq_getElem,hlen,show n < K by omega] using hv
  have hprio : ∀ᶠ n in Filter.atTop, (ρ n).prio = (π n).prio := by
    apply Filter.eventually_atTop.2
    refine ⟨K,fun n hn => ?_⟩
    change (f n).2.2 = (π n).prio
    rw [htail n hn]; rfl
  have eqpay := prioritized_borel_payoff_tail_congr G ρ π hdir hprio
  cases pl with
  | Eve => exact eqpay.mp win
  | Adam => exact fun h => win (eqpay.mpr h)
