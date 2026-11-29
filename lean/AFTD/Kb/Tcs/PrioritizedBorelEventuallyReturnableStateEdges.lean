import AFTD.Prelude
import AFTD.Kb.Tcs.Op1385StateWalk
import AFTD.Kb.Tcs.TreeGameEdge

/-!
# prioritized_borel_eventually_returnable_state_edges

Topic: automata   Node: b7a017a607f8

Provenance: helper lemma. State projections for arXiv:2611.10136, Conjecture 19. The equal-word double-cycle obstruction is the EDA condition in General Algorithms for Testing the Ambiguity of Finite Automata, https://cs.nyu.edu/~mohri/pub/amb.pdf.

On an infinite walk in a finite binary-labelled state graph, every sufficiently late transition has a return path to its source state.
-/

theorem prioritized_borel_eventually_returnable_state_edges {Q : Type} [Fintype Q] {k : ℕ}
    (T : Q → Bool → Q → Prop) (π : ℕ → TreeGameEdge Q k)
    (hT : ∀ n, T (π n).source_state (π n).dir (π n).target_state)
    (hn : ∀ n, (π (n+1)).source_state = (π n).target_state) :
    ∃ N, ∀ n ≥ N, ∃ xs, Op1385StateWalk T (π n).target_state xs (π n).source_state := by
  classical
  let q (n : ℕ) := (π n).source_state
  have interval (i j : ℕ) (h : i ≤ j) : ∃ xs, Op1385StateWalk T (q i) xs (q j) := by
    induction j, h using Nat.le_induction with
    | base => exact ⟨[],.root⟩
    | succ j h ih =>
      obtain ⟨xs,hxs⟩ := ih
      change ∃ xs, Op1385StateWalk T (q i) xs (π (j+1)).source_state
      rw [hn j]
      exact ⟨_,hxs.step _ _ (hT j)⟩
  have ev (s : Q) : ∀ᶠ n in Filter.atTop, q n = s → ∃ j > n, q j = s := by
    by_cases h : ∀ n, ∃ j > n, q j = s
    · exact Filter.Eventually.of_forall (fun n _ => h n)
    · push Not at h
      obtain ⟨N,hN⟩ := h
      exact Filter.eventually_atTop.2 ⟨N+1,fun n hn he => (hN n (by omega) he).elim⟩
  have all := Filter.eventually_all.2 ev
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 all
  refine ⟨N,fun n ha => ?_⟩
  obtain ⟨j,hj,he⟩ := hN n ha (q n) rfl
  obtain ⟨xs,hxs⟩ := interval (n+1) j hj
  refine ⟨xs,?_⟩
  change Op1385StateWalk T (π (n+1)).source_state xs (q j) at hxs
  rwa [hn n,he] at hxs
