import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGain
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceAsymptoticProfile
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_rooted_splice_gain_eventually_neg_of_dense

Topic: graphs   Node: 378ff23a43a3

Provenance: helper lemma. step towards simple_walk_rooted_splice_sharp_density_dichotomy

For any connected simple graph G on Fin p (p ≥ 2) with root r, if 4(p - 1) < |E(G)|, then for all sufficiently large symmetric arm lengths k, the signed change simple_walk_rooted_splice_gain G r k k is strictly negative.
-/

open Filter Topology

/-- When a connected core on p vertices has strictly more than 4(p-1) edges, joining two symmetric pendant arms of length k at any root eventually strictly decreases the hitting-time index for sufficiently large k. -/
theorem simple_walk_rooted_splice_gain_eventually_neg_of_dense (p : ℕ) (hp : 2 ≤ p)
    (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (hc : G.Connected) (r : Fin p)
    (hm : 4 * (p - 1) < G.edgeFinset.card) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → simple_walk_rooted_splice_gain G r k k < 0 := by
  have h := (simple_walk_rooted_splice_asymptotic_profile p hp G hc r).1 (1/2) (by norm_num) le_rfl
  have he : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop.mpr (fun n => eventually_atTop.mpr ⟨n,fun k hk => by omega⟩)
  have hl := h.comp he
  have hh (k : ℕ) : ⌊(1/2:ℝ)*((2*k:ℕ):ℝ)⌋₊ = k := by
    push_cast
    rw [show (1/2:ℝ)*(2*(k:ℝ)) = (k:ℝ) by ring, Nat.floor_natCast]
  have hmq : 4*((p:ℝ)-1) < G.edgeFinset.card := by
    have h' : (4:ℝ)*((p-1:ℕ):ℝ) < G.edgeFinset.card := by exact_mod_cast hm
    rwa [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at h'
  have hcub : (2*((p:ℝ)-1)*(1/2)*(4*(1/2)^2-6*(1/2)+3)+(G.edgeFinset.card:ℝ)*(1/2)^2*(4*(1/2)-3))/3 < 0 := by nlinarith only [hmq]
  have hl' := hl.eventually_lt_const hcub
  obtain ⟨N,hN⟩ := eventually_atTop.mp hl'
  refine ⟨N,fun k hk => ?_⟩
  have hk' := hN k hk
  simp only [Function.comp_apply,hh,show 2*k-k=k by omega] at hk'
  have hneg : (simple_walk_rooted_splice_gain G r k k : ℝ) < 0 := by
    by_contra! hn
    exact (not_lt_of_ge (div_nonneg hn (by positivity))) hk'
  exact_mod_cast hneg
