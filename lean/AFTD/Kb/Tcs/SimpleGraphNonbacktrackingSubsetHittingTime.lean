import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingTransition

/-!
# simple_graph_nonbacktracking_subset_hitting_time

Topic: graphs   Node: 1fae59a57953

Provenance: formalization of a published result. Source: arXiv:2612.12817 Section 3

For a finite simple graph G on vertex type V with decidable adjacency, a set S of darts of G, and a dart e, simple_graph_nonbacktracking_subset_hitting_time G S e is the e-th entry of M⁻¹.mulVec b, where M d₁ d₂ is (if d₁ = d₂ then 1 else 0) if d₁ ∈ S and (if d₁ = d₂ then 1 else 0) - simple_graph_nonbacktracking_transition G d₁ d₂ otherwise, and b d is 0 if d ∈ S and 1 otherwise.
-/

/-- Expected first hitting time of a target subset S of darts for the nonbacktracking random walk starting from dart e. -/
noncomputable def simple_graph_nonbacktracking_subset_hitting_time {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set G.Dart) (e : G.Dart) : ℝ := open Classical in let M : Matrix G.Dart G.Dart ℝ := fun d₁ d₂ => if d₁ ∈ S then (if d₁ = d₂ then 1 else 0) else (if d₁ = d₂ then 1 else 0) - simple_graph_nonbacktracking_transition G d₁ d₂; let b : G.Dart → ℝ := fun d => if d ∈ S then 0 else 1; (M⁻¹.mulVec b) e
