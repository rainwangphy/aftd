import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingSubsetHittingTime
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingTransition

/-!
# simple_graph_nonbacktracking_subset_hitting_time_eq_zero_of_mem

Topic: graphs   Node: cf6895a76079

Provenance: helper lemma. Sanity lemma for simple_graph_nonbacktracking_subset_hitting_time (arXiv:2612.12817 proof of Lemma 3.5: H_nb(e, I(v)) = 0 if e is in I(v)).

For a finite simple graph G with decidable adjacency, a set S of darts of G and a dart e in S, simple_graph_nonbacktracking_subset_hitting_time G S e = 0: the hitting time of a set from one of its own elements is zero.
-/

namespace NbKemenyZero
open Classical Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def Mm (S : Set G.Dart) : Matrix G.Dart G.Dart ℝ :=
  fun d₁ d₂ => if d₁ ∈ S then (if d₁ = d₂ then 1 else 0) else (if d₁ = d₂ then 1 else 0) - simple_graph_nonbacktracking_transition G d₁ d₂

noncomputable def bb (S : Set G.Dart) : G.Dart → ℝ := fun d => if d ∈ S then 0 else 1

noncomputable def hh (S : Set G.Dart) : G.Dart → ℝ := fun e => simple_graph_nonbacktracking_subset_hitting_time G S e

lemma hh_eq (S : Set G.Dart) : hh G S = (Mm G S)⁻¹.mulVec (bb G S) := rfl

lemma Mm_mulVec (S : Set G.Dart) (x : G.Dart → ℝ) (d : G.Dart) :
    (Mm G S).mulVec x d = if d ∈ S then x d else x d - ∑ d' : G.Dart, simple_graph_nonbacktracking_transition G d d' * x d' := by
  unfold Mm
  simp only [Matrix.mulVec, dotProduct]
  split_ifs with h
  · simp
  · simp [sub_mul, Finset.sum_sub_distrib]

theorem zero_of_mem (S : Set G.Dart) (e : G.Dart) (he : e ∈ S) :
    simple_graph_nonbacktracking_subset_hitting_time G S e = 0 := by
  change hh G S e = 0
  rw [hh_eq]
  by_cases hu : IsUnit (Mm G S).det
  · have h1 : (Mm G S).mulVec ((Mm G S)⁻¹.mulVec (bb G S)) = bb G S := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    have h2 := congrFun h1 e
    rw [Mm_mulVec, if_pos he] at h2
    rw [h2]; simp [bb, he]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu]; simp

end NbKemenyZero

theorem simple_graph_nonbacktracking_subset_hitting_time_eq_zero_of_mem {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set G.Dart) (e : G.Dart) (he : e ∈ S) :
    simple_graph_nonbacktracking_subset_hitting_time G S e = 0 := by
  exact NbKemenyZero.zero_of_mem G S e he
