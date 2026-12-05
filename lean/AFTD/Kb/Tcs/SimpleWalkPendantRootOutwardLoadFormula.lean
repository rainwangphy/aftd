import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkPendantCoreLaplacian
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.GroundedLaplacianZeroSolution
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_pendant_root_outward_load_formula

Topic: graphs   Node: 0b89607c0ac7

Provenance: helper lemma. Finite line-coordinate reduction for the rooted pendant-path splice question OP-2995. The graph index is motivated by arXiv:2611.34295, Section 3. Experiment 51874.

Adding t positive pendant edges at the root increases the directed hitting time from the root to an original vertex by t times the original round-trip hitting time divided by the positive number of core edges.
-/

open Finset
namespace RootSpliceLoad
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def lap (f : V → ℚ) (x : V) := (G.degree x : ℚ)*f x - ∑ y ∈ G.neighborFinset x, f y

theorem lap_sum (f : V → ℚ) : ∑ x, lap G f x = 0 := by
  rw [show (∑ x, lap G f x) = (∑ x, (G.degree x : ℚ)*f x) -
        ∑ x, ∑ y ∈ G.neighborFinset x, f y by simp only [lap,sum_sub_distrib]]
  apply sub_eq_zero.mpr
  simp_rw [SimpleGraph.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  conv_rhs => arg 2; intro y; simp only [G.adj_comm y x]
  rw [← sum_filter,← SimpleGraph.neighborFinset_eq_filter,sum_const,
    SimpleGraph.card_neighborFinset_eq_degree,nsmul_eq_mul]

theorem full_hit (hc : G.Connected) (r x : V) : lap G (fun i => simple_walk_mean_hit G i r) x =
    (G.degree x : ℚ) - (if x=r then 2*(G.edgeFinset.card:ℚ) else 0) := by
  let H i := simple_walk_mean_hit G i r
  have hh (u : V) (hu : u ≠ r) : lap G H u = (G.degree u : ℚ) :=
    (simple_walk_mean_hit_dirichlet_rec G r hc).2 u hu
  by_cases hx : x=r
  · subst x
    have hsum := lap_sum G H
    have hl := sum_erase_add (univ : Finset V) (lap G H) (mem_univ r)
    have hd := sum_erase_add (univ : Finset V) (fun x => (G.degree x:ℚ)) (mem_univ r)
    have hdeg : (∑ x, (G.degree x:ℚ)) = 2*(G.edgeFinset.card:ℚ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hsame : (∑ x ∈ univ.erase r, lap G H x) = ∑ x ∈ univ.erase r, (G.degree x:ℚ) :=
      sum_congr rfl (fun x hx => hh x (mem_erase.mp hx).1)
    rw [hsame,hsum] at hl
    rw [hdeg] at hd
    change lap G H r = _
    rw [if_pos rfl]; linarith only [hl,hd]
  · simpa [hx] using hh x hx

theorem lap_add (f g : V → ℚ) (x : V) :
    lap G (fun y => f y+g y) x = lap G f x + lap G g x := by simp [lap, mul_add,sum_add_distrib]; ring
theorem lap_sub (f g : V → ℚ) (x : V) :
    lap G (fun y => f y-g y) x = lap G f x - lap G g x := by simp [lap, mul_sub,sum_sub_distrib]; ring
theorem lap_const (c : ℚ) (x : V) : lap G (fun _ => c) x = 0 := by simp [lap,nsmul_eq_mul]
theorem lap_scale (c : ℚ) (f : V → ℚ) (x : V) :
    lap G (fun y => c*f y) x = c*lap G f x := by simp [lap,← mul_sum]; ring
end RootSpliceLoad

open RootSpliceLoad

theorem simple_walk_pendant_root_outward_load_formula {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (r v : V) (t : ℕ)
    (ht : 0 < t) (hm : 0 < G.edgeFinset.card) :
    simple_walk_mean_hit (tree_attach_pendant_path t G r) (.inr r) (.inr v) =
      simple_walk_mean_hit G r v + (t:ℚ) / (G.edgeFinset.card:ℚ) *
        (simple_walk_mean_hit G r v + simple_walk_mean_hit G v r) := by
  classical
  let P x := simple_walk_mean_hit (tree_attach_pendant_path t G r) (.inr x) (.inr v)
  let H x y := simple_walk_mean_hit G x y
  let c := (t:ℚ)/(G.edgeFinset.card:ℚ)
  let diff x := H x v - H x r + H v r
  let err x := P x - (H x v + c * diff x)
  have hA := (tree_attach_pendant_path_geometry t G hc r).1
  have hP : P v = 0 := (simple_walk_mean_hit_dirichlet_rec (tree_attach_pendant_path t G r) (.inr v) hA).1
  have hH x : H x x = 0 := (simple_walk_mean_hit_dirichlet_rec G x hc).1
  have hz : ∀ u, err u = 0 := by
    apply grounded_laplacian_zero_solution G v err hc
    · simp [err,diff,hP,hH]
    · intro x hx
      change lap G err x = 0
      change lap G (fun y => P y - (H y v + c*(H y v - H y r + H v r))) x = 0
      simp only [lap_sub,lap_add,lap_scale,lap_const,add_zero]
      have hL : lap G P x = (G.degree x:ℚ)+(if x=r then 2*(t:ℚ) else 0) :=
        simple_walk_pendant_core_laplacian t G r v x ht hc hx
      have h1 : lap G (fun y => H y v) x = G.degree x := (simple_walk_mean_hit_dirichlet_rec G v hc).2 x hx
      have h2 := full_hit G hc r x
      change lap G (fun y => H y r) x = _ at h2
      rw [hL,h1,h2]
      by_cases hr : x=r <;> simp only [hr,if_true,if_false]
      · dsimp [c]
        field_simp [show (G.edgeFinset.card:ℚ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hm)] <;> ring
      · ring
  have he := hz r
  simp only [err,diff,hH,sub_zero] at he
  change P r = H r v+c*(H r v+H v r)
  linarith only [he]
