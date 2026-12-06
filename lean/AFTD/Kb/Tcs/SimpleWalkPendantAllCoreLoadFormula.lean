import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkPendantRootOutwardLoadFormula
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkPendantCoreLaplacian
import AFTD.Kb.Tcs.GroundedLaplacianZeroSolution
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry

/-!
# simple_walk_pendant_all_core_load_formula

Topic: graphs   Node: 295dbfc5e59f

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

For any connected core with m positive edges, attaching a positive path of length t at r changes the directed hit from core vertex u to v by (t/m)(H(u,v)−H(u,r)+H(v,r)).
-/

open Finset RootSpliceLoad

theorem simple_walk_pendant_all_core_load_formula {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (r u v : V) (t : ℕ) (ht : 0 < t)
    (hm : 0 < G.edgeFinset.card) :
    simple_walk_mean_hit (tree_attach_pendant_path t G r) (.inr u) (.inr v) =
      simple_walk_mean_hit G u v + (t:ℚ)/(G.edgeFinset.card:ℚ)*
        (simple_walk_mean_hit G u v-simple_walk_mean_hit G u r+simple_walk_mean_hit G v r) := by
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
  have he := hz u
  change P u = H u v+c*(H u v-H u r+H v r)
  dsimp only [err,diff] at he; linarith only [he]
