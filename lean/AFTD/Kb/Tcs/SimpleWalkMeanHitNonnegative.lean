import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_mean_hit_nonnegative

Topic: graphs   Node: a9edaea04e05

Provenance: helper lemma. Directed hitting-time analysis for OP-2435, arXiv:2611.34295.

The rational hitting time between any two vertices of a connected finite graph is nonnegative.
-/

open Finset

theorem simple_walk_mean_hit_nonnegative {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (u t : V) :
    0 ≤ simple_walk_mean_hit G u t := by
  classical
  let H := fun x => simple_walk_mean_hit G x t
  letI : Nonempty V := ⟨u⟩
  obtain ⟨v, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset V) H Finset.univ_nonempty
  have hrec := simple_walk_mean_hit_dirichlet_rec G t hc
  have ht : H t = 0 := hrec.1
  suffices hv : v = t by
    have h := hmin u (mem_univ u)
    rwa [hv,ht] at h
  by_contra hne
  have hd := (hc v t).degree_pos_left hne
  have hdQ : 0 < (G.degree v : ℚ) := by exact_mod_cast hd
  have hsum : (G.degree v : ℚ)*H v ≤ ∑ y ∈ G.neighborFinset v, H y := by
    calc
      _ = ∑ y ∈ G.neighborFinset v, H v := by simp
      _ ≤ _ := Finset.sum_le_sum fun y _ => hmin y (mem_univ y)
  have h := hrec.2 v hne
  change (G.degree v : ℚ)*H v- _ = _ at h
  linarith only [h,hdQ,hsum]
