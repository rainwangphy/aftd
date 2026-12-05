import AFTD.Prelude
import AFTD.Kb.Tcs.TreeTwoPointHullCard

/-!
# terminal_neighbor_path_contained_in_other_terminal_path

Topic: graphs   Node: 794e586118e2

Provenance: helper lemma. Nearest-one anchored hull bridge for the reconstruction question in arXiv:2612.02091v1, Conjecture 4.4.

In a finite tree, the edge from a terminal to its neighbor lies on the path from that terminal to any other terminal. Consequently every vertex on the first edge lies in the path to some terminal in any nonempty subset excluding the anchor.
-/

open SimpleGraph in
private theorem terminal_neighbor_path_contained_in_other_terminal_path_dist_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.Connected)
    (u x v : V) (hdeg : G.degree u = 1) (hx : G.Adj u x) (huv : u ≠ v) :
    G.dist u v = G.dist x v + 1 := by
  obtain ⟨p, hp, hlen⟩ := (ht u v).exists_path_of_dist
  have hnil : ¬ p.Nil := fun hn => huv (hp.nil_iff_eq.mp hn)
  cases p with
  | nil => exact (hnil Walk.Nil.nil).elim
  | cons hadj p' =>
    obtain ⟨w, -, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
    have h_eq : _ = x := (hu_uniq _ hadj).trans (hu_uniq x hx).symm
    rcases h_eq
    have hle1 : G.dist x v ≤ p'.length := G.dist_le p'
    have hlen' : (Walk.cons hadj p').length = p'.length + 1 := Walk.length_cons hadj p'
    rw [hlen'] at hlen
    have hle2 : G.dist u v ≤ G.dist u x + G.dist x v := ht.dist_triangle
    have hux : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hx
    rw [hux] at hle2
    omega

open Finset SimpleGraph in
theorem terminal_neighbor_path_contained_in_other_terminal_path {v q : ℕ}
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (i : Fin q) (x : Fin v)
    (hleaf : G.degree (t i) = 1) (hx : G.Adj (t i) x)
    (S : Finset (Fin q)) (hi : i ∉ S) (hS : S.Nonempty)
    (z : Fin v)
    (hz : G.dist (t i) z + G.dist z x = G.dist (t i) x) :
    ∃ j ∈ S, G.dist (t i) z + G.dist z (t j) = G.dist (t i) (t j) := by
  have htx : G.dist (t i) x = 1 := dist_eq_one_iff_adj.mpr hx
  rw [htx] at hz
  have hz_cases : z = t i ∨ z = x := by
    have : G.dist (t i) z = 0 ∨ G.dist z x = 0 := by omega
    rcases this with h | h
    · left
      exact (ht.connected.dist_eq_zero_iff.mp h).symm
    · right
      exact ht.connected.dist_eq_zero_iff.mp h
  obtain ⟨j, hj⟩ := hS
  have hne : t i ≠ t j := by
    intro h
    have heq : i = j := t.injective h
    subst heq
    exact hi hj
  refine ⟨j, hj, ?_⟩
  rcases hz_cases with hz1 | hz2
  · rw [hz1]
    simp
  · rw [hz2]
    have hdist := terminal_neighbor_path_contained_in_other_terminal_path_dist_leaf G ht.connected (t i) x (t j) hleaf hx hne
    rw [htx]
    omega
