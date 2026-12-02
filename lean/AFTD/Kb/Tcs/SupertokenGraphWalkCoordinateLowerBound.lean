import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_graph_walk_coordinate_lower_bound

Topic: graphs   Node: 4bfd40dfae89

Provenance: helper lemma. Structural reduction for the odd-cycle diameter conjecture, arXiv:2611.06275, Conjecture 4.5 (OP-1169).

Every supertoken walk has length at least the sum of the labelled coordinate distances in the connected base graph.
-/

open Finset SimpleGraph

theorem supertoken_graph_walk_coordinate_lower_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected) {k s : ℕ}
    {x y : {f : Fin k → V // ∀ v, (Finset.univ.filter (fun i => f i = v)).card ≤ s}}
    (p : (supertoken_graph G k s).Walk x y) : ∑ i, G.dist (x.val i) (y.val i) ≤ p.length := by
  classical
  induction p with
  | nil => simp
  | @cons z t w ad path ih =>
    obtain ⟨i,hi,same⟩ := ad
    have step : G.dist (z.val i) (w.val i) ≤ G.dist (t.val i) (w.val i)+1 := by
      have triangle := hG.dist_triangle (u := z.val i) (v := t.val i) (w := w.val i)
      rw [dist_eq_one_iff_adj.mpr hi] at triangle
      omega
    have e : ∑ j ∈ univ.erase i, G.dist (z.val j) (w.val j) =
        ∑ j ∈ univ.erase i, G.dist (t.val j) (w.val j) :=
      sum_congr rfl fun j hj => by rw [same j (ne_of_mem_erase hj)]
    have decomp (f : Fin k→ℕ) : (∑ j, f j) = (∑ j ∈ univ.erase i, f j)+f i :=
      (sum_erase_add _ f (mem_univ i)).symm
    rw [decomp (fun j => G.dist (t.val j) (w.val j))] at ih
    rw [decomp (fun j => G.dist (z.val j) (w.val j)),e]
    change _ ≤ path.length+1
    omega
