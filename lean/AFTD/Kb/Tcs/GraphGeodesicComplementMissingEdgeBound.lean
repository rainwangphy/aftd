import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGeodesicCommonNeighborAtMostThree

/-!
# graph_geodesic_complement_missing_edge_bound

Topic: graphs   Node: 18eac17acd10

Provenance: helper lemma. Near-extremal graph structure for OP-2435, arXiv:2611.34295, section 3, and the fixed-size distance comparison in https://arxiv.org/html/2411.13439v1, section 4.

Outside an isometric d-edge path on n vertices, the number of ordered missing off-diagonal edges in the complement C plus twice the total edge count is at most |C|(|C|−1)+6n. Count each row against the path, where it has at most three neighbors.
-/

open Finset

theorem graph_geodesic_complement_missing_edge_bound (n d : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin (d+1) → Fin n)
    (hgeo : ∀ i j, G.dist (v i) (v j)=Nat.dist i.val j.val) :
    let C := (univ.image v)ᶜ
    (∑ x∈C, ∑ y∈C, if x≠y ∧ ¬G.Adj x y then 1 else 0) + 2*G.edgeFinset.card ≤
      C.card*(C.card-1) + 6*n := by
  classical
  let P := univ.image v
  let C := Pᶜ
  let A (x y : Fin n) : ℕ := if G.Adj x y then 1 else 0
  let B (x y : Fin n) : ℕ := if x≠y ∧ ¬G.Adj x y then 1 else 0
  let mass := fun (S T : Finset (Fin n)) => ∑ x∈S, ∑ y∈T, A x y
  have inj : Function.Injective v := by
    intro i j hh
    have h := hgeo i j
    rw [hh,SimpleGraph.dist_self] at h
    exact Fin.ext (Nat.eq_of_dist_eq_zero h.symm)
  have row (x : Fin n) : (∑ y∈P, A x y) ≤ 3 := by
    unfold P
    rw [sum_image (by intro i _ j _ he; exact inj he)]
    simpa only [A,sum_boole,Nat.cast_id] using graph_geodesic_common_neighbor_at_most_three G d v hgeo x
  have cap : mass univ P ≤ 3*n := by
    have h := sum_le_sum (s := univ) (fun x _ => row x)
    simpa only [mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm n 3] using h
  have symm (S T : Finset (Fin n)) : mass S T=mass T S := by
    unfold mass
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    dsimp only [A]
    simp only [G.adj_comm y x]
  have sub : mass C P ≤ mass univ P := sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun _ _ _ => Nat.zero_le _)
  have split (S : Finset (Fin n)) : mass P S+mass C S=mass univ S :=
    P.sum_add_sum_compl (fun x => ∑ y∈S, A x y)
  have total : mass univ univ = 2*G.edgeFinset.card := by
    simp only [mass,A,← SimpleGraph.degree_eq_sum_if_adj,Nat.cast_id,G.sum_degrees_eq_twice_card_edges]
  have miss (x : Fin n) (hx : x∈C) :
      (∑ y∈C, B x y)+(∑ y∈C, A x y)=C.card-1 := by
    have hterm (y : Fin n) : B x y+A x y = if y=x then 0 else 1 := by
      by_cases he : y=x
      · subst y; simp [A,B]
      · by_cases ha : G.Adj x y <;> simp [A,B,he,Ne.symm he,ha]
    rw [← sum_add_distrib]
    simp_rw [hterm]
    rw [← sum_erase_add C (fun y => if y=x then (0:ℕ) else 1) hx]
    simp only [ite_true,add_zero]
    calc
      _ = ∑ _y∈C.erase x, (1:ℕ) := sum_congr rfl (fun y hy => if_neg (mem_erase.mp hy).1)
      _ = _ := by simp [hx]
  have totmiss := sum_congr (show C=C from rfl) miss
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at totmiss
  change (∑ x∈C, ∑ y∈C, B x y) + mass C C = C.card*(C.card-1) at totmiss
  change (∑ x∈C, ∑ y∈C, B x y) + 2*G.edgeFinset.card ≤ C.card*(C.card-1) + 6*n
  have h1 := split univ
  have h2 := split C
  rw [symm P univ,symm C univ] at h1
  rw [symm P C] at h2
  omega
