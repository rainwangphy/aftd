import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGeodesicComplementMissingEdgeBound

/-!
# graph_near_lollipop_geodesic_complement

Topic: graphs   Node: ef3bad5fe9af

Provenance: helper lemma. Near-extremal graph structure for OP-2435, arXiv:2611.34295, section 3, and the fixed-size distance comparison in https://arxiv.org/html/2411.13439v1, section 4.

If binom(p,2)≤m and an isometric path leaves at most p+s vertices, its complement misses at most 2ns+6n ordered edges.
-/

open Finset

theorem graph_near_lollipop_geodesic_complement (n p d s : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hp : 1 ≤ p) (hpn : p ≤ n) (hm : p.choose 2 ≤ G.edgeFinset.card)
    (hd : n ≤ p+d+1+s) (v : Fin (d+1) → Fin n)
    (hgeo : ∀ i j, G.dist (v i) (v j)=Nat.dist i.val j.val) :
    let C := (univ.image v)ᶜ
    C.card+d+1=n ∧
      (∑ x∈C, ∑ y∈C, if x≠y ∧ ¬G.Adj x y then 1 else 0) ≤ 2*n*s+6*n := by
  classical
  let P := univ.image v
  let C := Pᶜ
  have inj : Function.Injective v := by
    intro i j hij
    have h := hgeo i j
    rw [hij,SimpleGraph.dist_self] at h
    exact Fin.ext (Nat.eq_of_dist_eq_zero h.symm)
  have hpc : P.card=d+1 := by simp [P,card_image_of_injective _ inj]
  have hsum := Finset.card_add_card_compl P
  have hsize : C.card+d+1=n := by
    change P.card+C.card=Fintype.card (Fin n) at hsum
    rw [Fintype.card_fin,hpc] at hsum
    omega
  refine ⟨hsize,?_⟩
  have hb := graph_geodesic_complement_missing_edge_bound n d G v hgeo
  let loss := ∑ x∈C, ∑ y∈C, if x≠y ∧ ¬G.Adj x y then 1 else 0
  change loss+2*G.edgeFinset.card ≤ C.card*(C.card-1)+6*n at hb
  change loss ≤ 2*n*s+6*n
  have hM : (p:ℚ)*((p:ℚ)-1) ≤ 2*(G.edgeFinset.card:ℚ) := by
    have h : (p.choose 2:ℚ) ≤ (G.edgeFinset.card:ℚ) := by exact_mod_cast hm
    rw [Nat.cast_choose_two] at h
    linarith only [h]
  by_cases hzero : C.card=0
  · rw [hzero,zero_mul] at hb; omega
  have hn1 : 1 ≤ C.card := by omega
  have hB : (loss:ℚ)+2*(G.edgeFinset.card:ℚ) ≤ (C.card:ℚ)*((C.card:ℚ)-1)+6*(n:ℚ) := by
    have h : (loss:ℚ)+2*(G.edgeFinset.card:ℚ) ≤ (C.card:ℚ)*((C.card-1:ℕ):ℚ)+6*(n:ℚ) := by exact_mod_cast hb
    simpa only [Nat.cast_sub hn1,Nat.cast_one] using h
  have hout : (C.card:ℚ)-(p:ℚ) ≤ s := by
    have h : (C.card:ℚ) ≤ (p:ℚ)+s := by exact_mod_cast (show C.card ≤ p+s by omega)
    linarith only [h]
  have hc : (C.card:ℚ)+(p:ℚ)-1 ≤ 2*(n:ℚ) := by
    have h : (C.card:ℚ)+(p:ℚ) ≤ 2*(n:ℚ) := by exact_mod_cast (show C.card+p ≤ 2*n by omega)
    linarith only [h]
  have hnon : 0 ≤ (C.card:ℚ)+(p:ℚ)-1 := by
    have h : (1:ℚ) ≤ p := by exact_mod_cast hp
    linarith only [h,show 0 ≤ (C.card:ℚ) by positivity]
  have hprod := mul_le_mul hout hc hnon (show 0 ≤ (s:ℚ) by positivity)
  have h : (loss:ℚ) ≤ 2*(n:ℚ)*s+6*n := by linarith only [hprod,hB,hM]
  exact_mod_cast h
