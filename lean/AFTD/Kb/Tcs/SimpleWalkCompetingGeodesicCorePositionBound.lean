import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGeodesicCoreLocationDistancePenalty
import AFTD.Kb.Tcs.SimpleWalkLollipopLeadingLowerBound
import AFTD.Kb.Tcs.SimpleWalkMeanHitLeVolumeMulDist
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M

/-!
# simple_walk_competing_geodesic_core_position_bound

Topic: graphs   Node: ed31b2c85849

Provenance: helper lemma. Fixed-size path-complete structures, https://arxiv.org/html/2411.13439v1, section 4, studied here for the different hitting-time index in arXiv:2611.34295, section 3.

For a graph competing with its density-matched lollipop and a sufficiently long geodesic with a macroscopic complement, an attachment with average projection cost at most R can only be within 800+50R of a geodesic endpoint.
-/

open Finset

private theorem locationPolynomialMonotone (n d t : ℕ) (hd : d≤t) (ht : t≤n) :
    let U := fun k : ℕ => (k:ℚ)*(k+1)*((n:ℚ)-(2*k+1)/3)
    U d ≤ U t := by
  let U := fun k : ℕ => (k:ℚ)*(k+1)*((n:ℚ)-(2*k+1)/3)
  change U d≤U t
  revert ht
  induction t, hd using Nat.le_induction with
  | base => intro; rfl
  | succ k _ ih =>
    intro hk
    apply (ih (by omega)).trans
    have hh : 0≤(n:ℚ)-((k:ℚ)+1) := sub_nonneg.mpr (by exact_mod_cast hk)
    have hmul := mul_nonneg (show 0 ≤ (k:ℚ)+1 by positivity) hh
    dsimp only [U]; push_cast
    linarith only [hmul]

private theorem simple_walk_index_le_edges_mul_ordered_dist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) :
    simple_walk_hitting_time_index G ≤ (G.edgeFinset.card : ℚ)*(∑ x : V, ∑ y : V, (G.dist x y : ℚ)) := by
  have hp (x y : V) : max (simple_walk_mean_hit G x y) (simple_walk_mean_hit G y x) ≤
      2*(G.edgeFinset.card : ℚ)*(G.dist x y : ℚ) := by
    apply max_le (simple_walk_mean_hit_le_volume_mul_dist G hc x y)
    rw [SimpleGraph.dist_comm (G := G) (u := x) (v := y)]
    exact simple_walk_mean_hit_le_volume_mul_dist G hc y x
  have hs := sum_le_sum (s := (univ : Finset V)) (fun x _ =>
    sum_le_sum (s := (univ : Finset V)) (fun y _ => hp x y))
  simp only [← Finset.mul_sum] at hs
  unfold simple_walk_hitting_time_index; linarith only [hs]

theorem simple_walk_competing_geodesic_core_position_bound (n p t d : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hc : G.Connected) (r : Fin p) (hnt : n=p+t) (hdt : d≤t)
    (hmx : G.edgeFinset.card≤p.choose 2+n) (hdense : (n:ℚ)^2≤32*(G.edgeFinset.card:ℚ))
    (v : Fin (d+1) → Fin n) (j : Fin (d+1))
    (hgeo : ∀ i k, G.dist (v i) (v k)=Nat.dist i.val k.val)
    (hsize : n≤5*(univ.image v)ᶜ.card) (hsize' : n≤5*d)
    (hcomp : simple_walk_hitting_time_index (tree_attach_pendant_path t (⊤ : SimpleGraph (Fin p)) r)
      ≤ simple_walk_hitting_time_index G)
    (R : ℚ) (hR : (∑ x∈(univ.image v)ᶜ,(G.dist x (v j):ℚ))≤(n:ℚ)*R) :
    (min j.val (d-j.val):ℚ) ≤ 800+50*R := by
  classical
  let N : ℚ := n
  let P : ℚ := p
  let T : ℚ := t
  let D : ℚ := d
  let J : ℚ := j.val
  let m : ℚ := G.edgeFinset.card
  let m₀ : ℚ := p.choose 2
  let C := (univ.image v)ᶜ
  let c : ℚ := C.card
  let M := ∑ x∈C,(G.dist x (v j):ℚ)
  let S := ∑ x : Fin n, ∑ y : Fin n,(G.dist x y:ℚ)
  let E := P*T*(T+1)+T*(T^2-1)/3
  let U := D*(D+1)*(D+2)/3+c*D*(D+1)
  have hN : 0<N := by dsimp only [N]; exact_mod_cast (show 0<n by have h := r.isLt; omega)
  have hnt' : N=P+T := by dsimp only [N,P,T]; exact_mod_cast hnt
  have hinj : Function.Injective v := by
    intro i k he
    have h := hgeo i k
    rw [he,SimpleGraph.dist_self] at h
    exact Fin.ext (Nat.eq_of_dist_eq_zero h.symm)
  have hcard := card_add_card_compl (univ.image v)
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin,Fintype.card_fin] at hcard
  have hcn : D+1+c=N := by dsimp only [D,c,C,N]; exact_mod_cast hcard
  have hU : U≤E := by
    have h := locationPolynomialMonotone n d t hdt (by omega)
    change D*(D+1)*(N-(2*D+1)/3)≤T*(T+1)*(N-(2*T+1)/3) at h
    have hc' : c=N-D-1 := by linarith only [hcn]
    dsimp only [U,E]; rw [hc']; rw [hnt'] at h ⊢; linarith only [h]
  have he : E≤N^3 := by
    have h1 := mul_le_mul_of_nonneg_left (show T+1≤N by
      have hP : 1≤P := by dsimp only [P]; exact_mod_cast (show 1≤p by have := r.isLt; omega)
      linarith only [hnt',hP]) (show 0≤P*T by positivity)
    have h2 := mul_nonneg (sq_nonneg T) (show 0≤P by positivity)
    dsimp only [E]; rw [hnt'] at h1 ⊢
    nlinarith only [h1,h2,show 0≤P^3 by positivity,show 0≤P^2*T by positivity,
      show 0≤T^3 by positivity,show 0≤T by positivity]
  have hE : 0≤E := by
    by_cases h : t=0
    · subst t; simp [E,T]
    · have ht : 1≤T := by dsimp only [T]; exact_mod_cast (show 1≤t by omega)
      dsimp only [E]
      have h0 : 0≤T^2-1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0≤T+1 by positivity)]
      positivity
  have hdiff : m-m₀≤N := by
    have h : m ≤ m₀+N := by dsimp only [m,m₀,N]; exact_mod_cast hmx
    linarith only [h]
  have hslack : (m-m₀)*E ≤ N^4 := by
    have hl := mul_le_mul_of_nonneg_right hdiff hE
    have hu := mul_le_mul_of_nonneg_left he hN.le
    linarith only [hl,hu]
  have hlow := (simple_walk_lollipop_leading_lower_bound p t r).trans hcomp
  have hupp := simple_walk_index_le_edges_mul_ordered_dist G hc
  change m₀*E ≤ _ at hlow
  change _ ≤ m*S at hupp
  have hdist := graph_geodesic_core_location_distance_penalty n d G hc v j hgeo
  change S+2*c*J*(D-J) ≤ U+2*N*M at hdist
  change M≤N*R at hR
  have hm : 0 < m := by
    change N^2≤32*m at hdense
    nlinarith only [hdense,pow_pos hN 2]
  have hh := mul_le_mul_of_nonneg_left hdist hm.le
  have hU' := mul_le_mul_of_nonneg_left hU hm.le
  have hR' := mul_le_mul_of_nonneg_left hR (show 0≤2*m*N by positivity)
  change N^2≤32*m at hdense
  have hmN := mul_le_mul_of_nonneg_right hdense (sq_nonneg N)
  have hcoef : 2*c*J*(D-J) ≤ (32+2*R)*N^2 := by
    refine le_of_mul_le_mul_left (a:=m) ?_ hm
    linarith only [hmN,hh,hU',hR',hslack,hlow,hupp]
  let a := min J (D-J)
  have hJ : J≤D := by dsimp only [J,D]; exact_mod_cast (show j.val≤d by have := j.isLt; omega)
  have ha : 0≤a := le_min (by positivity) (sub_nonneg.mpr hJ)
  have hjprod : a*D ≤ 2*J*(D-J) := by
    rcases le_total J (D-J) with h|h
    · rw [show a=J from min_eq_left h]
      nlinarith only [mul_nonneg (show 0≤J by positivity) (sub_nonneg.mpr h)]
    · rw [show a=D-J from min_eq_right h]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hJ) (sub_nonneg.mpr h)]
  have hc0 : N/5≤c := by
    have h : N≤5*c := by dsimp only [N,c,C]; exact_mod_cast hsize
    linarith only [h]
  have hd0 : N/5≤D := by
    have h : N≤5*D := by dsimp only [N,D]; exact_mod_cast hsize'
    linarith only [h]
  have hp1 := mul_le_mul hc0 hd0 (by positivity) (show 0≤c by positivity)
  have hp2 := mul_le_mul_of_nonneg_right hp1 ha
  have hp3 := mul_le_mul_of_nonneg_left hjprod (show 0≤c by positivity)
  have bound : a ≤ 800+50*R := by
    refine le_of_mul_le_mul_left (a:=N^2) ?_ (pow_pos hN 2)
    linarith only [hp2,hp3,hcoef]
  simpa only [a,J,D,Nat.cast_min,Nat.cast_sub (show j.val≤d by have := j.isLt; omega)] using bound
