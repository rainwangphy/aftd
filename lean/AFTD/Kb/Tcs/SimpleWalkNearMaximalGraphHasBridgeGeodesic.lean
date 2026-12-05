import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkNearMaximalIndexEdgeStability
import AFTD.Kb.Tcs.GraphNearLollipopGeodesicMostEdgesBridges
import AFTD.Kb.Tcs.SimpleWalkNearMaximalIndexDiameterPenalty
import AFTD.Kb.Tcs.SimpleGraphExistsGeodesicVertexFamily
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# simple_walk_near_maximal_graph_has_bridge_geodesic

Topic: graphs   Node: 0469435e989e

Provenance: helper lemma. Near-extremal graph structure for OP-2435, arXiv:2611.34295, section 3, and the fixed-size distance comparison in https://arxiv.org/html/2411.13439v1, section 4.

Every graph of order n≥100000 with index at least cn⁵−n⁴ has an isometric path of length (1−(1+sqrt(21))/10)n up to O(sqrt n). All but O(sqrt n) edges on this path are bridges, with explicit constants and witness sets.
-/

open Finset

private theorem bridgeStabilityDensityRange (n p : ℕ) (hn : 100000 ≤ n)
    (hsq : ((p:ℝ)-(1+Real.sqrt 21)/10*n)^2 ≤ 70*(n:ℝ)) :
    n+4 ≤ 4*p ∧ 4*p ≤ 3*n := by
  let a := (1+Real.sqrt 21)/10
  let N : ℝ := n
  let P : ℝ := p
  have hN : 100000 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hpos : 0 ≤ N := by positivity
  have hroot := Real.sq_sqrt (show (0:ℝ) ≤ 21 by norm_num)
  have hroot' := Real.sqrt_nonneg (21:ℝ)
  have ha₁ : (1:ℝ)/2 ≤ a := by dsimp [a]; nlinarith only [hroot,hroot']
  have ha₂ : a ≤ (3:ℝ)/5 := by dsimp [a]; nlinarith only [hroot,hroot']
  have hlow := mul_le_mul_of_nonneg_right ha₁ hpos
  have hupp := mul_le_mul_of_nonneg_right ha₂ hpos
  have hwide : 70*N ≤ (N/10)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hN) hpos,hpos]
  change (P-a*N)^2 ≤ 70*N at hsq
  have hdiff : |P-a*N| ≤ N/10 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]; exact hsq.trans hwide
  obtain ⟨h₁,h₂⟩ := abs_le.mp hdiff
  have hpn : N+4 ≤ 4*P := by linarith only [h₁,hlow,hN]
  have hnp : 4*P ≤ 3*N := by linarith only [h₂,hupp,hN]
  dsimp only [N,P] at hpn hnp
  exact ⟨by exact_mod_cast hpn,by exact_mod_cast hnp⟩

theorem simple_walk_near_maximal_graph_has_bridge_geodesic (n : ℕ) (hn : 100000 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hc : G.Connected)
    (hnear : ((51:ℝ)/3125+7*Real.sqrt 21/6250)*(n:ℝ)^5-(n:ℝ)^4 ≤ (simple_walk_hitting_time_index G:ℝ)) :
    let s := Nat.sqrt (1024*n)+1
    ∃ (p d : ℕ) (v : Fin (d+1) → Fin n) (E : Finset ℕ),
      ((p:ℝ)-(1+Real.sqrt 21)/10*n)^2 ≤ 70*(n:ℝ) ∧ d+s+p=n+1 ∧
      (∀ i j, G.dist (v i) (v j)=Nat.dist i.val j.val) ∧ E.card ≤ 40*s+130 ∧
      (∀ i : Fin d, i.val∉E → G.IsBridge s(v i.castSucc,v i.succ)) ∧
      1≤p ∧ p≤n ∧ p.choose 2+(n-p)≤G.edgeFinset.card ∧ G.edgeFinset.card≤p.choose 2+n := by
  classical
  let s := Nat.sqrt (1024*n)+1
  obtain ⟨p,hp,hpn,hfit,hmx,hsq,_⟩ := simple_walk_near_maximal_index_edge_stability n (by omega) G hc hnear
  obtain ⟨hlo,hhi⟩ := bridgeStabilityDensityRange n p hn hsq
  let t := n-p
  have hnt : n=p+t := by dsimp only [t]; omega
  have hs₀ := Nat.sqrt_le' (1024*n)
  have hs₁ : 1024*n < s^2 := Nat.lt_succ_sqrt' _
  have hs : s ≤ t := by
    by_contra! h
    have hb : n ≤ 4*Nat.sqrt (1024*n) := by dsimp only [s] at h; omega
    have hsq' := Nat.mul_le_mul hb hb
    nlinarith only [hs₀,hsq',Nat.mul_le_mul_right n hn,hn]
  let d := t-s+1
  have he : p.choose 2 ≤ G.edgeFinset.card := by omega
  have far : ∃ x y : Fin n, d < G.dist x y := by
    by_contra! short
    have hh := simple_walk_near_maximal_index_diameter_penalty n p t s G hc hp hnt hfit hmx hs short hnear
    have hp' : (n:ℝ)/4 ≤ (p:ℝ)-1 := by
      have h : (n:ℝ)+4 ≤ 4*(p:ℝ) := by exact_mod_cast hlo
      linarith only [h]
    have hpp : (n:ℝ)/4 ≤ p := by linarith only [hp']
    have he' : (p.choose 2:ℝ) ≤ G.edgeFinset.card := by exact_mod_cast he
    rw [Nat.cast_choose_two] at he'
    have h0 : (0:ℝ) ≤ n/4 := by positivity
    have hh₁ := mul_le_mul hpp hp' h0 (by positivity : 0 ≤ (p:ℝ))
    have hm : (n:ℝ)^2/32 ≤ G.edgeFinset.card := by linarith only [he',hh₁]
    have hh₂ := mul_le_mul hm hp' h0 (Nat.cast_nonneg G.edgeFinset.card)
    have hsR : 1024*(n:ℝ) < (s:ℝ)^2 := by exact_mod_cast hs₁
    have hpN : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hprod := mul_le_mul_of_nonneg_right hh₂ (show 0 ≤ (s:ℝ)^2 by positivity)
    have hhigh := mul_lt_mul_of_pos_left hsR (show 0 < (n:ℝ)^3/128 by positivity)
    have hnn : 0 ≤ (G.edgeFinset.card:ℝ)*((p:ℝ)-1)*s :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg G.edgeFinset.card) (h0.trans hp')) (Nat.cast_nonneg s)
    nlinarith only [hh,hprod,hhigh,hnn,pow_pos hpN 4]
  obtain ⟨x,y,hxy⟩ := far
  obtain ⟨f,_,_,hgeo⟩ := simple_graph_exists_geodesic_vertex_family G (rfl : G.dist x y=_) (hc x y)
  let v : Fin (d+1) → Fin n := fun i => f i.val
  have his (i j : Fin (d+1)) : G.dist (v i) (v j)=Nat.dist i.val j.val :=
    hgeo _ _ (by have := i.isLt; omega) (by have := j.isLt; omega)
  have hsz : d+s+p=n+1 := by dsimp only [d]; omega
  have hdense : n ≤ 5*(n-(d+1)) := by omega
  obtain ⟨E,hE,hB⟩ := graph_near_lollipop_geodesic_most_edges_bridges n p d s G hc hp hpn he (by omega)
    v his hdense (by omega)
  exact ⟨p,d,v,E,hsq,hsz,his,hE,hB,hp,hpn,hfit,hmx⟩
