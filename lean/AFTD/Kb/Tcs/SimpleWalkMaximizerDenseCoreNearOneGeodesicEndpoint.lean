import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkNearMaximalGraphHasBridgeGeodesic
import AFTD.Kb.Tcs.SimpleWalkRoundedLollipopSharpQuinticLower
import AFTD.Kb.Tcs.GraphConcentratedComplementNearPath
import AFTD.Kb.Tcs.SimpleWalkCompetingGeodesicCorePositionBound
import AFTD.Kb.Tcs.GraphDenseVertexSetHasDiameterTwoMajority
import AFTD.Kb.Tcs.GraphNearLollipopGeodesicComplement
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# simple_walk_maximizer_dense_core_near_one_geodesic_endpoint

Topic: graphs   Node: ebdbd412a591

Provenance: helper lemma. Fixed-size path-complete structures, https://arxiv.org/html/2411.13439v1, section 4, studied here for the different hitting-time index in arXiv:2611.34295, section 3.

Any graph of order n≥1000000 that competes with every same-order lollipop contains a geodesic with only O(√n) nonbridge positions. All but O(√n) other vertices lie within O(√n) of one endpoint; the other endpoint starts the long handle.
-/

open Finset

private theorem endpointStabilityDensityRange (n p : ℕ) (hn : 100000 ≤ n)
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

theorem simple_walk_maximizer_dense_core_near_one_geodesic_endpoint (n : ℕ) (hn : 1000000 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hc : G.Connected)
    (hcomp : ∀ (p : ℕ) (r : Fin p), p ≤ n → simple_walk_hitting_time_index
      (tree_attach_pendant_path (n-p) (⊤ : SimpleGraph (Fin p)) r) ≤ simple_walk_hitting_time_index G) :
    let s := Nat.sqrt (1024*n)+1
    ∃ (p d : ℕ) (v : Fin (d+1) → Fin n) (B : Finset (Fin n)) (E : Finset ℕ)
      (z : Fin (d+1)), (z.val=0 ∨ z.val=d) ∧
      ((p:ℝ)-(1+Real.sqrt 21)/10*n)^2 ≤ 70*(n:ℝ) ∧ d+s+p=n+1 ∧
      (∀ i j, G.dist (v i) (v j)=Nat.dist i.val j.val) ∧ E.card ≤ 40*s+130 ∧
      (∀ i : Fin d, i.val∉E → G.IsBridge s(v i.castSucc,v i.succ)) ∧ B.card ≤ 20*s+62 ∧
      (∀ x, x∉univ.image v → x∉B → G.dist x (v z) ≤ 101*B.card+1055) := by
  classical
  let s := Nat.sqrt (1024*n)+1
  have hnear : ((51:ℝ)/3125+7*Real.sqrt 21/6250)*(n:ℝ)^5-(n:ℝ)^4 ≤ (simple_walk_hitting_time_index G:ℝ) := by
    obtain ⟨p,r,_,hpn,_,hh⟩ := simple_walk_rounded_lollipop_sharp_quintic_lower n (by omega)
    exact hh.trans (by exact_mod_cast hcomp p r hpn)
  obtain ⟨p,d,v,E,hsq,hsz,his,hE,hbridge,hp,hpn,hfit,hmx⟩ :=
    simple_walk_near_maximal_graph_has_bridge_geodesic n (by omega) G hc hnear
  change d+s+p=n+1 at hsz
  have hP : n+4 ≤ 4*p ∧ 4*p ≤ 3*n := endpointStabilityDensityRange n p (by omega) hsq
  let C := (univ.image v)ᶜ
  let r : Fin p := ⟨0,by omega⟩
  have hm : p.choose 2 ≤ G.edgeFinset.card := by omega
  obtain ⟨hsize,hM⟩ := graph_near_lollipop_geodesic_complement n p d s G hp hpn hm (by omega) v his
  change C.card+d+1=n at hsize
  have hs1 : 1 ≤ s := by dsimp only [s]; omega
  have hpc : n ≤ 5*C.card := by omega
  have hpos : 0 < C.card := by omega
  obtain ⟨B,hBC,hB,hK⟩ := graph_dense_vertex_set_has_diameter_two_majority G C
  have hb : B.card ≤ 20*s+62 := by
    have hns := Nat.mul_le_mul_right s hpc
    have hBound : C.card*B.card ≤ C.card*(20*s+62) := by
      change (∑ x∈C, ∑ y∈C, if x≠y ∧ ¬G.Adj x y then 1 else 0) ≤ 2*n*s+6*n at hM
      nlinarith only [hB,hM,hpc,hns]
    exact Nat.le_of_mul_le_mul_left hBound hpos
  have cover (x : Fin n) (hx : x∉univ.image v) : x∈C\B ∨ x∈B := by
    by_cases he : x∈B
    · exact Or.inr he
    · exact Or.inl (mem_sdiff.mpr ⟨mem_compl.mpr hx,he⟩)
  obtain ⟨j,hclose,hR⟩ := graph_concentrated_complement_near_path n d G hc v (C\B) B cover hK
  have hdense : (n:ℚ)^2 ≤ 32*(G.edgeFinset.card:ℚ) := by
    have h := hP.1
    have h' : (n:ℚ)+4 ≤ 4*(p:ℚ) := by exact_mod_cast h
    have hp1 : (n:ℚ)/4 ≤ (p:ℚ)-1 := by linarith only [h']
    have hp2 : (n:ℚ)/4 ≤ (p:ℚ) := by linarith only [h']
    have he : (p.choose 2:ℚ) ≤ G.edgeFinset.card := by exact_mod_cast hm
    rw [Nat.cast_choose_two] at he
    have hh := mul_le_mul hp2 hp1 (by positivity) (by positivity)
    linarith only [he,hh]
  have hsd : n ≤ 5*d := by
    have hs0 := Nat.sqrt_le' (1024*n)
    have hl : 20*Nat.sqrt (1024*n) ≤ n := by
      by_contra! h
      have hlt := Nat.mul_self_lt_mul_self h
      nlinarith only [hs0,hlt,Nat.mul_le_mul_right n hn]
    dsimp only [s] at hsz
    omega
  have hh := simple_walk_competing_geodesic_core_position_bound n p (n-p) d G hc r (by omega)
    (by omega) hmx hdense v j his hpc hsd (hcomp p r hpn) (2*(B.card:ℚ)+5) hR
  have hmin : min j.val (d-j.val) ≤ 800+50*(2*B.card+5) := by
    have hq : ((min j.val (d-j.val):ℕ):ℚ) ≤ 800+50*(2*(B.card:ℚ)+5) := by
      simpa only [Nat.cast_min,Nat.cast_sub (show j.val ≤ d by have := j.isLt; omega)] using hh
    exact_mod_cast hq
  let z : Fin (d+1) := if j.val ≤ d-j.val then 0 else Fin.last d
  have hz : z.val=0 ∨ z.val=d := by dsimp only [z]; split_ifs <;> simp
  have dist : G.dist (v j) (v z) ≤ 800+50*(2*B.card+5) := by
    rw [his]
    by_cases he : j.val ≤ d-j.val
    · simpa only [z,if_pos he,Fin.val_zero,Nat.dist_zero_right,min_eq_left he] using hmin
    · have hd : j.val ≤ d := by have := j.isLt; omega
      simpa only [z,if_neg he,Fin.val_last,Nat.dist_eq_sub_of_le hd,min_eq_right (by omega : d-j.val ≤ j.val)] using hmin
  refine ⟨p,d,v,B,E,z,hz,hsq,hsz,his,hE,hbridge,hb,?_⟩
  intro x hx hb'
  have h₁ := hclose x ((cover x hx).resolve_right hb')
  have h₂ := hc.dist_triangle (u:=x) (v:=v j) (w:=v z)
  omega
