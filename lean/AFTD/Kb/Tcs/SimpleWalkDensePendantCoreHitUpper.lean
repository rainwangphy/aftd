import AFTD.Prelude
import AFTD.Kb.Tcs.GroundedLaplacianNonnegativeSolution
import AFTD.Kb.Tcs.SimpleWalkPendantCoreLaplacian
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_dense_pendant_core_hit_upper

Topic: graphs   Node: 9c64c267bba9

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

With a length-t pendant path on a core of p≥16 vertices, t≤2p and each vertex missing at most q≤p/4 neighbors, every directed core-to-core hitting time is at most p+4q+22.
-/

open Finset

private theorem loadedCoreBarrier (p t q : ℕ) (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (r x y : Fin p) (hc : G.Connected)
    (hp : 16 ≤ p) (htp : t ≤ 2*p) (hq : 4*q ≤ p)
    (hdeg : ∀ v, p ≤ G.degree v+q+1) (H : Fin p → ℚ) (hy0 : H y=0)
    (hload : ∀ z, z≠y → (G.degree z:ℚ)*H z-(∑ v∈G.neighborFinset z,H v)=
      (G.degree z:ℚ)+(if z=r then 2*(t:ℚ) else 0)) :
    H x ≤ (p:ℚ)+4*q+22 := by
  classical
  let bad := fun v : Fin p => v≠y ∧ ¬G.Adj v y
  let B : ℚ := p+4*q+10
  let J := fun v : Fin p => if v=y then (0:ℚ) else 1
  let K := fun v : Fin p => if v=r ∧ r≠y then (1:ℚ) else 0
  let N := fun v : Fin p => if bad v then (1:ℚ) else 0
  let U := fun v : Fin p => B*J v+8*K v+4*N v
  have hU (v : Fin p) : U v ≤ (p:ℚ)+4*q+22 := by
    have hj : J v ≤ 1 := by dsimp only [J]; split_ifs <;> norm_num
    have hk : K v ≤ 1 := by dsimp only [K]; split_ifs <;> norm_num
    have hn : N v ≤ 1 := by dsimp only [N]; split_ifs <;> norm_num
    have hb := mul_le_mul_of_nonneg_left hj (show 0 ≤ B by dsimp [B]; positivity)
    calc
      U v ≤ B+12 := by dsimp only [U]; linarith only [hb,hk,hn]
      _ = _ := by dsimp only [B]; ring
  apply le_trans _ (hU x)
  change H x ≤ U x
  apply sub_nonneg.mp
  apply grounded_laplacian_nonnegative_solution G hc y (fun z => U z-H z)
  · have hUy : U y=0 := by
      have h : ¬(y=r ∧ r≠y) := fun hh => hh.2 hh.1.symm
      simp [U,J,K,N,bad,h]
    simp only [hUy,hy0,sub_self,le_rfl]
  intro z hzy
  let S := G.neighborFinset z
  let D : ℚ := G.degree z
  let L := fun (f : Fin p → ℚ) => D*f z-∑ v∈S, f v
  have hD : S.card=G.degree z := rfl
  have hcap := G.degree_lt_card_verts z
  rw [Fintype.card_fin] at hcap
  have hlt : D < (p:ℚ) := by dsimp only [D]; exact_mod_cast hcap
  have hqd : (p:ℚ) ≤ D+q+1 := by dsimp only [D]; exact_mod_cast hdeg z
  have hq' : 4*(q:ℚ) ≤ (p:ℚ) := by exact_mod_cast hq
  have htp' : (t:ℚ) ≤ 2*(p:ℚ) := by exact_mod_cast htp
  have hp' : (16:ℚ) ≤ p := by exact_mod_cast hp
  have hLH : L H=D+(if z=r then 2*(t:ℚ) else 0) := hload z hzy
  change 0 ≤ D*(U z-H z)-∑ v∈S,(U v-H v)
  rw [sum_sub_distrib]
  suffices hh : L H ≤ L U by dsimp only [L] at hh; linarith only [hh]
  have hLU : L U = B*L J+8*L K+4*L N := by
    dsimp only [L,U]; simp only [sum_add_distrib,← Finset.mul_sum]; ring
  have hLJ : L J = if G.Adj z y then 1 else 0 := by
    have hrow (v : Fin p) : J v=1-(if v=y then 1 else 0) := by by_cases hv : v=y <;> simp [J,hv]
    dsimp only [L]
    simp_rw [hrow]
    simp only [if_neg hzy,sub_zero,one_mul,mul_one,sum_sub_distrib,sum_const,hD,
      nsmul_eq_mul,Finset.sum_ite_eq',mul_one]
    change D-(D-(if y∈S then 1 else 0))=_
    simp only [show y∈S ↔ G.Adj z y from G.mem_neighborFinset z y]; ring
  have hLK : (if z=r then 2*(t:ℚ) else 0)-8 ≤ 8*(L K) := by
    have hk (v : Fin p) : K v ≤ if v=r then (1:ℚ) else 0 := by
      by_cases hvr : v=r <;> by_cases hry : r=y <;> simp [K,hvr,hry] <;> split_ifs <;> norm_num
    have hsum : (∑ v∈S, K v) ≤ 1 := by
      apply (sum_le_sum (s:=S) (fun v _ => hk v)).trans
      rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    dsimp only [L]
    by_cases hzr : z=r
    · have hkz : K z=1 := if_pos ⟨hzr,fun h => hzy (hzr.trans h)⟩
      rw [if_pos hzr,hkz,mul_one]
      linarith only [hsum,hp',hq',hqd,htp']
    · have hkz : K z=0 := if_neg (fun h => hzr h.1)
      rw [if_neg hzr,hkz,mul_zero]
      linarith only [hsum]
  let T := S.filter bad
  have hbad : T.card ≤ q := by
    have hsub : T ⊆ (Gᶜ).neighborFinset y := by
      intro v hv
      obtain ⟨_,hvy,hna⟩ := mem_filter.mp hv
      exact (Gᶜ.mem_neighborFinset y v).mpr ⟨Ne.symm hvy,fun h => hna h.symm⟩
    have hh := card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree,G.degree_compl,Fintype.card_fin] at hh
    have := hdeg y
    omega
  have hbadQ : (T.card:ℚ) ≤ q := by exact_mod_cast hbad
  have hLN : L N = (if G.Adj z y then 0 else D) - (T.card:ℚ) := by
    dsimp only [L,N]
    rw [Finset.sum_boole]
    by_cases ha : G.Adj z y <;> simp [bad,hzy,ha,T]
  rw [hLU,hLJ,hLN,hLH]
  by_cases ha : G.Adj z y
  · simp only [if_pos ha,mul_one]
    dsimp only [B]
    linarith only [hLK,hbadQ,hlt]
  · simp only [if_neg ha,mul_zero,zero_add]
    linarith only [hLK,hbadQ,hqd,hq',hp',hlt]

theorem simple_walk_dense_pendant_core_hit_upper (p t q : ℕ) (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (r x y : Fin p) (hc : G.Connected)
    (hp : 16 ≤ p) (ht : 0 < t) (htp : t ≤ 2*p) (hq : 4*q ≤ p)
    (hdeg : ∀ v, p ≤ G.degree v+q+1) :
    simple_walk_mean_hit (tree_attach_pendant_path t G r) (.inr x) (.inr y) ≤ (p:ℚ)+4*q+22 := by
  classical
  let A := tree_attach_pendant_path t G r
  let H := fun z : Fin p => simple_walk_mean_hit A (.inr z) (.inr y)
  have hA := (tree_attach_pendant_path_geometry t G hc r).1
  have hy0 : H y=0 := (simple_walk_mean_hit_dirichlet_rec A (.inr y) hA).1
  exact loadedCoreBarrier p t q G r x y hc hp htp hq hdeg H hy0
    (fun z hz => simple_walk_pendant_core_laplacian t G r y z ht hc hz)
