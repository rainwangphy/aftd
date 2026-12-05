import AFTD.Prelude
import AFTD.Kb.Tcs.PartialGatewayIndexBranch
import AFTD.Kb.Tcs.SimpleWalkPartialGatewayBranchDescription
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.CliqueWithPartialGateway

/-!
# simple_walk_partial_gateway_strictly_below_lollipop_endpoints

Topic: graphs   Node: 8dd0111caebc

Provenance: helper lemma. Fixed-size path-complete structures, https://arxiv.org/html/2411.13439v1, section 4, studied here for the different hitting-time index in arXiv:2611.34295, section 3.

Attach a t-vertex path to a new gateway adjacent to k of p clique vertices. If p≥16, 1≤t≤2p and 1<k<p, its hitting-time index is strictly below the larger of the two endpoint lollipops on the same vertex set. The endpoints retain one gateway neighbor or all p.
-/

open Finset

private theorem gatewayChordPartial_gateway_index_branch_lt_endpoints (p t k : ℚ) (u v : Bool)
    (hp : 16 ≤ p) (ht : 1 ≤ t) (htp : t ≤ 2*p) (hk : 1 < k) (hkp : k < p) :
    partial_gateway_index_branch p t k u v <
      max (partial_gateway_index_branch p t 1 u v) (partial_gateway_index_branch p t p u v) := by
  let f := fun z => partial_gateway_index_branch p t z u v
  let B := -(if u then (if v then p^2+3*p+2*t+6 else p^2-p+2*t+2)
             else (if v then p^2+7*p+2*t+6 else p^2+3*p+2*t+2))/(2*p*(p+1))
  let J := if v then t*(p+1)*(p^2-p+2) else p*(p-1)*(p+1)*(t+1)
  have hpp : 0 < p := by linarith only [hp]
  have hkk : 0 < k := by linarith only [hk]
  have hden : 0 < p*(p+1) := by positivity
  have hid : (p-k)*f 1+(k-1)*f p-(p-1)*f k =
      (p-1)*(k-1)*(p-k)*(-(k+p+1)/(p*(p+1))+B+J/(p*k)) := by
    cases u <;> cases v <;> dsimp [f,B,J,partial_gateway_index_branch] <;>
      field_simp [ne_of_gt hpp,ne_of_gt hkk,ne_of_gt (show 0 < p+1 by positivity)] <;> ring
  have hA : -1≤-(k+p+1)/(p*(p+1)) := by
    apply (le_div_iff₀ hden).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hpp.le,hkp.le,hp]
  have hB : -1 ≤ B := by
    have hden' : 0 < 2*p*(p+1) := by positivity
    cases u <;> cases v <;> dsimp [B] <;> apply (le_div_iff₀ hden').2 <;>
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hpp.le,htp,hp]
  have hJ0 : p*(p-1)*(p+1) ≤ J := by
    have hm : 0 ≤ (p+1)*(p^2-p+2) := mul_nonneg (by positivity) (by nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hpp.le,hp])
    have hm' : 0 ≤ p*(p-1)*(p+1) := mul_nonneg (mul_nonneg hpp.le (by linarith only [hp])) (by linarith only [hp])
    cases v
    · dsimp [J]; nlinarith only [mul_nonneg hm' (show 0 ≤ t by linarith only [ht])]
    · dsimp [J]; nlinarith only [mul_nonneg (sub_nonneg.mpr ht) hm,hp]
  have hJ : 2 < J/(p*k) := by
    apply (lt_div_iff₀ (mul_pos hpp hkk)).2
    have hpk := mul_le_mul_of_nonneg_left hkp.le hpp.le
    have hpp' := mul_nonneg (show 0 ≤ p-3 by linarith only [hp]) (sq_nonneg p)
    nlinarith only [hJ0,hpk,hpp',mul_nonneg (sub_nonneg.mpr hp) hpp.le,hp]
  have hstrict : 0 < (p-1)*(k-1)*(p-k)*(-(k+p+1)/(p*(p+1))+B+J/(p*k)) := by
    apply mul_pos (mul_pos (mul_pos (by linarith only [hp]) (sub_pos.mpr hk)) (sub_pos.mpr hkp))
    linarith only [hA,hB,hJ]
  have hl := mul_le_mul_of_nonneg_left (le_max_left (f 1) (f p)) (sub_nonneg.mpr hkp.le)
  have hr := mul_le_mul_of_nonneg_left (le_max_right (f 1) (f p)) (sub_nonneg.mpr hk.le)
  apply lt_of_mul_lt_mul_left (a := p-1) (by linarith only [hid,hstrict,hl,hr]) (by linarith only [hp])

theorem simple_walk_partial_gateway_strictly_below_lollipop_endpoints
    (p t : ℕ) (S : Finset (Fin p)) (r : Fin p) (hp : 16 ≤ p) (ht : 1 ≤ t)
    (htp : t ≤ 2*p) (hk : 1 < S.card) (hkp : S.card < p) :
    let I := fun T : Finset (Fin p) => simple_walk_hitting_time_index
      (tree_attach_pendant_path t (clique_with_partial_gateway T) (Sum.inl ()))
    I S < max (I {r}) (I Finset.univ) := by
  classical
  have hs : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨_,u,v,heq⟩ := simple_walk_partial_gateway_branch_description p t S hs hp ht htp
  have left := (simple_walk_partial_gateway_branch_description p t {r} (singleton_nonempty r) hp ht htp).1 u v
  have right := (simple_walk_partial_gateway_branch_description p t univ ⟨r,mem_univ r⟩ hp ht htp).1 u v
  simp only [card_singleton,Nat.cast_one] at left
  simp only [card_univ,Fintype.card_fin] at right
  dsimp only
  rw [← heq]
  exact (gatewayChordPartial_gateway_index_branch_lt_endpoints p t S.card u v (by exact_mod_cast hp)
    (by exact_mod_cast ht) (by exact_mod_cast htp) (by exact_mod_cast hk) (by exact_mod_cast hkp)).trans_le
    (max_le_max left right)
