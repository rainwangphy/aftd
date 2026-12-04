import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHitNonnegative
import AFTD.Kb.Tcs.SimpleWalkPendantRootProfile
import AFTD.Kb.Tcs.SimpleWalkPendantArmCommute
import AFTD.Kb.Tcs.SimpleWalkPendantRootAdditive
import AFTD.Kb.Tcs.FiniteSymmetricSumSumType
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# simple_walk_pendant_index_core_path_lower

Topic: graphs   Node: bbc4350c94a2

Provenance: helper lemma. Directed hitting-time analysis for OP-2435, arXiv:2611.34295.

For an arbitrary connected core of order p with m edges and an attached path of length q, the hitting-time index is at least pmq(q+1).
-/

open Finset

theorem simple_walk_pendant_index_core_path_lower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (q : ℕ) (hc : G.Connected) :
    (Fintype.card V : ℚ)*(G.edgeFinset.card : ℚ)*(q : ℚ)*((q : ℚ)+1) ≤
    simple_walk_hitting_time_index (tree_attach_pendant_path q G r) := by
  classical
  let A := tree_attach_pendant_path q G r
  let H := simple_walk_mean_hit A
  let W := fun u v => max (H u v) (H v u)
  let m : ℚ := G.edgeFinset.card
  have hA : A.Connected := (tree_attach_pendant_path_geometry q G hc r).1
  have hn (x y) : 0 ≤ W x y := le_max_of_le_left (simple_walk_mean_hit_nonnegative A hA x y)
  have hi (i : Fin q) (v : V) : 2*m*((i.val : ℚ)+1) ≤ W (.inl i) (.inr v) := by
    apply le_max_of_le_right
    have hr := simple_walk_pendant_root_profile q G r hc (.inl i)
    change H (.inl i) (.inr r) = ((i.val : ℚ)+1)*(2*(q : ℚ)-((i.val : ℚ)+1)) at hr
    have hio := simple_walk_pendant_arm_commute q G r i hc
    change H (.inl i) (.inr r) + H (.inr r) (.inl i) = 2*((G.edgeFinset.card+q : ℕ) : ℚ)*((i.val+1 : ℕ) : ℚ) at hio
    push_cast at hio
    change H (.inl i) (.inr r) + H (.inr r) (.inl i) = 2*(m+q)*(i.val+1) at hio
    have hadd := (simple_walk_pendant_root_additive q G r v i hc).1
    have hvr : 0 ≤ H (.inr v) (.inr r) := simple_walk_mean_hit_nonnegative A hA _ _
    change H (.inr v) (.inl i) = H (.inr v) (.inr r) + H (.inr r) (.inl i) at hadd
    nlinarith only [hr,hio,hadd,hvr,sq_nonneg ((i.val : ℚ)+1)]
  have hmix := Finset.sum_le_sum (s := (univ : Finset (Fin q))) (fun i _ =>
    Finset.sum_le_sum (s := (univ : Finset V)) (fun v _ => hi i v))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, ← Finset.mul_sum] at hmix
  have hsum (n : ℕ) : (∑ i ∈ range n, ((i : ℚ)+1)) = (n : ℚ)*((n : ℚ)+1)/2 := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ,ih]; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℚ)+1) q,hsum] at hmix
  have hleft : 0 ≤ ∑ i : Fin q, ∑ j : Fin q, W (.inl i) (.inl j) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hn _ _))
  have hright : 0 ≤ ∑ v : V, ∑ w : V, W (.inr v) (.inr w) :=
    Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun w _ => hn _ _))
  have hsplit := finite_symmetric_sum_sum_type W (fun _ _ => max_comm _ _)
  change _ ≤ (∑ x, ∑ y, W x y)/2
  rw [hsplit]
  change (Fintype.card V : ℚ)*m*(q : ℚ)*((q : ℚ)+1) ≤ _
  linarith only [hmix,hleft,hright]
