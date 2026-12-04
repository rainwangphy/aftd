import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHitEqOfLaplacian
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.SimpleWalkPendantMergeCoreInvariantPositive
import AFTD.Kb.Tcs.SimpleWalkLollipopCoreProfile
import AFTD.Kb.Tcs.SimpleWalkPendantSpliceIndexDecomposition

/-!
# hitting_splice_clique_eleven_counterexample

Topic: graphs   Node: 70bc6dbd33bc

Provenance: original. Related work: Counterexample to the proposed unrestricted pendant-arm reduction toward OP-2435, arXiv:2611.34295, Section 3; this does not refute the paper’s lollipop conjecture.

For the complete graph on eleven vertices rooted at vertex zero, the random-walk hitting-time index after attaching one path of length 382 is strictly smaller than after attaching two disjoint paths of lengths 189 and 193 at that root.
-/

open Finset

private def witnessSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => witnessSum f n + f n

private theorem witnessSum_eq (f : ℕ → ℤ) (n : ℕ) :
    ((witnessSum f n : ℤ) : ℚ) = ∑ i ∈ range n, (f i : ℚ) := by
  induction n with
  | zero => simp [witnessSum]
  | succ n ih => simp only [witnessSum,Int.cast_add,ih,Finset.sum_range_succ]

private def witnessQ (s i : ℕ) : ℤ := (i+1 : ℕ)*(437-2*(s : ℤ)+(i+1 : ℕ))
private def witnessD (s : ℕ) : ℤ :=
  witnessSum (fun j => witnessSum (fun i => |witnessQ s j-witnessQ s i|) j) s
private def witnessX : ℤ :=
  witnessSum (fun i => witnessSum (fun j => |witnessQ 189 i-witnessQ 193 j|) 193) 189
private def witnessArm (s : ℕ) (z : ℤ) : ℤ :=
  witnessSum (fun i => |z-11*witnessQ s i|) s
private def witnessC (z : ℤ) : ℤ := 11*437*189*193 +
  witnessArm 382 z - witnessArm 189 z - witnessArm 193 z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem witnessC_zero : witnessC 0 = 171942595 := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem witnessC_other : witnessC 764 = 172441659 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem witnessD_total : witnessD 382 = 990854264 := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem witnessD_first : witnessD 189 = 280169820 := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem witnessD_second : witnessD 193 = 293545280 := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem witnessX_total : witnessX = 573605864 := by decide

private noncomputable def witnessQR (s i : ℕ) : ℚ :=
  ((i+1 : ℕ) : ℚ)*(437-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
private noncomputable def witnessDR (s : ℕ) : ℚ :=
  ∑ j ∈ range s, ∑ i ∈ range j, |witnessQR s j-witnessQR s i|
private noncomputable def witnessXR : ℚ :=
  ∑ i ∈ range 189, ∑ j ∈ range 193, |witnessQR 189 i-witnessQR 193 j|
private noncomputable def witnessCR (z : ℚ) : ℚ := 437*189*193 +
  (∑ i ∈ range 382, |z-witnessQR 382 i|) -
  (∑ i ∈ range 189, |z-witnessQR 189 i|) -
  (∑ i ∈ range 193, |z-witnessQR 193 i|)

private theorem witnessQ_cast (s i : ℕ) : ((witnessQ s i : ℤ) : ℚ) = witnessQR s i := by
  unfold witnessQ witnessQR; push_cast; ring

private theorem witnessArm_cast (s : ℕ) (z : ℤ) :
    ((witnessArm s z : ℤ) : ℚ) = 11 * ∑ i ∈ range s, |(z : ℚ)/11-witnessQR s i| := by
  unfold witnessArm
  rw [witnessSum_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_abs,Int.cast_sub, Int.cast_mul,witnessQ_cast]
  push_cast
  rw [show (z : ℚ)-11*witnessQR s i = 11*((z : ℚ)/11-witnessQR s i) by ring,abs_mul]
  norm_num

private theorem witnessC_cast (z : ℤ) :
    ((witnessC z : ℤ) : ℚ) = 11*witnessCR ((z : ℚ)/11) := by
  simp only [witnessC,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,witnessArm_cast,witnessCR]
  ring

private theorem witnessD_cast (s : ℕ) : ((witnessD s : ℤ) : ℚ) = witnessDR s := by
  simp only [witnessD,witnessSum_eq,Int.cast_abs,Int.cast_sub,witnessQ_cast,witnessDR]

private theorem hitting_splice_eleven_numeric_certificate :
    witnessCR 0 = 15631145 ∧ witnessCR (764/11) = 172441659/11 ∧
    witnessDR 382 = 990854264 ∧ witnessDR 189 = 280169820 ∧
    witnessDR 193 = 293545280 ∧ witnessXR = 573605864 := by
  have c0 := witnessC_cast 0
  have c1 := witnessC_cast 764
  rw [witnessC_zero] at c0
  rw [witnessC_other] at c1
  norm_num only [Int.cast_zero,zero_div,Int.cast_ofNat] at c0 c1
  have hx : ((witnessX : ℤ) : ℚ) = witnessXR := by
    simp only [witnessX,witnessSum_eq,Int.cast_abs,Int.cast_sub,witnessQ_cast,witnessXR]
  rw [witnessX_total] at hx
  refine ⟨by linarith only [c0],by linarith only [c1],?_,?_,?_,hx.symm⟩
  · rw [← witnessD_cast,witnessD_total]; norm_num
  · rw [← witnessD_cast,witnessD_first]; norm_num
  · rw [← witnessD_cast,witnessD_second]; norm_num

theorem hitting_splice_clique_eleven_counterexample :
    simple_walk_hitting_time_index
      (tree_attach_pendant_path 382 (⊤ : SimpleGraph (Fin 11)) 0) <
    simple_walk_hitting_time_index
      (tree_attach_pendant_path 189
        (tree_attach_pendant_path 193 (⊤ : SimpleGraph (Fin 11)) 0) (.inr 0)) := by
  classical
  let G : SimpleGraph (Fin 11) := ⊤
  let A := tree_attach_pendant_path 382 G 0
  let S := tree_attach_pendant_path 189 (tree_attach_pendant_path 193 G 0) (.inr 0)
  let H := simple_walk_mean_hit S
  let e := fun v : Fin 11 => (Sum.inr (Sum.inr v) : Fin 189 ⊕ (Fin 193 ⊕ Fin 11))
  let z := fun v : Fin 11 => (H (e 0) (e v)-H (e v) (e 0))/2
  have hc : G.Connected := SimpleGraph.connected_top
  have he : G.edgeFinset.card = 55 := by
    change (⊤ : SimpleGraph (Fin 11)).edgeFinset.card = 55
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
    decide
  have hmerge (u v : Fin 11) : H (e u) (e v) = simple_walk_mean_hit A (.inr u) (.inr v) :=
    simple_walk_pendant_merge_core_invariant_positive 189 193 G 0 u v (by decide) (by decide) hc
  have hp (u v : Fin 11) := simple_walk_lollipop_core_profile 11 382 0 u v (by decide)
  have hz (v : Fin 11) : z v = if v=0 then 0 else 764/11 := by
    by_cases hv : v=0
    · subst v; simp [z]
    · have h₁ := hp 0 v
      have h₂ := hp v 0
      change simple_walk_mean_hit A (.inr 0) (.inr v) = _ at h₁
      change simple_walk_mean_hit A (.inr v) (.inr 0) = _ at h₂
      dsimp only [z]
      rw [hmerge,hmerge,h₁,h₂]
      norm_num [hv,Ne.symm hv]
  have dec := simple_walk_pendant_splice_index_decomposition 189 193 11 G 0 (by decide) (by decide) hc
  dsimp only at dec
  rw [he] at dec
  change simple_walk_hitting_time_index A - simple_walk_hitting_time_index S =
    (∑ v : Fin 11, witnessCR (z v)) +
    (-(437 : ℚ)*189*193+witnessDR 382-witnessDR 189-witnessDR 193-witnessXR) at dec
  obtain ⟨c0,cn,dt,da,db,xx⟩ := hitting_splice_eleven_numeric_certificate
  have cs : (∑ v : Fin 11, witnessCR (z v)) = 15631145 + 10*(172441659/11) := by
    rw [Fin.sum_univ_succ]
    simp only [hz,if_pos rfl,Fin.succ_ne_zero,if_false,c0,cn,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    norm_num [c0]
  rw [cs,dt,da,db,xx] at dec
  change simple_walk_hitting_time_index A < simple_walk_hitting_time_index S
  linarith only [dec]
