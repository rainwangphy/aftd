import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHitNonnegative
import AFTD.Kb.Tcs.SimpleWalkPendantRootProfile
import AFTD.Kb.Tcs.SimpleWalkPendantArmCommute
import AFTD.Kb.Tcs.SimpleWalkPendantRootAdditive
import AFTD.Kb.Tcs.SimpleWalkPendantIntermediateAdditive
import AFTD.Kb.Tcs.FiniteSymmetricSumSumType
import AFTD.Kb.Tcs.FiniteSymmetricRangeSumTwiceTriangle
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# simple_walk_lollipop_leading_lower_bound

Topic: graphs   Node: 373dbb4a959f

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

For a p-clique and a t-vertex pendant path, the index is at least binom(p,2) times pt(t+1)+t(t²−1)/3. Sum the outward hitting times over both mixed and within-path pairs.
-/

open Finset

private theorem lollipopIndexSums (q : ℕ) :
    (∑ i ∈ range q, (i : ℚ)) = (q : ℚ)*((q : ℚ)-1)/2 ∧
    (∑ j ∈ range q, ∑ i ∈ range j, ((j : ℚ)-(i : ℚ))) =
      (q : ℚ)*((q : ℚ)-1)*((q : ℚ)+1)/6 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    constructor
    · rw [Finset.sum_range_succ,ih.1]; push_cast; ring
    · rw [Finset.sum_range_succ,ih.2]
      simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,ih.1]; push_cast; ring

private theorem lollipopIndexAbsSum (q : ℕ) :
    (∑ i : Fin q, ∑ j : Fin q, |(i.val : ℚ)-(j.val : ℚ)|) =
      (q : ℚ)*((q : ℚ)-1)*((q : ℚ)+1)/3 := by
  let f (i j : ℕ) : ℚ := |(j : ℚ)-(i : ℚ)|
  change (∑ j : Fin q, ∑ i : Fin q, f i.val j.val) = _
  have inner (j : ℕ) : (∑ i : Fin q, f i.val j) = ∑ i ∈ range q, f i j :=
    Fin.sum_univ_eq_sum_range (fun i => f i j) q
  simp_rw [inner]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range q, f i j) q]
  rw [finite_symmetric_range_sum_twice_triangle q f (fun _ _ => abs_sub_comm _ _) (by intro i; simp [f])]
  have row (j : ℕ) : (∑ i ∈ range j, f i j) = ∑ i ∈ range j, ((j : ℚ)-(i : ℚ)) := by
    apply sum_congr rfl
    intro i hi
    exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hi).le))
  simp_rw [row]; rw [(lollipopIndexSums q).2]; ring

theorem simple_walk_lollipop_leading_lower_bound (p t : ℕ) (r : Fin p) :
    let m : ℚ := p.choose 2
    m*((p : ℚ)*t*(t+1)+(t : ℚ)*((t : ℚ)^2-1)/3) ≤
      simple_walk_hitting_time_index (tree_attach_pendant_path t (⊤ : SimpleGraph (Fin p)) r) := by
  classical
  let G := (⊤ : SimpleGraph (Fin p))
  let A := tree_attach_pendant_path t G r
  let H := simple_walk_mean_hit A
  let m : ℚ := (p.choose 2 : ℕ)
  let W := fun x y => max (H x y) (H y x)
  letI : Nonempty (Fin p) := ⟨r⟩
  have hc : G.Connected := SimpleGraph.connected_top
  have hA := (tree_attach_pendant_path_geometry t G hc r).1
  have he : G.edgeFinset.card=p.choose 2 := by change (⊤ : SimpleGraph (Fin p)).edgeFinset.card = _; rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  have outward (i : Fin t) : H (.inr r) (.inl i) = ((i.val : ℚ)+1)*(2*m+((i.val : ℚ)+1)) := by
    have h₁ := simple_walk_pendant_root_profile t G r hc (.inl i)
    change H (.inl i) (.inr r) = ((i.val : ℚ)+1)*(2*(t : ℚ)-((i.val : ℚ)+1)) at h₁
    have h₂ := simple_walk_pendant_arm_commute t G r i hc
    rw [he] at h₂
    change H (.inl i) (.inr r)+H (.inr r) (.inl i) = 2*((p.choose 2+t : ℕ) : ℚ)*((i.val+1 : ℕ) : ℚ) at h₂
    simp only [Nat.cast_add,Nat.cast_one] at h₂
    change _ + _ = 2*(m+t)*(i.val+1) at h₂
    linarith only [h₁,h₂]
  have hi (i : Fin t) (v : Fin p) : 2*m*((i.val : ℚ)+1) ≤ W (.inl i) (.inr v) := by
    apply le_max_of_le_right
    have h := (simple_walk_pendant_root_additive t G r v i hc).1
    change H (.inr v) (.inl i) = H (.inr v) (.inr r)+H (.inr r) (.inl i) at h
    rw [h,outward]
    have hn : 0 ≤ H (.inr v) (.inr r) := simple_walk_mean_hit_nonnegative A hA _ _
    nlinarith only [hn,sq_nonneg ((i.val : ℚ)+1)]
  have hdir (i j : Fin t) (hij : i.val ≤ j.val) :
      2*m*((j.val : ℚ)-(i.val : ℚ)) ≤ H (.inl i) (.inl j) := by
    have h := (simple_walk_pendant_intermediate_additive t G r i j hc hij).1
    change H (.inr r) (.inl j) = H (.inr r) (.inl i)+H (.inl i) (.inl j) at h
    rw [outward,outward] at h
    have hh : (i.val : ℚ) ≤ (j.val : ℚ) := by exact_mod_cast hij
    have hprod := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (i.val : ℚ)+j.val+2 by positivity)
    linarith only [h,hprod]
  have hpair (i j : Fin t) : 2*m*|(i.val : ℚ)-(j.val : ℚ)| ≤ W (.inl i) (.inl j) := by
    rcases le_total i.val j.val with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)),neg_sub]
      exact le_max_of_le_left (hdir i j h)
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      exact le_max_of_le_right (hdir j i h)
  have harm := sum_le_sum (s := (univ : Finset (Fin t))) (fun i _ =>
    sum_le_sum (s := (univ : Finset (Fin t))) (fun j _ => hpair i j))
  simp only [← Finset.mul_sum,lollipopIndexAbsSum] at harm
  have hmix := sum_le_sum (s := (univ : Finset (Fin t))) (fun i _ =>
    sum_le_sum (s := (univ : Finset (Fin p))) (fun v _ => hi i v))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, ← Finset.mul_sum] at hmix
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℚ)+1) t, Finset.sum_add_distrib,
    (lollipopIndexSums t).1] at hmix
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at hmix
  have hcore : 0 ≤ ∑ u : Fin p, ∑ v : Fin p, W (.inr u) (.inr v) :=
    sum_nonneg (fun u _ => sum_nonneg (fun v _ => le_max_of_le_left (simple_walk_mean_hit_nonnegative A hA _ _)))
  have hsplit := finite_symmetric_sum_sum_type W (fun _ _ => max_comm _ _)
  change m*_ ≤ (∑ x, ∑ y, W x y)/2
  rw [hsplit]; linarith only [hmix,harm,hcore]
