import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkPendantRootHitBoth
import AFTD.Kb.Tcs.SimpleWalkPendantIntermediateAdditive
import AFTD.Kb.Tcs.SimpleWalkPendantRootAdditive
import AFTD.Kb.Tcs.FiniteSymmetricRangeSumTwiceTriangle
import AFTD.Kb.Tcs.FiniteSymmetricSumSumType
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.F

/-!
# simple_walk_dense_pendant_index_formula

Topic: graphs   Node: b44761ff05a7

Provenance: helper lemma. Fixed-size path-complete structures, https://arxiv.org/html/2411.13439v1, section 4, studied here for the different hitting-time index in arXiv:2611.34295, section 3.

An exact index formula for a path attached to any connected core when all core–path pairs point outward. The required direction is checked only at the root using the margin at the first path vertex.
-/

open Finset

private theorem densePathOutwardSums (e : ℚ) (t : ℕ) :
    let F := fun j : ℕ => ((j:ℚ)+1)*(2*e+((j:ℚ)+1))
    (∑ j∈range t, F j) = e*t*(t+1)+(t:ℚ)*(t+1)*(2*t+1)/6 ∧
    (∑ j∈range t, ∑ i∈range j, (F j-F i)) =
      (t:ℚ)*(t-1)*(t+1)*(2*e+t+1)/6 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    obtain ⟨h1,h2⟩ := ih
    constructor
    · rw [sum_range_succ,h1]; push_cast; ring
    · rw [sum_range_succ,h2,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,h1]
      push_cast; ring

theorem simple_walk_dense_pendant_index_formula {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (t : ℕ) (hc : G.Connected)
    (he : t ≤ G.edgeFinset.card)
    (hdir : ∀ x : V, let H := simple_walk_mean_hit (tree_attach_pendant_path t G r)
      H (.inr r) (.inr x)-H (.inr x) (.inr r) ≤ 2*((G.edgeFinset.card:ℚ)-t+1)) :
    let H := simple_walk_mean_hit (tree_attach_pendant_path t G r)
    let e := (G.edgeFinset.card:ℚ)
    simple_walk_hitting_time_index (tree_attach_pendant_path t G r) =
      (∑ x : V, ∑ y : V, max (H (.inr x) (.inr y)) (H (.inr y) (.inr x)))/2+
      (Fintype.card V:ℚ)*(e*t*(t+1)+(t:ℚ)*(t+1)*(2*t+1)/6)+
      (t:ℚ)*(∑ x : V, H (.inr x) (.inr r))+
      (t:ℚ)*(t-1)*(t+1)*(2*e+t+1)/6 := by
  let A := tree_attach_pendant_path t G r
  let H := simple_walk_mean_hit A
  let W := fun x y => max (H x y) (H y x)
  let e : ℚ := G.edgeFinset.card
  let F := fun j : ℕ => ((j:ℚ)+1)*(2*e+((j:ℚ)+1))
  let R := fun j : ℕ => ((j:ℚ)+1)*(2*(t:ℚ)-((j:ℚ)+1))
  have het : (t:ℚ)≤e := by dsimp only [e]; exact_mod_cast he
  have hh (i : Fin t) := simple_walk_pendant_root_hit_both t G r hc i
  change ∀ i : Fin t, H (.inl i) (.inr r)=R i.val ∧ H (.inr r) (.inl i)=F i.val at hh
  have hmix (i : Fin t) (x : V) : W (.inl i) (.inr x)=H (.inr x) (.inr r)+F i.val := by
    obtain ⟨ho,hi⟩ := simple_walk_pendant_root_additive t G r x i hc
    change H (.inr x) (.inl i)=H (.inr x) (.inr r)+H (.inr r) (.inl i) at ho
    change H (.inl i) (.inr x)=H (.inl i) (.inr r)+H (.inr r) (.inr x) at hi
    rw [(hh i).2] at ho
    rw [(hh i).1] at hi
    have hx := hdir x
    change H (.inr r) (.inr x)-H (.inr x) (.inr r) ≤ 2*(e-t+1) at hx
    have hR : 2*(e-t+1) ≤ F i.val-R i.val := by
      dsimp only [F,R]
      nlinarith only [mul_nonneg (show 0 ≤ (i.val:ℚ) by positivity) (sub_nonneg.mpr het),
        sq_nonneg (i.val:ℚ),show 0 ≤ (i.val:ℚ) by positivity]
    exact (max_eq_right (show H (.inl i) (.inr x)≤H (.inr x) (.inl i) by linarith only [ho,hi,hx,hR])).trans ho
  have hle (i j : Fin t) (hij : i.val ≤ j.val) : W (.inl i) (.inl j)=F j.val-F i.val := by
    obtain ⟨ho,hi⟩ := simple_walk_pendant_intermediate_additive t G r i j hc hij
    change H (.inr r) (.inl j)=H (.inr r) (.inl i)+H (.inl i) (.inl j) at ho
    change H (.inl j) (.inr r)=H (.inl j) (.inl i)+H (.inl i) (.inr r) at hi
    rw [(hh i).2,(hh j).2] at ho
    rw [(hh i).1,(hh j).1] at hi
    have hji : (i.val:ℚ) ≤ j.val := by exact_mod_cast hij
    have hD : R j.val-R i.val ≤ F j.val-F i.val := by
      dsimp only [F,R]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hji) (sub_nonneg.mpr het),
        mul_nonneg (sub_nonneg.mpr hji) (show 0≤(j.val:ℚ)+i.val+2 by positivity)]
    exact (max_eq_left (show H (.inl j) (.inl i) ≤ H (.inl i) (.inl j) by linarith only [hi,ho,hD])).trans
      (by linarith only [ho])
  have hmono {i j : ℕ} (h : i≤j) : F i≤F j := by
    have hij : (i:ℚ) ≤ j := by exact_mod_cast h
    have he' : 0≤e := by dsimp only [e]; positivity
    dsimp only [F]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hij) (show 0≤2*e+j+i+2 by positivity)]
  let f := fun i j : ℕ => |F j-F i|
  have hw (j i : Fin t) : W (.inl j) (.inl i)=f i.val j.val := by
    rcases le_total i.val j.val with h|h
    · exact (max_comm _ _).trans ((hle i j h).trans (abs_of_nonneg (sub_nonneg.mpr (hmono h))).symm)
    · change _=|F j.val-F i.val|
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hmono h)),hle j i h]
  obtain ⟨hsum,htri⟩ := densePathOutwardSums e t
  have harm : (∑ j : Fin t, ∑ i : Fin t, W (.inl j) (.inl i))/2 =
      (t:ℚ)*(t-1)*(t+1)*(2*e+t+1)/6 := by
    have inner (j : ℕ) : (∑ i : Fin t, f i.val j)=∑ i∈range t,f i j :=
      Fin.sum_univ_eq_sum_range (fun i => f i j) t
    simp_rw [hw,inner]
    rw [Fin.sum_univ_eq_sum_range (fun j => ∑ i∈range t,f i j) t]
    rw [finite_symmetric_range_sum_twice_triangle t f (fun _ _ => abs_sub_comm _ _) (by intro i; simp [f])]
    have hrow (j : ℕ) : (∑ i∈range j,f i j)=∑ i∈range j,(F j-F i) :=
      sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (hmono (mem_range.mp hi).le))
    simp_rw [hrow]
    linarith only [htri]
  have hmixed : (∑ i : Fin t, ∑ x : V, W (.inl i) (.inr x)) =
      (t:ℚ)*(∑ x : V, H (.inr x) (.inr r))+
        (Fintype.card V:ℚ)*(e*t*(t+1)+(t:ℚ)*(t+1)*(2*t+1)/6) := by
    simp only [hmix,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range F t,hsum]
  have hsplit := finite_symmetric_sum_sum_type W (fun _ _ => max_comm _ _)
  change (∑ x, ∑ y, W x y)/2 = _
  rw [hsplit,harm,hmixed]
  change _ = (∑ x : V, ∑ y : V, W (.inr x) (.inr y))/2+_+_+_
  ring
