import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkPendantRootHitBoth
import AFTD.Kb.Tcs.SimpleWalkPendantArmHitsEdgeMonotone
import AFTD.Kb.Tcs.SimpleWalkLollipopCoreProfile
import AFTD.Kb.Tcs.SimpleWalkPendantRootAdditive
import AFTD.Kb.Tcs.FiniteSymmetricSumSumType
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkMeanHitNonnegative
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry

/-!
# simple_walk_pendant_clique_completion_gain

Topic: graphs   Node: 4fdbfbf8683f

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

A uniform upper bound on directed hits inside an incomplete core gives an explicit lower bound on the index increase when the core of a pendant path is completed to a clique.
-/

open Finset

theorem simple_walk_pendant_clique_completion_gain (p t : ℕ) (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (r : Fin p) (hc : G.Connected) (ht : 0 < t) (hden : t ≤ G.edgeFinset.card)
    (B : ℚ) (hB : 0 ≤ B)
    (hH : ∀ x y : Fin p, x≠y → simple_walk_mean_hit (tree_attach_pendant_path t G r)
      (.inr x) (.inr y) ≤ (p:ℚ)-1+B) :
    let delta : ℚ := (p.choose 2 : ℚ)-G.edgeFinset.card
    let complete := tree_attach_pendant_path t (⊤ : SimpleGraph (Fin p)) r
    delta*p*t*(t+1)-B*((p:ℚ)*t+(p:ℚ)^2/2) ≤
      simple_walk_hitting_time_index complete - simple_walk_hitting_time_index (tree_attach_pendant_path t G r) := by
  classical
  let K := (⊤ : SimpleGraph (Fin p))
  let A := tree_attach_pendant_path t G r
  let A' := tree_attach_pendant_path t K r
  let H := simple_walk_mean_hit A
  let J := simple_walk_mean_hit A'
  let W := fun x y => max (J x y) (J y x)-max (H x y) (H y x)
  let Δ := (p.choose 2:ℚ)-(G.edgeFinset.card:ℚ)
  letI : Nonempty (Fin p) := ⟨r⟩
  have hk : K.Connected := SimpleGraph.connected_top
  have ha := (tree_attach_pendant_path_geometry t G hc r).1
  have ha' := (tree_attach_pendant_path_geometry t K hk r).1
  have he : K.edgeFinset.card=p.choose 2 := by
    change (⊤ : SimpleGraph (Fin p)).edgeFinset.card=_
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  have heg : G.edgeFinset.card ≤ K.edgeFinset.card := by
    rw [he]; simpa using G.card_edgeFinset_le_card_choose_two
  have hroot (x : Fin p) : J (.inr x) (.inr r) = if x=r then 0 else (p:ℚ)-1 := by
    have h := simple_walk_lollipop_core_profile p t r x r ht
    dsimp only at h
    by_cases hx : x=r <;> simpa [hx,J,A',K] using h
  have hfloor (x y : Fin p) (hne : x≠y) : (p:ℚ)-1 ≤ J (.inr x) (.inr y) := by
    rw [show J (.inr x) (.inr y) = _ from simple_walk_lollipop_core_profile p t r x y ht,if_neg hne]
    split_ifs <;> linarith only [show 0 ≤ 2*(t:ℚ)/p by positivity]
  have hCC (x y : Fin p) : -B ≤ W (.inr x) (.inr y) := by
    by_cases hxy : x=y
    · subst y
      have h₁ : H (.inr x) (.inr x)=0 := (simple_walk_mean_hit_dirichlet_rec A _ ha).1
      have h₂ : J (.inr x) (.inr x)=0 := (simple_walk_mean_hit_dirichlet_rec A' _ ha').1
      simp [W,h₁,h₂,hB]
    · have hu := max_le (hH x y hxy) (hH y x (Ne.symm hxy))
      have hl := (hfloor x y hxy).trans (le_max_left (J (.inr x) (.inr y)) (J (.inr y) (.inr x)))
      dsimp only [W]; linarith only [hl,hu]
  have hAA (i j : Fin t) : 0 ≤ W (.inl i) (.inl j) :=
    sub_nonneg.mpr (max_le_max (simple_walk_pendant_arm_hits_edge_monotone t G K r hc hk heg i j)
      (simple_walk_pendant_arm_hits_edge_monotone t G K r hc hk heg j i))
  have hAC (i : Fin t) (x : Fin p) : 2*Δ*((i.val:ℚ)+1)-B ≤ W (.inl i) (.inr x) := by
    let d := (i.val:ℚ)+1
    let E := (G.edgeFinset.card:ℚ)
    let M := (p.choose 2:ℚ)
    let z : ℚ := if x=r then 0 else (p:ℚ)-1
    have hzx : H (.inr r) (.inr x) ≤ z+B ∧ H (.inr x) (.inr r) ≤ z+B := by
      by_cases hx : x=r
      · subst x
        have h₀ : H (.inr r) (.inr r)=0 := (simple_walk_mean_hit_dirichlet_rec A _ ha).1
        simp [z,h₀,hB]
      · simpa [z,hx] using And.intro (hH r x (Ne.symm hx)) (hH x r hx)
    have inward : d*(2*(t:ℚ)-d) ≤ d*(2*E+d) := by
      have hh : (t:ℚ) ≤ E := by dsimp only [E]; exact_mod_cast hden
      exact mul_le_mul_of_nonneg_left (by dsimp [d]; linarith only [hh,show 0 ≤ (i.val:ℚ) by positivity]) (by dsimp [d]; positivity)
    have h₁ := (simple_walk_pendant_root_additive t G r x i hc).1
    have h₂ := (simple_walk_pendant_root_additive t G r x i hc).2
    have h₃ := (simple_walk_pendant_root_additive t K r x i hk).1
    rw [(simple_walk_pendant_root_hit_both t G r hc i).2] at h₁
    rw [(simple_walk_pendant_root_hit_both t G r hc i).1] at h₂
    rw [(simple_walk_pendant_root_hit_both t K r hk i).2,he] at h₃
    change H (.inr x) (.inl i) = H (.inr x) (.inr r)+d*(2*E+d) at h₁
    change H (.inl i) (.inr x) = d*(2*(t:ℚ)-d)+H (.inr r) (.inr x) at h₂
    change J (.inr x) (.inl i) = J (.inr x) (.inr r)+d*(2*M+d) at h₃
    rw [hroot] at h₃
    change _ = z+d*(2*M+d) at h₃
    have hu : max (H (.inl i) (.inr x)) (H (.inr x) (.inl i)) ≤ z+B+d*(2*E+d) :=
      max_le (by linarith only [h₂,hzx.1,inward]) (by linarith only [h₁,hzx.2])
    have hl := le_max_right (J (.inl i) (.inr x)) (J (.inr x) (.inl i))
    change 2*(M-E)*d-B ≤ _
    dsimp only [W]; linarith only [hu,hl,h₃]
  have hsCC := sum_le_sum (s := (univ : Finset (Fin p))) (fun x _ =>
    sum_le_sum (s := (univ : Finset (Fin p))) (fun y _ => hCC x y))
  have hsAA := sum_nonneg (s := (univ : Finset (Fin t))) (fun i _ =>
    sum_nonneg (s := (univ : Finset (Fin t))) (fun j _ => hAA i j))
  have hsAC := sum_le_sum (s := (univ : Finset (Fin t))) (fun i _ =>
    sum_le_sum (s := (univ : Finset (Fin p))) (fun v _ => hAC i v))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsCC
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sub,sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum] at hsAC
  have sd (q : ℕ) : (∑ i : Fin q, ((i.val:ℚ)+1))=(q:ℚ)*(q+1)/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℚ)+1) q]
    induction q with
    | zero => norm_num
    | succ q ih => rw [Finset.sum_range_succ,ih]; push_cast; ring
  rw [sd t] at hsAC
  have hsplit := finite_symmetric_sum_sum_type W (fun x y => by dsimp [W]; rw [max_comm (J x y),max_comm (H x y)])
  change Δ*_*_*_ - _ ≤ (∑ x,∑ y,max (J x y) (J y x))/2 - (∑ x,∑ y,max (H x y) (H y x))/2
  change (∑ x, ∑ y, (max (J x y) (J y x)-max (H x y) (H y x)))/2 = _ at hsplit
  simp only [sum_sub_distrib] at hsplit
  linarith only [hsCC,hsAA,hsAC,hsplit]
