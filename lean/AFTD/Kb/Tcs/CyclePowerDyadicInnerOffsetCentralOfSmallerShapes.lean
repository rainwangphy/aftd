import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjection
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetAdjacentSwitch
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjectionMiddleFull
import AFTD.Kb.Tcs.CyclePowerDyadicTopSwitchQuarters
import AFTD.Kb.Tcs.CyclePowerDyadicQuarterAnchorExclusions
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetMissingBandOwner
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetCentralOrMissingBand
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjectionModel

/-!
# cycle_power_dyadic_inner_offset_central_of_smaller_shapes

Topic: combinatorics   Node: ea957f7ca047

Provenance: helper lemma. OP-205, RT-1, IN-3458 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Use a tight integer Boolean dyadic class model of width 8G with G=2^j≥2, exact dyadic ownership and full ordinary coverage. In every such model of width 2^(n+3) for 1≤n<j assume each class meeting the middle half contains both full outer quarters or is the island made of the two outer eighths and the central quarter. Relative to p assume 2≤r≤G and class r contains 4G+1 but lacks some outer eighth offset. Then some root s in [2,2G+1] contains vertex 6G+1.
-/

set_option maxHeartbeats 2200000

theorem cycle_power_dyadic_inner_offset_central_of_smaller_shapes (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (shapes : ∀ n : ℕ, 1 ≤ n → n<j → ∀ y : ℤ → ℕ → Bool,
      (∀ p, cycle_power_dyadic_class_weight (n+3) (y p) =
        (Finset.range (2^(n+3))).sum (fun a => (y p a).toNat)) →
      (∀ l < n+3, ∀ v : ℤ, (Finset.range (2^l)).sum (fun a =>
        (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+2^(n+3)-2^l)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(n+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(n+3)-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true) →
      ∀ (q : ℤ) (a : ℕ), 2^(n+1) ≤ a → a < 3*2^(n+1) → y q a = true →
        (∀ c < 2^(n+1), y q c = true ∧ y q (c+3*2^(n+1)) = true) ∨
        (∀ b < 2^(n+3), y q b = (decide (b < 2^n) ||
          (decide (3*2^n ≤ b) && decide (b < 5*2^n)) || decide (7*2^n ≤ b))))
    (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ G)
    (T4 : x (p+(r:ℤ)) (4*G+1-r) = true)
    (miss : ¬ ∀ c < G, x (p+(r:ℤ)) c = true ∧ x (p+(r:ℤ)) (c+7*G) = true) :
    (∃ s : ℕ, 2 ≤ s ∧ s ≤ 2*G+1 ∧ x (p+(s:ℤ)) (6*G+1-s) = true) := by
  have ih := fun (n : ℕ) (a : 1 ≤ n) (ne : n+1=j) => shapes n a (by omega)
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  by_contra neg
  obtain ⟨band,m,hm,hm',F,_,_⟩ := (cycle_power_dyadic_inner_offset_central_or_missing_band
    j x htight hexact hcover p G hG hg ih r hr hr' T4 miss).resolve_left neg
  obtain ⟨z,hz,hz',_,_,_,_,uniq⟩ := cycle_power_dyadic_inner_offset_missing_band_owner
    j x htight hexact hcover p G hG hg ih r hr hr' T4 band
  have high := cycle_power_dyadic_projected_high_anchor j x htight hexact hcover p G hG hg ih
  let q := p+(m:ℤ)-2*(G:ℤ)
  have R := (cycle_power_dyadic_quarter_anchor_exclusions j x htight hexact hcover q G hG hg 0
    (by simpa [q] using F)).2
  obtain ⟨cov,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  have T8 := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
  have ge : m ≤ z := by
    by_contra! lt
    obtain ⟨s,a,b,u,v⟩ := cov (2*G+z) (8*G+1) (by omega) (by omega) (by omega)
    by_cases l : s ≤ z
    · have H := hH s (2*G+z) (6*G+z) (by omega) (by omega) (by omega) (by omega) u
      apply R (s+2*G-m) (8*G+z-m) (by omega) (by omega) (by omega)
      dsimp only [q]
      rwa [show p+(m:ℤ)-2*(G:ℤ)+((s+2*G-m:ℕ):ℤ)=p+(s:ℤ) by omega,
        show 8*G+z-m-(s+2*G-m)=6*G+z-s by omega]
    by_cases mid : s ≤ 2*G+1
    · have := uniq s (by omega) mid (high s (8*G+1) (by omega) (by omega) v).1
      omega
    have w := lH s (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) v
    have := oH s r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) w v T4 T8
    omega
  obtain ⟨a,ha,l,u⟩ := hcover (6*G+1) (by omega) (by omega) (q+((2*G-1:ℕ):ℤ))
  let i := 2*G-1-a
  rw [show q+((2*G-1:ℕ):ℤ)-(a:ℤ)=q+(i:ℤ) by dsimp [i]; omega] at l u
  have ai : i+a=2*G-1 := by dsimp [i]; omega
  have small : a<G := by
    by_contra! h
    have hQ := (((cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover q G hG hg).2.2
      (2*G) (by omega)).2.1)
    exact R i (8*G-1) (by omega) (by omega) (by omega)
      (hQ i (2*G-1) (8*G-1) (by omega) (by omega) (by omega) (by omega)
        (by simpa only [show 2*G-1-i=a by omega] using l))
  let d := m-1-a
  have hd : m-G ≤ d ∧ d < m := by dsimp [d]; omega
  rw [show q+(i:ℤ)=p+(d:ℤ) by dsimp [q,d]; omega] at l u
  by_cases corner : a=G-1
  · apply band d (by omega) (by dsimp [d]; omega)
    rw [corner] at l u
    rw [show G-1+(6*G+1)=7*G by omega] at u
    by_cases tiny : G=2
    · have ep := hexact 0 (by omega) (p+(d:ℤ))
      simp at ep
      rw [eD] at ep
      intro c hc
      have e : c=0 ∨ c=1 := by omega
      rcases e with rfl|rfl
      · exact ⟨ep.1,by simpa only [zero_add] using u⟩
      · exact ⟨by rwa [show G-1=1 by omega] at l,
          by rw [show 1+7*G=8*G-1 by omega]; exact ep.2⟩
    have jpos : 1 ≤ j := by
      by_contra! k
      rw [show j=0 by omega] at hG
      norm_num at hG
      omega
    obtain ⟨n,rfl⟩ : ∃ n, j = n+1 := ⟨j-1,by omega⟩
    have g2 : G = 2*2^n := by rw [hG]; ring
    let y := fun t => cycle_power_dyadic_outer_projection (n+4) (n+2) (x t)
    obtain ⟨yt,ye,yc⟩ := cycle_power_dyadic_outer_projection_model (n+3) (n+2)
      (by omega) x htight hexact hcover
    have Q : 2^(n+2) = 2*G := by rw [hG]; ring
    have H : 2^(n+2+1) = 4*G := by rw [hG]; ring
    have e : 2^(n+4) = 8*G := by rw [hG]; ring
    have f := cycle_power_dyadic_paired_corner_quarters n y yt ye yc (2^n) rfl (by omega)
      (fun k h eq => shapes k h (by omega)) (p+(d:ℤ))
      (by simp only [y,cycle_power_dyadic_outer_projection,if_pos (show 2*2^n-1<2^(n+2) by omega)]
          rwa [← g2])
      (by simp only [y,cycle_power_dyadic_outer_projection,if_neg (show ¬ 6*2^n<2^(n+2) by omega)]
          rwa [show 6*2^n+2^(n+4)-2^(n+2+1)=7*G by omega])
    intro c hc
    have w := f c (by omega)
    simp only [y,cycle_power_dyadic_outer_projection,if_pos (show c<2^(n+2) by omega),
      if_neg (show ¬ c+6*2^n<2^(n+2) by omega),
      show c+6*2^n+2^(n+4)-2^(n+2+1)=c+7*G by omega] at w
    exact w
  have full := (high d (6*G+m) (by omega) (by dsimp [d]; omega)
    (by rwa [show 6*G+m-d=a+(6*G+1) by dsimp [d]; omega])).1
  by_cases low : d ≤ G+1
  · exact band d (by omega) low full
  have := uniq d (by omega) (by omega) full
  omega
