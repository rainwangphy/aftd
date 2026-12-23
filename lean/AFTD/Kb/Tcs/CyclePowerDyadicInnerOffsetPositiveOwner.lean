import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicLocalTopOwnerEndgame
import AFTD.Kb.Tcs.CyclePowerDyadicLocalMovingFirstOwner
import AFTD.Kb.Tcs.CyclePowerDyadicLocalMovingFarOwner
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassMovingCoverConclusion
import AFTD.Kb.Tcs.CyclePowerDyadicFirstQuarterOfProjectedCorner
import AFTD.Kb.Tcs.CyclePowerDyadicHalfClassNoLastLowOfPair
import AFTD.Kb.Tcs.CyclePowerDyadicFarClassLowCornersOfFirstBlock

/-!
# cycle_power_dyadic_inner_offset_positive_owner

Topic: combinatorics   Node: eb3e707a4868

Provenance: helper lemma. OP-205, RT-1, IN-2589 (arXiv:2610.15635). Local consequences of exact ownership and ordinary coverage in the dyadic integer class model. The projection hypothesis, where used, is the proposed dichotomy one exponent lower.

Consider tight integer class models of width 8G, G = 2^j, with exact dyadic ownership and all ordinary pairs covered. Write coordinates relative to p. Assume at width 4G, when j ≥ 2, that every class meeting the middle half has both full outer quarters or is the union of the outer eighths and central quarter. For 2 ≤ r ≤ G, if the class at r contains 4G+1, a top pair (v,v+4G) with v in {r,2G,2G+1,2G+r} has an owner s strictly right of zero. One may require s ≥ 2 for v = 2G+1 and s ≤ r for v = 2G+r.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_positive_owner (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (ih : ∀ n : ℕ, 1 ≤ n → n+1=j → ∀ y : ℤ → ℕ → Bool,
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
    (T4 : x (p+(r:ℤ)) (4*G+1-r) = true) :
    ∃ v s : ℕ, 0 < s ∧ s ≤ v ∧
      (v = r ∨ v = 2*G ∨ (v = 2*G+1 ∧ 2 ≤ s) ∨ (v = 2*G+r ∧ s ≤ r)) ∧
      x (p+(s:ℤ)) (v-s) = true ∧ x (p+(s:ℤ)) (v+4*G-s) = true := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  have hj : 1 ≤ j := by
    by_contra! h
    rw [show j=0 by omega] at hG
    norm_num at hG
    omega
  by_contra bad
  let P := p+1
  have T : x (P+((r-1:ℕ):ℤ)) (2^(j+2)-(r-1)) = true := by
    rw [show P+((r-1:ℕ):ℤ) = p+(r:ℤ) by unfold P; omega,
      show 2^(j+2)-(r-1)=4*G+1-r by omega]
    exact T4
  have finish := cycle_power_dyadic_local_top_owner_endgame j x htight hexact hcover P
    (by
      intro U a hU h ua ub
      let s := (U-p).toNat
      have hu : p+(s:ℤ)=U := by unfold s; unfold P at *; omega
      unfold P at h hU
      refine bad ⟨s+a,s,by omega,by omega,by omega,?_,?_⟩
      · rwa [hu, Nat.add_sub_cancel_left]
      · rwa [hu,show s+a+4*G-s=a+2^(j+2) by omega])
    (r-1) (by omega) (by omega) T
  obtain ⟨cov,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨c,hc,hc',C4,C8⟩ := cov (4*G) (8*G+1) (by omega) (by omega) (by omega)
  have hc2 : c ≤ 2*G+1 := by
    by_contra! h
    have y := lH c (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) C8
    have t := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
    have := oH c r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) y C8 T4 t
    omega
  by_cases he : c = 2*G+1
  · have eq : P+((2^(j+1) : ℕ) : ℤ) = p+(c:ℤ) := by unfold P; omega
    have hch : x (P+((2^(j+1):ℕ):ℤ)) (2^(j+1)-1) = true ∧
        x (P+((2^(j+1):ℕ):ℤ)) (2^(j+3)-2^(j+1)) = true := by
      rw [eq,show 2^(j+1)-1=4*G-c by omega,show 2^(j+3)-2^(j+1)=8*G+1-c by omega]
      exact ⟨C4,C8⟩
    have block := cycle_power_dyadic_first_quarter_of_projected_corner j x htight hexact hcover
      ih hj _ hch.1
    exact finish (cycle_power_dyadic_half_class_no_last_low_of_pair j x htight hexact hcover
      P (r-1) (by omega) (by omega) hch T)
      (cycle_power_dyadic_far_class_low_corners_of_first_block j x htight hexact hcover
        P (r-1) (by omega) (by omega) block T)
  obtain ⟨u,hu,hu',_,U4,U8⟩ := cycle_power_dyadic_local_moving_first_owner j x htight hexact
    hcover p G hG hg c r hr hr' (by omega) (by omega)
    (fun s v hs hv he hsr a b => bad ⟨v,s,hs,hv,by omega,a,b⟩) C4 ih T4
  obtain ⟨s,hs,hs',S6,S8,S12⟩ := cycle_power_dyadic_local_moving_far_owner j x htight hexact
    hcover p G hG hg c r hr hr' (by omega) (by omega)
    (fun s v hs hv he a b => bad ⟨v,s,hs,hv,by omega,a,b⟩) C4 u hu hu' U4 U8
  obtain ⟨se,hn⟩ := cycle_power_dyadic_full_class_moving_last_offset j x htight hexact
    hcover p ih G hG hg r hr hr' u hu hu' U4 U8 s hs hs' S6 S8 S12
  have h6 : x (P+((2^(j+2):ℕ):ℤ)) (2^(j+1)-1) = true := by
    rw [show P+((2^(j+2):ℕ):ℤ)=p+(s:ℤ) by unfold P; omega,
      show 2^(j+1)-1=6*G-s by omega]
    exact S6
  have block := cycle_power_dyadic_first_quarter_of_projected_corner j x htight hexact hcover
    ih hj _ h6
  apply finish
  · rw [show P+((2^(j+1):ℕ):ℤ)=p+((2*G+1:ℕ):ℤ) by unfold P; omega,eH]
    exact hn
  intro l hl hle
  have le : 2^l ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) hle
  have pos : 0 < 2^l := by positivity
  exact block _ (by omega)
