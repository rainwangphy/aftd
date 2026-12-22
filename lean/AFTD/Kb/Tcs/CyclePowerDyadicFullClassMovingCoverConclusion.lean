import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjection
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjectionMiddleFull
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandBlockNeighbourhoodThreeOfOuterFull
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicFirstQuarterOfProjectedCorner
import AFTD.Kb.Tcs.F

/-!
# cycle_power_dyadic_full_class_moving_cover_conclusion

Topic: combinatorics   Node: 40ea9ce2c347

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the cycle-power equivalence covering problem, in the integer class model with no count or periodicity hypothesis.

Consider tight integer Boolean class models with exact dyadic ownership and full ordinary pair coverage. Write G = 2^j and consider a model of width 8G with origin p for the relative coordinates. Assume at exponent n+3 for n ≥ 1 with n+1 = j that every class meeting the middle half in any such model contains both full outer quarters or is the island comprising the two outer eighths and central quarter. Let 2 ≤ r ≤ G. Suppose r+q < 2G, the class at −q is full and a class at c with 0 < c ≤ 2G contains vertex 4G. Suppose the class at r contains 4G+1. The class at 2G+1 lacks offset 4G−1 and the class at 4G+1 contains all low corners 2^l−1 for 1 ≤ l ≤ j+1.
-/

theorem cycle_power_dyadic_full_class_projected_anchor (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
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
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (s v : ℕ) (h1 : s+G ≤ v) (h2 : v < s+2*G)
    (h3 : x (p+(s:ℤ)) (v-s) = true) :
    let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    (∀ b, s ≤ b → b < s+G → X s b) ∧
    (∀ q b, q < s → s ≤ b → b < q+G → X q b → False) := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  have hj : 1 ≤ j := by
    by_contra! h
    rw [show j=0 by omega] at hG
    norm_num at hG
    omega
  have h : cycle_power_dyadic_outer_projection (j+3) (j+1) (x (p+(s:ℤ))) (v-s) = true := by
    simpa only [cycle_power_dyadic_outer_projection,if_pos (show v-s < 2^(j+1) by omega)] using h3
  have F := cycle_power_dyadic_outer_projection_middle_full j x htight hexact hcover ih hj
    (p+(s:ℤ)) (v-s) (by omega) (by omega) h
  have A : ∀ b < 2^(j+3), (b < 2^j ∨ 7*2^j ≤ b) → x (p+(s:ℤ)) b = true := by
    intro b hb hw
    rcases hw with w|w
    · exact (F b w).1
    have y := (F (b-7*2^j) (by omega)).2
    rwa [Nat.sub_add_cancel w] at y
  have L := (rt1f_anchor j x htight hexact (p+(s:ℤ)) A).2
  dsimp only
  refine ⟨fun b a d => (F (b-s) (by omega)).1, ?_⟩
  intro q b hq hb hbg hy
  have y := L (s-q) (by omega) (by omega) (b-q) (by omega) (by omega)
  rw [show p+(s:ℤ)-((s-q:ℕ):ℤ)=p+(q:ℤ) by omega] at y
  exact Bool.false_ne_true (y.symm.trans hy)

theorem cycle_power_dyadic_full_class_moving_first_owner (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (q c r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ G) (hrq : r+q < 2*G)
    (hc : 0 < c) (hc' : c ≤ 2*G)
    (hfull : ∀ b < 2^(j+3), x (p-(q:ℤ)) b = true)
    (C4 : x (p+(c:ℤ)) (4*G-c) = true)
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
    (T4 : x (p+(r:ℤ)) (4*G+1-r) = true) :
    let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    ∃ u, 2*G+r < u ∧ u ≤ 4*G+1 ∧ X u (4*G+1) ∧ X u (4*G+r) ∧ X u (8*G+r) := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  have C8 := hH c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) C4
  have no (s v : ℕ) (hs : 0 < s) (hsv : s ≤ v) (hv : v+q < 4*G)
      (u : X s v) (w : X s (v+4*G)) : False := by
    have := rt1h_own (j+3) x hexact (j+2) (by omega) (p+(s:ℤ)) (p-(q:ℤ))
      (v-s) (v+4*G-s) (v+q) (v+4*G+q) (by omega) (by omega) (by omega) (by omega)
      (by omega) u w (hfull _ (by omega)) (hfull _ (by omega))
    omega
  obtain ⟨u,hu,hu',u4,u8⟩ := cov (4*G+1) (8*G+r) (by omega) (by omega) (by omega)
  have hu1 : 2*G+1 < u := by
    by_contra! h
    have U := hH u (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) u4
    have T := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
    have := oH u r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) u4 U T4 T
    omega
  have hu2 : 2*G+r < u := by
    by_contra! h
    have U := lQ u (2*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) u8
    have left := (cycle_power_dyadic_full_class_projected_anchor j x htight hexact hcover p ih
      G hG hg u (4*G+1) (by omega) (by omega) u4).2
    obtain ⟨s,hs,hs',s2,s8⟩ := cov (2*G+r) (8*G) (by omega) (by omega) (by omega)
    by_cases k : s ≤ r
    · have w := hH s (2*G+r) (2*G+r+4*G) (by omega) (by omega) (by omega) (by omega) s2
      exact no s _ (by omega) hs (by omega) s2 w
    by_cases k' : s ≤ G+r
    · have w := hQ s (2*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) s2
      have := oQ s u (2*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega)
        (by omega) s2 w U u8
      omega
    by_cases k'' : s ≤ 2*G
    · exact left s (2*G+r) (by omega) (by omega) (by omega) s2
    have w := lH s (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) s8
    have := oH s c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) (by omega) w s8 C4 C8
    omega
  have w := lH u (4*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) u8
  exact ⟨u,hu2,hu,u4,w,u8⟩

theorem cycle_power_dyadic_full_class_moving_far_owner (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (q c r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ G) (hrq : r+q < 2*G)
    (hc : 0 < c) (hc' : c ≤ 2*G)
    (hfull : ∀ b < 2^(j+3), x (p-(q:ℤ)) b = true)
    (C4 : x (p+(c:ℤ)) (4*G-c) = true)
    (u : ℕ) (hu : 2*G+r < u) (hu' : u ≤ 4*G+1)
    (U4 : x (p+(u:ℤ)) (4*G+r-u) = true)
    (U8 : x (p+(u:ℤ)) (8*G+r-u) = true) :
    let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    ∃ s, 4*G < s ∧ s ≤ 4*G+r ∧ X s (6*G) ∧ X s (8*G) ∧ X s (12*G) := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  have C8 := hH c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) C4
  have no (s v : ℕ) (hs : 0 < s) (hsv : s ≤ v) (hv : v+q < 4*G)
      (u : X s v) (w : X s (v+4*G)) : False := by
    have := rt1h_own (j+3) x hexact (j+2) (by omega) (p+(s:ℤ)) (p-(q:ℤ))
      (v-s) (v+4*G-s) (v+q) (v+4*G+q) (by omega) (by omega) (by omega) (by omega)
      (by omega) u w (hfull _ (by omega)) (hfull _ (by omega))
    omega
  obtain ⟨s,hs,hs',s6,s8⟩ := cov (6*G) (8*G) (by omega) (by omega) (by omega)
  have sb : 4*G < s := by
    by_contra! h
    by_cases k : s ≤ 2*G
    · have w := lH s (2*G) (6*G) (by omega) (by omega) (by omega) (by omega) s6
      exact no s (2*G) (by omega) k (by omega) w
        (by rw [show 2*G+4*G=6*G by omega]; exact s6)
    have w := lH s (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) s8
    have := oH s c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) (by omega) w s8 C4 C8
    omega
  have s12 := hH s (8*G) (12*G) (by omega) (by omega) (by omega) (by omega) s8
  obtain ⟨b,hb,hb',b4,b8⟩ := cov (4*G+r) (8*G) (by omega) (by omega) (by omega)
  have be : b=s := by
    by_cases k : b ≤ r
    · have w := lH b r (4*G+r) (by omega) (by omega) (by omega) (by omega) b4
      exfalso
      exact no b r (by omega) k (by omega) w (by rw [Nat.add_comm]; exact b4)
    by_cases k' : b ≤ 2*G
    · have w := hH b (4*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) b4
      have := oH b u (4*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) (by omega)
        b4 w U4 U8
      omega
    by_cases k'' : b ≤ 4*G
    · have w := lH b (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) b8
      have := oH b c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) (by omega) w b8 C4 C8
      omega
    have w := hH b (8*G) (12*G) (by omega) (by omega) (by omega) (by omega) b8
    exact oH b s (8*G) (12*G) (by omega) (by omega) (by omega) (by omega) (by omega) b8 w s8 s12
  exact ⟨s,sb,by omega,s6,s8,s12⟩

theorem cycle_power_dyadic_full_class_moving_quarter_owner (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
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
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ G)
    (s : ℕ) (hs : 4*G < s) (hs' : s ≤ 4*G+r)
    (S6 : x (p+(s:ℤ)) (6*G-s) = true)
    (S8 : x (p+(s:ℤ)) (8*G-s) = true)
    (S12 : x (p+(s:ℤ)) (12*G-s) = true) :
    let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    ∃ d, 4*G < d ∧ d ≤ 4*G+r ∧ X d (4*G+r) ∧ X d (10*G+r) := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  obtain ⟨d,hd,hd',d6,d12⟩ := cov (6*G+r) (12*G) (by omega) (by omega) (by omega)
  have lim : d ≤ 4*G+r := by
    by_cases a : 6*G < d
    · have w := lH d (8*G) (12*G) (by omega) (by omega) (by omega) (by omega) d12
      have := oH d s (8*G) (12*G) (by omega) (by omega) (by omega) (by omega) (by omega)
        w d12 S8 S12
      omega
    by_cases b : 5*G < d
    · have w := lQ d (6*G) (12*G) (by omega) (by omega) (by omega) (by omega) d12
      have := oQ d s (6*G) (12*G) (by omega) (by omega) (by omega) (by omega) (by omega)
        w d12 S6 S12
      omega
    by_contra! h
    have L := (cycle_power_dyadic_full_class_projected_anchor j x htight hexact hcover p ih
      G hG hg d (6*G+r) (by omega) (by omega) d6).2
    have R := (cycle_power_dyadic_full_class_projected_anchor j x htight hexact hcover p ih
      G hG hg s (6*G) (by omega) (by omega) S6).1
    exact L s d (by omega) (by omega) (by omega) (R d (by omega) (by omega))
  have w := hH d (6*G+r) (10*G+r) (by omega) (by omega) (by omega) (by omega) d6
  have y := lQ d (4*G+r) (10*G+r) (by omega) (by omega) (by omega) (by omega) w
  exact ⟨d,by omega,lim,y,w⟩

theorem cycle_power_dyadic_full_class_moving_last_offset (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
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
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ G)
    (u : ℕ) (hu : 2*G+r < u) (hu' : u ≤ 4*G+1)
    (U4 : x (p+(u:ℤ)) (4*G+r-u) = true)
    (U8 : x (p+(u:ℤ)) (8*G+r-u) = true)
    (s : ℕ) (hs : 4*G < s) (hs' : s ≤ 4*G+r)
    (S6 : x (p+(s:ℤ)) (6*G-s) = true)
    (S8 : x (p+(s:ℤ)) (8*G-s) = true)
    (S12 : x (p+(s:ℤ)) (12*G-s) = true) :
    s = 4*G+1 ∧ x (p+((2*G+1:ℕ):ℤ)) (4*G-1) = false := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  obtain ⟨d,hd,hd',D4,D10⟩ := cycle_power_dyadic_full_class_moving_quarter_owner j x htight hexact
    hcover p ih G hG hg r hr hr' s hs hs' S6 S8 S12
  have L := (cycle_power_dyadic_full_class_projected_anchor j x htight hexact hcover p ih
    G hG hg s (6*G) (by omega) (by omega) S6).2
  have se : s = 4*G+1 := by
    by_contra! h
    by_cases b : u ≤ 3*G+r
    · have w := hQ u (4*G+r) (10*G+r) (by omega) (by omega) (by omega) (by omega) U4
      have := oQ u d (4*G+r) (10*G+r) (by omega) (by omega) (by omega) (by omega)
        (by omega) U4 w D4 D10
      omega
    exact L u (4*G+r) (by omega) (by omega) (by omega) U4
  refine ⟨se,?_⟩
  cases z : x (p+((2*G+1:ℕ):ℤ)) (4*G-1)
  · rfl
  exfalso
  have B6 : X (2*G+1) (6*G) := by
    change x _ _ = _
    rwa [show 6*G-(2*G+1)=4*G-1 by omega]
  have B10 := hH (2*G+1) (6*G) (10*G) (by omega) (by omega) (by omega) (by omega) B6
  obtain ⟨w,hw,hw',w4,w10⟩ := cov (4*G+r) (10*G) (by omega) (by omega) (by omega)
  by_cases a : w ≤ 2*G+r
  · have f := hH w (4*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) w4
    have := oH w u (4*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) (by omega)
      w4 f U4 U8
    omega
  by_cases b : w ≤ 3*G+r
  · have f := hQ w (4*G+r) (10*G+r) (by omega) (by omega) (by omega) (by omega) w4
    have := oQ w d (4*G+r) (10*G+r) (by omega) (by omega) (by omega) (by omega)
      (by omega) w4 f D4 D10
    omega
  by_cases e : w ≤ 4*G
  · exact L w (4*G+r) (by omega) (by omega) (by omega) w4
  have f := lH w (6*G) (10*G) (by omega) (by omega) (by omega) (by omega) w10
  have := oH w (2*G+1) (6*G) (10*G) (by omega) (by omega) (by omega) (by omega)
    (by omega) f w10 B6 B10
  omega

theorem cycle_power_dyadic_full_class_moving_cover_conclusion (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (q c r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ G) (hrq : r+q < 2*G)
    (hc : 0 < c) (hc' : c ≤ 2*G)
    (hfull : ∀ b < 2^(j+3), x (p-(q:ℤ)) b = true)
    (C4 : x (p+(c:ℤ)) (4*G-c) = true)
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
    (T4 : x (p+(r:ℤ)) (4*G+1-r) = true) :
    x (p+((2*G+1:ℕ):ℤ)) (4*G-1) = false ∧
      ∀ l, 1 ≤ l → l ≤ j+1 → x (p+((4*G+1:ℕ):ℤ)) (2^l-1) = true := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  obtain ⟨u,hu,hu',_,U4,U8⟩ := cycle_power_dyadic_full_class_moving_first_owner j x htight hexact
    hcover p G hG hg q c r hr hr' hrq hc hc' hfull C4 ih T4
  obtain ⟨s,hs,hs',S6,S8,S12⟩ := cycle_power_dyadic_full_class_moving_far_owner j x htight hexact
    hcover p G hG hg q c r hr hr' hrq hc hc' hfull C4 u hu hu' U4 U8
  obtain ⟨he,hn⟩ := cycle_power_dyadic_full_class_moving_last_offset j x htight hexact
    hcover p ih G hG hg r hr hr' u hu hu' U4 U8 s hs hs' S6 S8 S12
  subst s
  rw [show 6*G-(4*G+1)=2^(j+1)-1 by omega] at S6
  have hj : 1 ≤ j := by
    by_contra! h
    rw [show j=0 by omega] at hG
    norm_num at hG
    omega
  have block := cycle_power_dyadic_first_quarter_of_projected_corner j x htight hexact hcover
    ih hj _ S6
  refine ⟨hn,?_⟩
  intro l hl hle
  have le : 2^l ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) hle
  have pos : 0 < 2^l := by positivity
  exact block _ (by omega)
