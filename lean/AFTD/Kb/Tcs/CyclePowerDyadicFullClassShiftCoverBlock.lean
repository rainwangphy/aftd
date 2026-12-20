import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicHighCornersImpFinalSegment

/-!
# cycle_power_dyadic_full_class_shift_cover_block

Topic: combinatorics   Node: 109dcfc954b7

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

Write G = 2^j, Q = 2G, H = 4G and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, let G ≥ 2, let p be full and let 0 ≤ t < G be the first shift for which some p+r with t < r < Q contains p+H+t. If p+Q+t contains p+D+t then it contains every offset below Q.
-/

theorem cycle_power_dyadic_full_class_shift_cover_block (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (t r : ℕ) (ht : t < G) (hr : t < r) (hr' : r < 2*G)
    (hfull : ∀ b < 2^(j+3), x p b = true)
    (hmin : ∀ e s : ℕ, e < t → e < s → s < 2*G → x (p+(s:ℤ)) (4*G+e-s) = false)
    (hT : x (p+(r:ℤ)) (4*G+t-r) = true)
    (hB : x (p+((2*G+t:ℕ):ℤ)) (6*G) = true) :
    ∀ b < 2*G, x (p+((2*G+t:ℕ):ℤ)) b = true := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  have F (v : ℕ) (hv : v < 8*G) : X 0 v := by simpa [X] using hfull v (by omega)
  have T8 := hH r (4*G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) hT
  let R := p + ((2*G+t:ℕ):ℤ)
  have B0 : X (2*G+t) (2*G+t) := by
    have := hexact 0 (by omega) R
    simp at this
    simpa [X,R] using this.1
  have B8 : X (2*G+t) (8*G+t) := by
    change x _ _ = _
    rwa [show 8*G+t-(2*G+t) = 6*G by omega]
  have upper (b : ℕ) (hb : G ≤ b) (hb' : b < 2*G) : x R b = true := by
    obtain ⟨s,hs,hs',u,v⟩ := cov (2*G+t+b) (8*G+t) (by omega) (by omega) (by omega)
    by_cases h : 2*G+t < s
    · have w := lH s (4*G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) v
      have := oH s r (4*G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) (by omega)
        w v hT T8
      omega
    by_cases h' : s ≤ G+t
    · exfalso
      by_cases hsmall : 2*G+t+b < 4*G
      · have w := hH s (2*G+t+b) (6*G+t+b) (by omega) (by omega) (by omega) (by omega) u
        have := oH s 0 (2*G+t+b) (6*G+t+b) (by omega) (by omega) (by omega) (by omega) (by omega)
          u w (F _ (by omega)) (F _ (by omega))
        omega
      by_cases hsQ : s < 2*G
      · have hn := hmin (t+b-2*G) s (by omega) (by omega) hsQ
        rw [show 4*G+(t+b-2*G)-s = 2*G+t+b-s by omega] at hn
        exact Bool.false_ne_true (hn.symm.trans u)
      omega
    have w := lQ s (2*G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) v
    have he := oQ s (2*G+t) (2*G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) (by omega)
      w v B0 B8
    rw [he] at u
    change x R _ = _ at u
    rwa [show 2*G+t+b-(2*G+t)=b by omega] at u
  have corners (l : ℕ) (_hl : 1 ≤ l) (hle : l ≤ j+1) : x R (2^(j+3)-2^l) = true := by
    by_cases he : l = j+1
    · rw [he,show 2^(j+3)-2^(j+1) = 8*G-2*G by omega]
      rw [show 8*G-2*G=6*G by omega]
      exact hB
    have hle' : 2^l ≤ 2^j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hl0 : 0 < 2^l := by positivity
    have hp := cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega)
      (x R) (htight _) (2*G-2^l) (by omega)
    have hx := hp.2 (by simp only [Nat.add_sub_cancel]; omega) (upper _ (by omega) (by omega))
    rwa [show 2*G-2^l+2^(j+3)-2^(j+1)=2^(j+3)-2^l by omega] at hx
  intro b hb
  have y := cycle_power_dyadic_high_corners_imp_final_segment (j+3) x htight hexact hcover
    R (j+1) (by omega) corners (2*G-1-b) (by omega)
  rw [show 2^(j+3)-1-(2*G-1-b)=6*G+b by omega] at y
  by_cases h : G ≤ b
  · exact upper b h hb
  have hp := cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega)
    (x R) (htight _) b (by omega)
  exact hp.1 (by simp only [Nat.add_sub_cancel]; omega)
    (by rwa [show b+2^(j+3)-2^(j+1)=6*G+b by omega])
