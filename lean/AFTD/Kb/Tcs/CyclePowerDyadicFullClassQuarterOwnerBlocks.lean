import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicHighCornersImpFinalSegment

/-!
# cycle_power_dyadic_full_class_quarter_owner_blocks

Topic: combinatorics   Node: e696105cc476

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the first shifted vertex next to a full class in cycle_power_dyadic_full_class_right_no_inner_offset. Uses exact dyadic ownership and ordinary coverage without any vertex count.

Write G = 2^j ≥ 2 and D = 8G. In a tight, exactly and fully covered dyadic class model with a full class at p, if the class at p+2G contains p+4G then it contains its first and last 2G offsets.
-/

theorem cycle_power_dyadic_full_class_quarter_owner_blocks (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (hfull : ∀ b < 2^(j+3), x p b = true) (hq : x (p + ((2*G:ℕ):ℤ)) (2*G) = true) :
    ∀ b < 2*G, x (p + ((2*G:ℕ):ℤ)) b = true ∧
      x (p + ((2*G:ℕ):ℤ)) (6*G+b) = true := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  have F (v : ℕ) (hv : v < 8*G) : X 0 v := by simpa [X] using hfull v (by omega)
  have Q4 : X (2*G) (4*G) := by
    change x _ _ = _
    rwa [show 4*G-2*G = 2*G by omega]
  have Q8 := hH (2*G) (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) Q4
  let R := p + ((2*G:ℕ):ℤ)
  have Q0 : X (2*G) (2*G) := by
    have := hexact 0 (by omega) R
    simp at this
    simpa [X,R] using this.1
  have upper (b : ℕ) (hb : G ≤ b) (hb' : b < 2*G) : x R b = true := by
    obtain ⟨s,hs,hs',u,v⟩ := cov (2*G+b) (8*G) (by omega) (by omega) (by omega)
    by_cases h : s ≤ b
    · have w := hH s (2*G+b) (6*G+b) (by omega) (by omega) (by omega) (by omega) u
      have := oH s 0 (2*G+b) (6*G+b) (by omega) (by omega) (by omega) (by omega) (by omega)
        u w (F _ (by omega)) (F _ (by omega))
      omega
    by_cases ht : 2*G < s
    · have w := lH s (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) v
      have := oH s (2*G) (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) (by omega)
        w v Q4 Q8
      omega
    have w := lQ s (2*G) (8*G) (by omega) (by omega) (by omega) (by omega) v
    have he := oQ s (2*G) (2*G) (8*G) (by omega) (by omega) (by omega) (by omega) (by omega)
      w v Q0 Q8
    rw [he] at u
    simpa [R] using u
  have corners (l : ℕ) (_hl : 1 ≤ l) (hle : l ≤ j+1) : x R (2^(j+3)-2^l) = true := by
    by_cases he : l = j+1
    · rw [he,show 2^(j+3)-2^(j+1) = 8*G-2*G by omega]
      exact Q8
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
  refine ⟨?_,y⟩
  by_cases h : G ≤ b
  · exact upper b h hb
  have hp := cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega)
    (x R) (htight _) b (by omega)
  exact hp.1 (by simp only [Nat.add_sub_cancel]; omega)
    (by rwa [show b+2^(j+3)-2^(j+1)=6*G+b by omega])
