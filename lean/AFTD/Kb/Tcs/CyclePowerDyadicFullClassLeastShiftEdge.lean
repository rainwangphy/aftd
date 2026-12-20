import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightNearHalfNoTopLow
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTranslatedEndgame
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassShiftCoverBlock
import AFTD.Kb.Tcs.CyclePowerDyadicHalfClassNoLastLowOfPair
import AFTD.Kb.Tcs.CyclePowerDyadicFarClassLowCornersOfFirstBlock
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassEarlyEdgeCollision
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTranslatedExceptionNoLastLow
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTranslatedExceptionCorners

/-!
# cycle_power_dyadic_full_class_least_shift_edge

Topic: combinatorics   Node: 55ffb1d91d9f

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

Write G = 2^j, Q = 2G, H = 4G and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, let G ≥ 2 and p be full. Suppose 1 ≤ t < G is the first shift with p+H+t in a class rooted at p+r, t < r < Q. Then G ≤ 2t and r=G+t. Moreover some p+b with Q ≤ b < Q+t contains both p+H+t−1 and p+D+t.
-/

theorem cycle_power_dyadic_full_class_least_shift_edge (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (t r : ℕ) (ht : 1 ≤ t) (ht' : t < G) (hr : t < r) (hr' : r < 2*G)
    (hfull : ∀ b < 2^(j+3), x p b = true)
    (hmin : ∀ e s : ℕ, e < t → e < s → s < 2*G → x (p+(s:ℤ)) (4*G+e-s) = false)
    (hT : x (p+(r:ℤ)) (4*G+t-r) = true) :
    G ≤ 2*t ∧ r = G+t ∧
      ∃ b : ℕ, 2*G ≤ b ∧ b < 2*G+t ∧ x (p+(b:ℤ)) (4*G+t-1-b) = true ∧
        x (p+(b:ℤ)) (8*G+t-b) = true := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  have hu : r ≤ G+t := by
    by_contra! h
    have no := cycle_power_dyadic_full_class_right_near_half_no_top_low j x htight hexact
      hcover p hfull r t (by omega) (by omega)
    rw [show 2^(j+2)-r+t=4*G+t-r by omega] at no
    exact Bool.false_ne_true (no.symm.trans hT)
  have T8 := hH r (4*G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) hT
  obtain ⟨b,hb,hb',b4,b8⟩ := cov (4*G+t-1) (8*G+t) (by omega) (by omega) (by omega)
  have hble : 2*G ≤ b := by
    by_contra! h
    have no := hmin (t-1) b (by omega) (by omega) h
    rw [show 4*G+(t-1)-b=4*G+t-1-b by omega] at no
    exact Bool.false_ne_true (no.symm.trans b4)
  have hblt : b ≤ 2*G+t := by
    by_contra! h
    have y := lH b (4*G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) b8
    have := oH b r (4*G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega)
      (by omega) y b8 hT T8
    omega
  let P := p+(t:ℤ)
  have hf : ∀ a < 2^(j+3), x (P-(t:ℤ)) a = true := by simpa [P] using hfull
  have T : x (P+((r-t:ℕ):ℤ)) (2^(j+2)-(r-t)) = true := by
    rw [show P+((r-t:ℕ):ℤ) = p+(r:ℤ) by unfold P; omega,
      show 2^(j+2)-(r-t)=4*G+t-r by omega]
    exact hT
  have finish := cycle_power_dyadic_full_class_translated_endgame j x htight hexact hcover
    P t (by omega) hf (r-t) (by omega) (by omega) T
  by_cases he : b = 2*G+t
  · exfalso
    have eq : P+((2^(j+1):ℕ):ℤ) = p+(b:ℤ) := by unfold P; omega
    have hch : x (P+((2^(j+1):ℕ):ℤ)) (2^(j+1)-1) = true ∧
        x (P+((2^(j+1):ℕ):ℤ)) (2^(j+3)-2^(j+1)) = true := by
      rw [eq,show 2^(j+1)-1=4*G+t-1-b by omega,show 2^(j+3)-2^(j+1)=8*G+t-b by omega]
      exact ⟨b4,b8⟩
    have block : ∀ a < 2^(j+1), x (P+((2^(j+1):ℕ):ℤ)) a = true := by
      rw [eq, he, eQ]
      apply cycle_power_dyadic_full_class_shift_cover_block j x htight hexact hcover
        p G hG hg t r ht' hr hr' hfull hmin hT
      rw [← he,show 6*G=8*G+t-b by omega]
      exact b8
    exact finish (cycle_power_dyadic_half_class_no_last_low_of_pair j x htight hexact hcover
      P (r-t) (by omega) (by omega) hch T)
      (cycle_power_dyadic_far_class_low_corners_of_first_block j x htight hexact hcover
        P (r-t) (by omega) (by omega) block T)
  by_cases hedge : r = G+t
  · refine ⟨?_,hedge,b,hble,by omega,b4,b8⟩
    by_contra! h
    apply cycle_power_dyadic_full_class_early_edge_collision j x htight hexact hcover p
      G hG hg t b ht h hble (by omega) hfull b4 b8
    rw [← hedge,show 3*G=4*G+t-r by omega]
    exact hT
  exfalso
  let q := t-1
  have eqq : q+1=t := by unfold q; omega
  let A := p+(q:ℤ)
  have hf' : ∀ a < 2^(j+3), x (A-(q:ℤ)) a = true := by simpa [A] using hfull
  have h4 : x (A+((b-q:ℕ):ℤ)) (4*G-(b-q)) = true := by
    rw [show A+((b-q:ℕ):ℤ) = p+(b:ℤ) by unfold A; omega,
      show 4*G-(b-q)=4*G+t-1-b by omega]
    exact b4
  have hT' : x (A+((r-q:ℕ):ℤ)) (4*G+1-(r-q)) = true := by
    rw [show A+((r-q:ℕ):ℤ) = p+(r:ℤ) by unfold A; omega,
      show 4*G+1-(r-q)=4*G+t-r by omega]
    exact hT
  apply finish
  · rw [show P+((2^(j+1):ℕ):ℤ)=A+((2*G+1:ℕ):ℤ) by unfold P A; omega,eH]
    exact cycle_power_dyadic_full_class_translated_exception_no_last_low j x htight hexact
      hcover A G hG hg q (b-q) (by omega) (by omega) (by omega) hf' h4
      (r-q) (by omega) (by omega) hT'
  · rw [show P+((2^(j+2):ℕ):ℤ)=A+((4*G+1:ℕ):ℤ) by unfold P A; omega]
    intro l hl hl'
    exact cycle_power_dyadic_full_class_translated_exception_corners j x htight hexact
      hcover A G hG hg q (b-q) (by omega) (by omega) (by omega) hf' h4
      (r-q) (by omega) (by omega) hT' l hl (by omega)
