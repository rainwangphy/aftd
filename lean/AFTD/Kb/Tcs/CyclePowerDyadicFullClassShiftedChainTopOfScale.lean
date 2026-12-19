import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicHighCornersImpFinalSegment
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightNoHalfVertex

/-!
# cycle_power_dyadic_full_class_shifted_chain_top_of_scale

Topic: combinatorics   Node: 94900c168d37

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Extends the shifted chain argument from the previous session using unshifted dyadic ownership and the high corner lemma. No vertex count hypothesis.

Write G = 2^j, H = 4G, D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary coverage let p be a full class. Take E = 2^i with 1 ≤ i ≤ j, E/2 < u ≤ E and u+1 ≠ E. If the class at p+u+1 contains p+H+1, then the class at p+1+H/2 contains p+H and p+D+1.
-/

theorem cycle_power_dyadic_full_class_shifted_chain_top_of_scale (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (i u : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hu : 2^i < 2*u) (hue : u ≤ 2^i)
    (hne : u + 1 ≠ 2^i)
    (hT : x (p + (u : ℤ) + 1) (2^(j+2) - u) = true) :
    x (p + ((2^(j+1) : ℕ) : ℤ) + 1) (2^(j+1) - 1) = true ∧
    x (p + ((2^(j+1) : ℕ) : ℤ) + 1) (2^(j+3) - 2^(j+1)) = true := by
  have hzero (u : ℤ) : x u 0 = true := by
    have h := hexact 0 (by omega) u
    simp at h
    exact h.1
  have step : ∀ i, i ≤ j+1 → ∀ (W : ℤ) (b0 : ℕ), b0 < 2^(i+1) →
      W + (b0 : ℤ) = p + ((2^(i+1) : ℕ) : ℤ) → x W b0 = true →
      x W (b0 + 2^(j+3) - 2^(i+1)) = true →
      (∀ s : ℕ, 2^i < s → s < 2^(i+1) → W ≠ p + (s : ℤ)) →
      x (p + ((2^i : ℕ) : ℤ)) (2^i - 1) = true ∧
        x (p + ((2^i : ℕ) : ℤ)) (2^(j+3) - 2^i) = true := by
    intro i hi W b0 hb0 hWv hW1 hW2 hWn
    have hpar := fun (q : ℤ) (a : ℕ) (ha : a < 2^(i+1)) =>
      cycle_power_dyadic_tight_class_parent (j+3) (i+1) (by omega) (by omega) (x q) (htight q) a ha
    simp only [Nat.add_sub_cancel] at hpar
    obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2^i := ⟨_, rfl⟩
    have hI : 2^(i+1) = 2*E := by rw [hE]; ring
    have hE1 : 1 ≤ E := by rw [hE]; exact Nat.one_le_two_pow
    have hED : 2*E ≤ 2^(j+2) := by
      rw [← hI]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hD : (2:ℕ)^(j+3) = 2*2^(j+2) := by ring
    rw [← hE] at hpar hWn ⊢
    obtain ⟨a, ha, hu1, hu2⟩ := hcover (2^(j+3) - 2*E + 1) (by omega) (by omega)
      (p + ((2*E : ℕ) : ℤ) - 1)
    obtain ⟨U, hU⟩ : ∃ U : ℤ, U = p + ((2*E : ℕ) : ℤ) - 1 - (a : ℤ) := ⟨_, rfl⟩
    rw [← hU] at hu1 hu2
    by_cases c1 : E ≤ a
    · exfalso
      have u := (hpar U a (by omega)).2 c1 hu1
      have := rt1h_own (j+3) x hexact (i+1) (by omega) U p a (a + 2^(j+3) - 2^(i+1))
        (2*E - 1) (2^(j+3) - 1)
        (by omega) (by omega) rfl (by omega) (by omega) hu1 u
        (hfull _ (by omega)) (hfull _ (by omega))
      omega
    by_cases c2 : a + 1 < E
    · exfalso
      have u := (hpar U (a+1) (by omega)).1 (by omega)
        (by rwa [show a + 1 + 2^(j+3) - 2^(i+1) = a + (2^(j+3) - 2*E + 1) by omega])
      have hUW := rt1h_own (j+3) x hexact (i+1) (by omega) U W (a+1) (a + (2^(j+3) - 2*E + 1))
        b0 (b0 + 2^(j+3) - 2^(i+1))
        (by omega) hb0 (by omega) rfl (by rw [hWv]; omega) u hu2 hW1 hW2
      exact hWn (2*E - 1 - a) (by omega) (by omega) (by omega)
    · have hUE : U = p + ((E : ℕ) : ℤ) := by omega
      rw [← hUE]
      refine ⟨?_, ?_⟩
      · rwa [show E - 1 = a by omega]
      · rwa [show 2^(j+3) - E = a + (2^(j+3) - 2*E + 1) by omega]
  have upper : ∀ k, k < j → x (p + ((2^(k+1+1) : ℕ) : ℤ)) (2^(j+3) - 2^(k+1+1)) = true →
      x (p + ((2^(k+1) : ℕ) : ℤ)) (2^(j+3) - 2^(k+1)) = true →
      ∀ a0, 2^k ≤ a0 → a0 < 2^(k+1) → x (p + ((2^(k+1) : ℕ) : ℤ)) a0 = true := by
    intro i hi hW hM a0 ha1 ha2
    have hparA := fun (q : ℤ) (a : ℕ) (ha : a < 2^(i+1)) =>
      cycle_power_dyadic_tight_class_parent (j+3) (i+1) (by omega) (by omega) (x q) (htight q) a ha
    have hparB := fun (q : ℤ) (a : ℕ) (ha : a < 2^(i+1+1)) =>
      cycle_power_dyadic_tight_class_parent (j+3) (i+1+1) (by omega) (by omega) (x q) (htight q) a ha
    simp only [Nat.add_sub_cancel] at hparA hparB
    obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2^i := ⟨_, rfl⟩
    have hI : 2^(i+1) = 2*E := by rw [hE]; ring
    have hII : 2^(i+1+1) = 4*E := by rw [hE]; ring
    have hE1 : 1 ≤ E := by rw [hE]; exact Nat.one_le_two_pow
    have hED : 4*E ≤ 2^(j+2) := by
      rw [← hII]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hD : (2:ℕ)^(j+3) = 2*2^(j+2) := by ring
    have hj1 : (2:ℕ)^(j+2) = 2*2^(j+1) := by ring
    rw [← hE] at ha1 hparA
    -- the class at p + 2E owns the rank-(i+1) pair ending at p + D
    -- cover the pair (p + 2E + a0, p + D)
    obtain ⟨b, hb, hu1, hu2⟩ := hcover (2^(j+3) - 2*E - a0) (by omega) (by omega)
      (p + ((2*E + a0 : ℕ) : ℤ))
    obtain ⟨U, hU⟩ : ∃ U : ℤ, U = p + ((2*E + a0 : ℕ) : ℤ) - (b : ℤ) := ⟨_, rfl⟩
    rw [← hU] at hu1 hu2
    by_cases c1 : 2*E ≤ b
    · exfalso
      have u := (hparB U b (by omega)).2 (by omega) hu1
      have := rt1h_own (j+3) x hexact (i+1+1) (by omega) U p b (b + 2^(j+3) - 2^(i+1+1))
        (2*E + a0) (2*E + a0 + 2^(j+3) - 2^(i+1+1))
        (by omega) (by omega) rfl rfl (by omega) hu1 u
        (hfull _ (by omega)) (hfull _ (by omega))
      omega
    by_cases c2 : b < a0
    · exfalso
      -- the coverer is rooted more than 2E above p and owns the rank-(i+2) pair ending at p + D
      have u := (hparB U (b + (2*E - a0)) (by omega)).1 (by omega)
        (by rwa [show b + (2*E - a0) + 2^(j+3) - 2^(i+1+1) = b + (2^(j+3) - 2*E - a0) by omega])
      have hW0 := hzero (p + ((2^(i+1+1) : ℕ) : ℤ))
      have := rt1h_own (j+3) x hexact (i+1+1) (by omega) U (p + ((2^(i+1+1) : ℕ) : ℤ))
        (b + (2*E - a0)) (b + (2^(j+3) - 2*E - a0)) 0 (2^(j+3) - 2^(i+1+1))
        (by omega) (by omega) (by omega) (by omega) (by omega) u hu2 hW0 hW
      omega
    · -- the coverer owns the rank-(i+1) pair ending at p + D, so it is the class at p + 2E
      have u := (hparA U (b - a0) (by omega)).1 (by omega)
        (by rwa [show b - a0 + 2^(j+3) - 2^(i+1) = b + (2^(j+3) - 2*E - a0) by omega])
      have hUM := rt1h_own (j+3) x hexact (i+1) (by omega) U (p + ((2^(i+1) : ℕ) : ℤ))
        (b - a0) (b + (2^(j+3) - 2*E - a0)) 0 (2^(j+3) - 2^(i+1))
        (by omega) (by omega) (by omega) (by omega) (by omega) u hu2
        (hzero _) hM
      have hba : b = a0 := by omega
      rw [hUM, hba] at hu1
      exact hu1
  have hj2 : (2:ℕ)^(j+2) = 2*2^(j+1) := by ring
  have hj3 : (2:ℕ)^(j+3) = 4*2^(j+1) := by ring
  have hq : 2^i ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hij
  have hj1 : (2:ℕ)^(j+1) = 2*2^j := by ring
  have hq1 : 2 ≤ 2^i := Nat.one_lt_two_pow (by omega)
  let T := p + (u : ℤ) + 1
  have hTD : x T (2^(j+3)-u) = true := by
    have h := cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega)
      (x T) (htight T) (2^(j+2)-u) (by omega)
    have hh := h.2 (by change 2^(j+1) ≤ _; omega) hT
    rwa [show 2^(j+2)-u+2^(j+3)-2^(j+2) = 2^(j+3)-u by omega] at hh

  have hlo : x T (2^i-u) = true := by
    obtain ⟨k,hk⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
    have hK : (2:ℕ)^i = 2*2^k := by rw [hk]; ring
    have h := cycle_power_dyadic_tight_class_parent (j+3) i (by omega) (by omega)
      (x T) (htight T) (2^i-u) (by omega)
    rw [show i - 1 = k by omega] at h
    exact h.1 (by omega) (by rwa [show 2^i-u+2^(j+3)-2^i = 2^(j+3)-u by omega])
  have exclude : x (p + ((2^(j+1) : ℕ) : ℤ)) (2^(j+3) - 2^(j+1)) ≠ true := by
    intro hbad
    have chain : ∀ n k : ℕ, k+n = j+1 →
        x (p + ((2^k : ℕ) : ℤ)) (2^(j+3) - 2^k) = true := by
      intro n
      induction n with
      | zero =>
        intro k hk
        rw [show k = j+1 by omega]
        exact hbad
      | succ n ih =>
        intro k hk
        have e : (2:ℕ)^(k+1) = 2*2^k := by ring
        exact (step k (by omega) (p + ((2^(k+1) : ℕ) : ℤ)) 0 (by positivity)
          (by simp) (hzero _) (by rw [Nat.zero_add]; exact ih (k+1) (by omega))
          (by intro s h1 h2 he; omega)).2
    have hit (k : ℕ) (hk : k ≤ j+1) := chain (j+1-k) k (by omega)
    have collision (a b : ℕ) (ha : a = 1) (hb : b = 1 + 2^(j+3) - 2^i)
        (hx : x (p + ((2^i : ℕ) : ℤ)) a = true)
        (hy : x (p + ((2^i : ℕ) : ℤ)) b = true) : False := by
      have := rt1h_own (j+3) x hexact i (by omega) (p + ((2^i : ℕ) : ℤ)) T
        a b (2^i-u) (2^(j+3)-u) (by omega) (by omega) (by omega) (by omega)
        (by unfold T; omega) hx hy hlo hTD
      unfold T at this
      omega
    clear hTD hT hlo
    obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
    have hK : (2:ℕ)^(k+1) = 2*2^k := by ring
    let R := p + ((2^(k+1) : ℕ) : ℤ)
    have hu := upper k (by omega) (hit _ (by omega)) (hit _ (by omega))
    have par := fun b hb => cycle_power_dyadic_tight_class_parent (j+3) (k+1)
      (by omega) (by omega) (x R) (htight _) b hb
    simp only [Nat.add_sub_cancel] at par
    have corners (l : ℕ) (_hl : 1 ≤ l) (hle : l ≤ k+1) : x R (2^(j+3)-2^l) = true := by
      by_cases he : l = k+1
      · rw [he]; exact hit _ (by omega)
      have hle' : 2^l ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hl0 : 0 < 2^l := by positivity
      have h := (par (2^(k+1)-2^l) (by omega)).2 (by omega)
        (hu _ (by omega) (by omega))
      rwa [show 2^(k+1)-2^l+2^(j+3)-2^(k+1) = 2^(j+3)-2^l by omega] at h
    have high := cycle_power_dyadic_high_corners_imp_final_segment (j+3) x htight hexact hcover
      R (k+1) (by omega) corners (2^(k+1)-2) (by omega)
    rw [show 2^(j+3)-1-(2^(k+1)-2) = 1+2^(j+3)-2^(k+1) by omega] at high
    have low : x R 1 = true := by
      by_cases h : 1 < 2^k
      · exact (par 1 (by omega)).1 h high
      · exact hu _ (by omega) (by omega)
    exact collision _ _ rfl rfl low high
  obtain ⟨a,ha,h1,h2⟩ := hcover (2^(j+2)+1) (by omega) (by omega) (p + ((2^(j+2) : ℕ) : ℤ))
  let U := p + ((2^(j+2) : ℕ) : ℤ) - (a : ℤ)
  have own := fun b hb => cycle_power_dyadic_tight_class_parent (j+3) (j+2)
    (by omega) (by omega) (x U) (htight _) b hb
  by_cases ge : 2^(j+1) ≤ a
  · exfalso
    by_cases eq : a = 2^(j+1)
    · apply exclude
      have u := (own a (by omega)).2 ge h1
      rwa [show U = p + ((2^(j+1) : ℕ) : ℤ) by unfold U; omega,
        show a + 2^(j+3) - 2^(j+2) = 2^(j+3)-2^(j+1) by omega] at u
    have no := cycle_power_dyadic_full_class_right_no_half_vertex j x htight hexact hcover
      p hfull (2^(j+2)-a) (by omega) (by omega)
    rw [show p + ((2^(j+2)-a : ℕ) : ℤ) = U by unfold U; omega,
      show 2^(j+2)-(2^(j+2)-a) = a by omega] at no
    exact Bool.false_ne_true (no.symm.trans h1)
  by_cases lt : a+1 < 2^(j+1)
  · exfalso
    have hut := (own (a+1) (by omega)).1 lt (by
      rw [show a+1+2^(j+3)-2^(j+2) = a+(2^(j+2)+1) by omega]; exact h2)
    have := rt1h_own (j+3) x hexact (j+2) (by omega) U T (a+1) (a+(2^(j+2)+1))
      (2^(j+2)-u) (2^(j+3)-u) (by omega) (by omega) (by omega) (by omega)
      (by unfold T U; omega) hut h2 hT hTD
    unfold T U at this
    omega
  change x U a = true at h1
  change x U (a+(2^(j+2)+1)) = true at h2
  rw [show p + ((2^(j+1) : ℕ) : ℤ) + 1 = U by unfold U; omega]
  exact ⟨by rwa [show 2^(j+1)-1=a by omega],
    by rwa [show 2^(j+3)-2^(j+1)=a+(2^(j+2)+1) by omega]⟩
