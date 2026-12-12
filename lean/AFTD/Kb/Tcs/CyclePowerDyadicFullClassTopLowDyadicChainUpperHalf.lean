import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowDyadicChain

/-!
# cycle_power_dyadic_full_class_top_low_dyadic_chain_upper_half

Topic: combinatorics   Node: 931630179edf

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-12); no claim about the open problem itself.

Let D = 2^(j+3), H = D/2 = 2^(j+2), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Suppose the class rooted at p is full: it contains every offset b < D. Let 1 <= r < H/2 and suppose the class rooted at p + r contains the offset H - r (the vertex p + H). Then for every i <= j the class rooted at p + 2^(i+1) contains every offset a with 2^i <= a < 2^(i+1) (the upper half of its first 2^(i+1) offsets).
-/

theorem cycle_power_dyadic_full_class_top_low_dyadic_chain_upper_half (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r < 2^(j+1))
    (hT : x (p + (r : ℤ)) (2^(j+2) - r) = true) :
    ∀ i, i ≤ j → ∀ a, 2^i ≤ a → a < 2^(i+1) → x (p + ((2^(i+1) : ℕ) : ℤ)) a = true := by
  intro i hi a0 ha1 ha2
  have hch := cycle_power_dyadic_full_class_top_low_dyadic_chain j x htight hexact hcover p hfull
    r hr1 hr hT
  have hzero : ∀ q : ℤ, x q 0 = true := by
    intro q
    have h := hexact 0 (by omega) q
    simp at h
    exact h.1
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
  have hM := (hch (i+1) (by omega)).2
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
    by_cases cj : i = j
    · have h4 : (2:ℕ)^(j+2) = 4*E := by rw [← cj, hE]; ring
      have h2' : (2:ℕ)^(j+1) = 2*E := by rw [← cj, hE]; ring
      have hTD := (hparB (p + (r : ℤ)) (2^(j+2) - r) (by omega)).2 (by omega) hT
      have := rt1h_own (j+3) x hexact (i+1+1) (by omega) U (p + (r : ℤ)) (b + (2*E - a0))
        (b + (2^(j+3) - 2*E - a0)) (2^(j+2) - r) (2^(j+2) - r + 2^(j+3) - 2^(i+1+1))
        (by omega) (by omega) (by omega) rfl (by omega) u hu2 hT hTD
      omega
    · have hW := (hch (i+1+1) (by omega)).2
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
