import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowDyadicChain
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowDyadicChainUpperHalf
import AFTD.Kb.Tcs.CyclePowerDyadicCornerStep

/-!
# cycle_power_dyadic_full_class_top_low_dyadic_chain_corners

Topic: combinatorics   Node: 126695271432

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-12); no claim about the open problem itself.

Let D = 2^(j+3) and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Write H = D/2 and suppose the class rooted at p is full: it contains every offset b < D. Let 1 <= r < H/2 and suppose the class rooted at p + r contains the offset H - r (the vertex p + H). Then for every i <= j+1 the class rooted at p + 2^i contains all its corners: the offsets 2^l - 1 for l <= i.
-/

theorem cycle_power_dyadic_full_class_top_low_dyadic_chain_corners (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r < 2^(j+1))
    (hT : x (p + (r : ℤ)) (2^(j+2) - r) = true) :
    ∀ i, i ≤ j+1 → ∀ l, l ≤ i → x (p + ((2^i : ℕ) : ℤ)) (2^l - 1) = true := by
  have hch := cycle_power_dyadic_full_class_top_low_dyadic_chain j x htight hexact hcover p hfull
    r hr1 hr hT
  have hup := cycle_power_dyadic_full_class_top_low_dyadic_chain_upper_half j x htight hexact hcover
    p hfull r hr1 hr hT
  have hzero : ∀ q : ℤ, x q 0 = true := by
    intro q
    have h := hexact 0 (by omega) q
    simp at h
    exact h.1
  intro i
  induction i with
  | zero =>
    intro _ l hl
    have hl0 : l = 0 := by omega
    subst hl0
    have h := hzero (p + ((2^0 : ℕ) : ℤ))
    simpa using h
  | succ i ih =>
    intro hi l hl
    have IH := ih (by omega)
    have hI : (2:ℕ)^(i+1) = 2*2^i := by ring
    have hi0 : 0 < 2^i := by positivity
    rcases Nat.lt_or_ge l i with hlt | hge
    · have hpl : 2^l < 2^i := Nat.pow_lt_pow_right (by norm_num) hlt
      have hL : (2:ℕ)^(l+1) = 2*2^l := by ring
      have hl0 : 0 < 2^l := by positivity
      have hID : 2^(i+1) ≤ 2^(j+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hD : (2:ℕ)^(j+3) = 2*2^(j+2) := by ring
      have h1 := hup i (by omega) (2^(i+1) - 1 - 2^l) (by omega) (by omega)
      have hpA := cycle_power_dyadic_tight_class_parent (j+3) (i+1) (by omega) (by omega)
        (x (p + ((2^(i+1) : ℕ) : ℤ))) (htight (p + ((2^(i+1) : ℕ) : ℤ))) (2^(i+1) - 1 - 2^l) (by omega)
      simp only [Nat.add_sub_cancel] at hpA
      have h2 := hpA.2 (by omega) h1
      have hpL := cycle_power_dyadic_tight_class_parent (j+3) (l+1) (by omega) (by omega)
        (x (p + ((2^(i+1) : ℕ) : ℤ))) (htight (p + ((2^(i+1) : ℕ) : ℤ))) (2^l - 1) (by omega)
      simp only [Nat.add_sub_cancel] at hpL
      exact hpL.1 (by omega)
        (by rwa [show 2^l - 1 + 2^(j+3) - 2^(l+1) = 2^(i+1) - 1 - 2^l + 2^(j+3) - 2^(i+1) by omega])
    · rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · obtain rfl : l = i := heq.symm
        have hne : p + ((2^(l+1) : ℕ) : ℤ) ≠ p + ((2^l : ℕ) : ℤ) := by
          intro h
          have h' : ((2^(l+1) : ℕ) : ℤ) = ((2^l : ℕ) : ℤ) := add_left_cancel h
          have h'' : (2^(l+1) : ℕ) = 2^l := by exact_mod_cast h'
          omega
        exact (cycle_power_dyadic_corner_step j x htight hexact hcover p l (by omega) IH
          (p + ((2^(l+1) : ℕ) : ℤ)) 0 (by positivity) (by simp) (hzero _)
          (by rw [Nat.zero_add]; exact (hch (l+1) hi).2) hne).2
      · have hli : l = i+1 := by omega
        subst hli
        exact (hch (i+1) hi).1
