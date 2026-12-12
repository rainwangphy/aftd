import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowDyadicChain

/-!
# cycle_power_dyadic_full_class_right_top_low_power_of_two

Topic: combinatorics   Node: 3b6c868599c6

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-12); no claim about the open problem itself.

Let D = 2^(j+3), H = D/2 = 2^(j+2), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Suppose the class rooted at p is full: it contains every offset b < D. Let r < H/2 lie strictly between two consecutive powers of two: 2^K < 2r and r < 2^K for some K. Then the class rooted at p + r does not contain the offset H - r. (So right of a full class, a class at distance r < H/2 can contain the vertex p + H only if r is a power of two.)
-/

theorem cycle_power_dyadic_full_class_right_top_low_power_of_two (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (r : ℕ) (hr : r < 2^(j+1)) (K : ℕ) (hK1 : 2^K < 2*r) (hK2 : r < 2^K) :
    x (p + (r : ℤ)) (2^(j+2) - r) = false := by
  by_contra hne
  have hT : x (p + (r : ℤ)) (2^(j+2) - r) = true := by
    cases h : x (p + (r : ℤ)) (2^(j+2) - r)
    · exact absurd h hne
    · rfl
  have e2 : (2:ℕ)^(j+2) = 2*2^(j+1) := by ring
  have e3 : (2:ℕ)^(j+3) = 4*2^(j+1) := by ring
  have hK0 : K ≠ 0 := by
    rintro rfl
    simp at hK1 hK2
    omega
  obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨K-1, by omega⟩
  have hkj : k + 1 < j + 2 := by
    refine (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp ?_
    omega
  have hI : (2:ℕ)^(k+1) = 2*2^k := by ring
  have hk0 : 0 < 2^k := by positivity
  have hch := cycle_power_dyadic_full_class_top_low_dyadic_chain j x htight hexact hcover p hfull
    r (by omega) hr hT (k+1) (by omega)
  -- the class at p + 2^(k+1) owns the rank-(k+1) pair ending at p + D
  have hpV := cycle_power_dyadic_tight_class_parent (j+3) (k+1) (by omega) (by omega)
    (x (p + ((2^(k+1) : ℕ) : ℤ))) (htight (p + ((2^(k+1) : ℕ) : ℤ))) 0 (by positivity)
  have hV2 : x (p + ((2^(k+1) : ℕ) : ℤ)) (0 + 2^(j+3) - 2^(k+1)) = true := by
    rw [Nat.zero_add]; exact hch.2
  have hV0 := hpV.1 (by positivity) hV2
  -- the class at p + r contains the vertex p + D and owns the same pair
  have hpT := cycle_power_dyadic_tight_class_parent (j+3) (j+1+1) (by omega) (by omega)
    (x (p + (r : ℤ))) (htight (p + (r : ℤ))) (2^(j+2) - r) (by omega)
  simp only [Nat.add_sub_cancel] at hpT
  have hTD := hpT.2 (by omega) hT
  have hle : 2^(k+1) ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpT2 := cycle_power_dyadic_tight_class_parent (j+3) (k+1) (by omega) (by omega)
    (x (p + (r : ℤ))) (htight (p + (r : ℤ))) (2^(k+1) - r) (by omega)
  simp only [Nat.add_sub_cancel] at hpT2
  have hTb := hpT2.1 (by omega)
    (by rwa [show 2^(k+1) - r + 2^(j+3) - 2^(k+1) = 2^(j+2) - r + 2^(j+3) - 2^(j+1+1) by omega])
  have := rt1h_own (j+3) x hexact (k+1) (by omega) (p + (r : ℤ)) (p + ((2^(k+1) : ℕ) : ℤ))
    (2^(k+1) - r) (2^(j+2) - r + 2^(j+3) - 2^(j+1+1)) 0 (0 + 2^(j+3) - 2^(k+1))
    (by omega) (by positivity) (by omega) rfl (by omega) hTb hTD hV0 hV2
  have h' : ((r : ℕ) : ℤ) = ((2^(k+1) : ℕ) : ℤ) := add_left_cancel this
  have h'' : r = 2^(k+1) := by exact_mod_cast h'
  omega
