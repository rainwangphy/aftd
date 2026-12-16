import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowFarClassLowCorners
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightNoHalfVertexOfLowCorners
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightTopLowPowerOfTwo

/-!
# cycle_power_dyadic_full_class_right_no_half_vertex

Topic: combinatorics   Node: 3ded0f9864f2

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1); no claim about the open problem itself.

Let D = 2^(j+3), H = 2^(j+2) = D/2, and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Suppose the class rooted at p is full: it contains every offset b < D. Then for 1 <= r < 2^(j+1) = H/2 the class rooted at p + r does not contain the offset H - r, that is, the vertex p + H.
-/

theorem cycle_power_dyadic_full_class_right_no_half_vertex (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true) :
    ∀ r : ℕ, 1 ≤ r → r < 2^(j+1) → x (p + (r : ℤ)) (2^(j+2) - r) = false := by
  intro r hr1 hr
  by_contra hne
  have hT : x (p + (r : ℤ)) (2^(j+2) - r) = true := (Bool.not_eq_false _).mp hne
  have hlo : 2^(Nat.log 2 r) ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hhi : r < 2^(Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
  have es : (2:ℕ)^(Nat.log 2 r + 1) = 2*2^(Nat.log 2 r) := by ring
  by_cases hp : 2^(Nat.log 2 r) = r
  · have htj : Nat.log 2 r < j + 1 := by
      refine (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp ?_
      omega
    have hrj : r ≤ 2^j := by
      rw [← hp]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 := cycle_power_dyadic_full_class_top_low_far_class_low_corners j x htight hexact hcover p hfull r hr1 hrj hT
    have := cycle_power_dyadic_full_class_right_no_half_vertex_of_low_corners j x htight hexact
      hcover p hfull h3 r hr1 hr
    rw [this] at hT
    exact Bool.false_ne_true hT
  · have := cycle_power_dyadic_full_class_right_top_low_power_of_two j x htight hexact hcover
      p hfull r hr (Nat.log 2 r + 1) (by omega) hhi
    rw [this] at hT
    exact Bool.false_ne_true hT
