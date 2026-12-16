import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicCornerDescendsAlone

/-!
# cycle_power_dyadic_corners_of_corner_pair

Topic: combinatorics   Node: c723ff139b67

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1); no claim about the open problem itself.

Let D = 2^m and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent m (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < m and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Let k + 3 <= m. If the class rooted at h contains the offsets 4*2^k - 1 and D - 2*2^k - 1, then for every i <= k it contains the offsets 2^i - 1 and D - 2^i - 1.
-/

theorem cycle_power_dyadic_corners_of_corner_pair (m : ℕ)
    (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (h : ℤ) : ∀ k : ℕ, k + 3 ≤ m → x h (4*2^k - 1) = true → x h (2^m - 2*2^k - 1) = true →
      ∀ i, i ≤ k → x h (2^i - 1) = true ∧ x h (2^m - 2^i - 1) = true := by
  intro k
  induction k with
  | zero =>
    intro hk h1 h2 i hi
    obtain rfl : i = 0 := by omega
    have d := cycle_power_dyadic_corner_descends_alone m 0 hk x htight hexact hcover h h1 h2
    exact ⟨d.1, d.2.2⟩
  | succ n ih =>
    intro hk h1 h2 i hi
    have d := cycle_power_dyadic_corner_descends_alone m (n+1) hk x htight hexact hcover h h1 h2
    have en : (2:ℕ)^(n+1) = 2*2^n := by ring
    rcases Nat.lt_or_ge i (n+1) with hlt | hge
    · refine ih (by omega) ?_ ?_ i (by omega)
      · have := d.2.1
        rwa [show 2*2^(n+1) - 1 = 4*2^n - 1 by omega] at this
      · have := d.2.2
        rwa [show 2^m - 2^(n+1) - 1 = 2^m - 2*2^n - 1 by omega] at this
    · obtain rfl : i = n+1 := by omega
      exact ⟨d.1, d.2.2⟩
