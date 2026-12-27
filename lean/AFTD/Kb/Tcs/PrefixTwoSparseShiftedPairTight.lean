import AFTD.Prelude

/-!
# prefix_two_sparse_shifted_pair_tight

Topic: combinatorics   Node: b3585fc4f0f1

Provenance: original. Related work: OP-4561, IN-2963. Compare https://arxiv.org/pdf/2612.08645 conjecture 2 and §6. Experiments 83184 and 83206 with signed_box_trace. The obstruction concerns the integral signing lemma with isolated double steps. It does not force the full dyadic upper bound.

There are no two integer trajectories x and y in the interval [0,3] at times 0 through 11 with the following steps, allowing arbitrary starts. For j from 0 to 5 the step from time 2j to time 2j+1 changes x by ±1, and changes y by the same increment when j is even and its negative when j is odd. For j from 0 to 4 the step from 2j+1 to 2j+2 changes x by ±2 and leaves y unchanged.
-/

set_option maxHeartbeats 1000000

private theorem psBlock (z w y b j : ℤ)
    (hz : 0 ≤ z ∧ z ≤ 3) (hw : 0 ≤ w ∧ w ≤ 3)
    (ha : b = 1 ∨ b = -1) (hb : 0 ≤ z+b ∧ z+b ≤ 3)
    (hc : (3-w)-(z+b) = 2 ∨ (3-w)-(z+b) = -2)
    (h : (z%2 = 0 ∧ j+z-2 ≤ y) ∨ (z%2 = 1 ∧ y ≤ 2+z-j)) :
    (w%2 = 0 ∧ (j+1)+w-2 ≤ y+b) ∨ (w%2 = 1 ∧ y+b ≤ 2+w-(j+1)) := by
  obtain ⟨hlo,hhi⟩ := hz
  interval_cases z <;> rcases ha with rfl|rfl <;> omega

theorem prefix_two_sparse_shifted_pair_tight :
    ¬ ∃ x y : ℕ → ℤ, (∀ t ≤ 11, (0 ≤ x t ∧ x t ≤ 3) ∧ (0 ≤ y t ∧ y t ≤ 3)) ∧
      (∀ j < 6, |x (2*j+1) - x (2*j)| = 1 ∧
        y (2*j+1) - y (2*j) = if j%2 = 0 then x (2*j+1) - x (2*j)
          else x (2*j) - x (2*j+1)) ∧
      (∀ j < 5, |x (2*j+2) - x (2*j+1)| = 2 ∧ y (2*j+2) = y (2*j+1)) := by
  rintro ⟨x,y,h,a,d⟩
  let z (j : ℕ) := if j%2 = 0 then x (2*j) else 3-x (2*j)
  have hz (j : ℕ) (hj : j ≤ 5) : 0 ≤ z j ∧ z j ≤ 3 := by
    have := h (2*j) (by omega)
    unfold z
    split <;> omega
  have inv (j : ℕ) (hj : j ≤ 5) :
      (z j%2 = 0 ∧ (j:ℤ)+z j-2 ≤ y (2*j)) ∨
      (z j%2 = 1 ∧ y (2*j) ≤ 2+z j-j) := by
    induction j with
    | zero =>
      have := hz 0 (by decide)
      have := (h (2*0) (by decide)).2
      omega
    | succ j ih =>
      obtain ⟨ha,hb⟩ := a j (by omega)
      obtain ⟨hc,hd⟩ := d j hj
      rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)] at ha
      rw [abs_eq (by norm_num : (0:ℤ) ≤ 2)] at hc
      have he := (h (2*j+1) (by omega)).1
      have eq : 2*(j+1) = 2*j+2 := by omega
      have step := psBlock _ _ (y (2*j)) (y (2*j+1) - y (2*j)) (j:ℤ)
        (hz j (by omega)) (hz (j+1) hj)
      have L := ih (by omega)
      rw [Nat.cast_succ,eq,hd]
      rw [show y (2*j+1) = y (2*j) + (y (2*j+1) - y (2*j)) by omega]
      refine step ?_ ?_ ?_ L
      · split at hb <;> omega
      · unfold z
        split_ifs at hb ⊢ <;> omega
      unfold z
      rw [eq]
      split_ifs at hb ⊢ <;> omega
  have l := inv 5 le_rfl
  have c := h 11 le_rfl
  have f := h 10 (by omega)
  have q := a 5 (by decide)
  norm_num [z,abs_eq_max_neg] at l q
  omega
