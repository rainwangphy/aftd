import AFTD.Prelude
import AFTD.Kb.Tcs.HammingCloseSkewSystem

/-!
# hamming_close_skew_bound_of_general_skew_bound

Topic: combinatorics   Node: 7e17f0e6a605

Provenance: helper lemma. Conditional reduction toward https://arxiv.org/html/2611.20820v1, Conjecture 5.9, using the ordinary skew hypothesis from https://arxiv.org/html/2607.17261v1, Theorem 2.2.

Any close-skew binary Hamming system has at most 2^r pairs whenever the ordinary skew bound holds at that radius and dimension.
-/

theorem hamming_close_skew_bound_of_general_skew_bound {n r k : ℕ}
    (v w : Fin k → Fin n → Bool) (h : hamming_close_skew_system r v w)
    (hGeneral : ∀ (m : ℕ) (a b : Fin m → Fin n → Bool),
      (∀ i, r + 1 ≤ hammingDist (a i) (b i)) →
      (∀ i j, i < j → hammingDist (a i) (b j) ≤ r) →
      m ≤ 2 ^ (r + 1)) :
    k ≤ 2 ^ r := by
  classical
  rcases h with ⟨hclose, hfar, hskew⟩
  let a : Fin (k + k) → Fin n → Bool := Fin.append v (fun i => w i.rev)
  let b : Fin (k + k) → Fin n → Bool := Fin.append w (fun i => v i.rev)
  have hdiag : ∀ i, r + 1 ≤ hammingDist (a i) (b i) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa [a, b, hammingDist_comm] using hfar j
    · intro j
      have heq : j.addNat k = Fin.natAdd k j := by
        ext
        simp [Nat.add_comm]
      simpa only [a, b, heq, Fin.append_right] using hfar j.rev
  have hcross : ∀ i j, i < j → hammingDist (a i) (b j) ≤ r := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro i j
      refine Fin.addCases ?_ ?_ j
      · intro j hij
        have hij' : i < j := by simpa only [Fin.lt_def, Fin.val_castAdd] using hij
        simpa [a, b, hammingDist_comm] using hskew j i hij'
      · intro j hij
        have heq : j.addNat k = Fin.natAdd k j := by
          ext
          simp [Nat.add_comm]
        simpa only [a, b, heq, Fin.append_left, Fin.append_right] using hclose i j.rev
    · intro i j
      refine Fin.addCases ?_ ?_ j
      · intro j hij
        exfalso
        have hi := i.isLt
        have hj := j.isLt
        simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
        omega
      · intro j hij
        have hij' : i < j := by
          simp only [Fin.lt_def, Fin.val_natAdd] at hij ⊢
          omega
        have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij'
        have heqi : i.addNat k = Fin.natAdd k i := by
          ext
          simp [Nat.add_comm]
        have heqj : j.addNat k = Fin.natAdd k j := by
          ext
          simp [Nat.add_comm]
        simpa only [a, b, heqi, heqj, Fin.append_right] using hskew i.rev j.rev hrev
  have hb := hGeneral (k + k) a b hdiag hcross
  rw [pow_succ] at hb
  omega
