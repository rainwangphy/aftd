import AFTD.Prelude

/-!
# carousel_shadow_ratio

Topic: combinatorics   Node: fb9ccb8612f4

Provenance: helper lemma. Step toward canonical_carousel_unique_maximizer, OP-4571. Conjecture 3 of arXiv:2103.07047.

For m at least five the ratio of the two-binomial counts for orders m and m−2 is strictly increasing with host size above or at m.
-/

namespace Cr
def B (m n : ℕ) : ℕ :=
  ((n+m)/2).choose m + ((n+m-1)/2).choose m
end Cr

namespace CrBin

lemma pascal (n k : ℕ) :
    (n+1).choose (k+1) = n.choose k + n.choose (k+1) := by
  rw [Nat.choose_succ_succ]

lemma step (n k : ℕ) :
    (k+1) * (n+1).choose (k+1) = (n+1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [pascal]; simp
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      rw [pascal (n+1) 0]
      simp at h ⊢; omega
    | succ k =>
      rw [pascal (n+1) (k+1)]
      calc
        _ = (k+1) * (n+1).choose (k+1) + (k+2) * (n+1).choose (k+2) +
            (n+1).choose (k+1) := by ring
        _ = (n+1) * n.choose k + (n+1) * n.choose (k+1) +
            (n+1).choose (k+1) := by rw [ih k,ih (k+1)]
        _ = _ := by rw [pascal n k]; ring

lemma down (k j : ℕ) :
    (k+1) * (k+j).choose (k+1) = j * (k+j).choose k := by
  have h := step (k+j) k
  rw [pascal] at h
  exact Nat.add_right_cancel (calc
    (k+1) * (k+j).choose (k+1) + (k+1) * (k+j).choose k =
        (k+1) * ((k+j).choose k + (k+j).choose (k+1)) := by ring
    _ = (k+j+1) * (k+j).choose k := h
    _ = j * (k+j).choose k + (k+1) * (k+j).choose k := by ring)

lemma across (k j : ℕ) :
    (j+1) * (k+j+1).choose k = (k+j+1) * (k+j).choose k := by
  have h (n t : ℕ) : (n+1) * n.choose t + t * (n+1).choose t =
      (n+1) * (n+1).choose t := by
    cases t with
    | zero => simp
    | succ t =>
      rw [step n t,pascal n t]
      ring
  exact Nat.add_right_cancel (calc
    (j+1) * (k+j+1).choose k + k * (k+j+1).choose k =
        (k+j+1) * (k+j+1).choose k := by ring
    _ = (k+j+1) * (k+j).choose k + k * (k+j+1).choose k := (h (k+j) k).symm)

lemma pair (k j : ℕ) :
    (k+2) * (k+1) * (k+j+1).choose (k+2) = (k+j+1) * j * (k+j).choose k := by
  calc
    _ = (k+1) * ((k+2) * (k+j+1).choose (k+2)) := by ring
    _ = (k+j+1) * ((k+1) * (k+j).choose (k+1)) := by
      rw [step (k+j) (k+1)]
      ring
    _ = _ := by rw [down]; ring

def factor (m n : ℕ) := ((n+m-1)/2) * ((n-m)/2+1)

lemma scaled {m n : ℕ} (hb : 5 ≤ m) (hn : m ≤ n) :
    m * (m-1) * Cr.B m n = factor m n * Cr.B (m-2) n := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = k+2 := ⟨m-2,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j : ℕ, n = k+2+2*j ∨ n = k+2+2*j+1 :=
    ⟨(n-(k+2))/2,by omega⟩
  have top := pair k (j+1)
  rw [show k+(j+1) = k+j+1 by omega] at top
  unfold Cr.B factor
  rw [show k+2-1 = k+1 by omega,show k+2-2 = k by omega,
    show (n+(k+2))/2 = k+j+1+1 by omega,show (n+k)/2 = k+j+1 by omega,
    show (n-(k+2))/2 = j by omega]
  rcases hj with h|h
  · rw [show (n+(k+2)-1)/2 = k+j+1 by omega,show (n+k-1)/2 = k+j by omega,
      mul_add ((k+2)*(k+1)),top,pair k j]
    calc
      _ = (k+j+1) * (j+1) * (k+j+1).choose k + (j+1) * (k+j+1).choose k +
          (k+j+1) * j * (k+j).choose k := by ring
      _ = _ := by rw [across k j]; ring
  · rw [show (n+(k+2)-1)/2 = k+j+1+1 by omega,show (n+k-1)/2 = k+j+1 by omega,
      mul_add ((k+2)*(k+1)),top,mul_add ((k+j+1+1)*(j+1))]

lemma increasing {m r n : ℕ} (hb : 5 ≤ m) (hr : m ≤ r) (hn : r < n) :
    factor m r < factor m n := by
  unfold factor
  have a : (r+m-1)/2 ≤ (n+m-1)/2 := by omega
  have b : (r-m)/2+1 ≤ (n-m)/2+1 := by omega
  have strict : (r+m-1)/2 < (n+m-1)/2 ∨ (r-m)/2+1 < (n-m)/2+1 := by omega
  rcases strict with l|l
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right l (by omega))
      (Nat.mul_le_mul_left _ b)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ a)
    (Nat.mul_lt_mul_of_pos_left l (by omega))

lemma positive {k n : ℕ} (h : k ≤ n) : 0 < Cr.B k n := by
  have p : 0 < ((n+k)/2).choose k := Nat.choose_pos (by omega)
  exact lt_of_lt_of_le p (Nat.le_add_right _ _)

end CrBin

open CrBin in
theorem carousel_shadow_ratio {r n m : ℕ} (hb : 5 ≤ m) (hr : m ≤ r)
    (hn : r < n) : Cr.B m r * Cr.B (m-2) n < Cr.B m n * Cr.B (m-2) r := by
  have lo : 0 < Cr.B (m-2) r := CrBin.positive (by omega)
  have hi : 0 < Cr.B (m-2) n := CrBin.positive (by omega)
  have up : m * (m-1) * (Cr.B m r * Cr.B (m-2) n) <
      m * (m-1) * (Cr.B m n * Cr.B (m-2) r) := by
    calc
      _ = factor m r * (Cr.B (m-2) r * Cr.B (m-2) n) := by
        rw [← mul_assoc,scaled hb hr,mul_assoc]
      _ < factor m n * (Cr.B (m-2) r * Cr.B (m-2) n) :=
        Nat.mul_lt_mul_of_pos_right (increasing hb hr hn) (Nat.mul_pos lo hi)
      _ = _ := by
        rw [← mul_assoc (m * (m-1)) (Cr.B m n),scaled hb (hr.trans hn.le)]
        ring
  exact lt_of_not_ge fun h => up.not_ge (Nat.mul_le_mul_left _ h)
