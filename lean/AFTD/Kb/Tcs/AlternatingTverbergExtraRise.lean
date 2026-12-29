import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.OrderTypeHomogeneousEvenCycle
import AFTD.Kb.Tcs.OrderTypeHomogeneousNoAlternation

/-!
# alternating_tverberg_extra_rise

Topic: combinatorics   Node: 11899b911eba

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Testing equality in the cyclic variation argument by transferring a separating test.

In dimension 2D on a cycle of Dsr points with s,r at least three, suppose a test is positive at offset r and at the end of each sr-block, and nonpositive r−1 slots before each block end. It must be positive at offset two.
-/

open scoped Fin.CommRing
set_option maxHeartbeats 3000000

private theorem alternating_tverberg_extra_swings {d n m : ℕ}
    (P : Fin n → Prop) (u v : Fin m → Fin n) (Z : Finset (Fin m))
    (hu : ∀ b ∈ Z, ¬ P (u b)) (hv : ∀ b ∈ Z, P (v b))
    (hle : ∀ b, u b ≤ v b) (hsep : ∀ b c, b < c → v b < u c)
    (hvar : ¬ ∃ f : Fin (d+2) ↪o Fin n, ∀ j, P (f j) ↔ j.val % 2 = 1) :
    Z.card ≤ (d+1)/2 := by
  by_contra! hZ
  let q : Fin (d+2) → Fin Z.card := fun j => ⟨j.val / 2, by omega⟩
  let b (j : Fin (d+2)) := Z.orderEmbOfFin rfl (q j)
  have hmem (j : Fin (d+2)) : b j ∈ Z := Z.orderEmbOfFin_mem rfl (q j)
  let f (j : Fin (d+2)) := if j.val % 2 = 1 then v (b j) else u (b j)
  have hs : StrictMono f := by
    intro j k hjk
    have hvjk : j.val < k.val := hjk
    by_cases hq : j.val / 2 = k.val / 2
    · have hb : b j = b k := congrArg (Z.orderEmbOfFin rfl) (show q j = q k from Fin.ext hq)
      have hlt : u (b k) < v (b k) :=
        lt_of_le_of_ne (hle _) fun he => hu _ (hmem k) (he.symm ▸ hv _ (hmem k))
      simp only [f, if_neg (show j.val % 2 ≠ 1 by omega),
        if_pos (show k.val % 2 = 1 by omega), hb]
      exact hlt
    · have hbk : b j < b k :=
        (Z.orderEmbOfFin rfl).strictMono (show q j < q k from Fin.lt_def.mpr (by dsimp [q]; omega))
      have hleft : f j ≤ v (b j) := by unfold f; split <;> first | exact hle _ | exact le_rfl
      have hright : u (b k) ≤ f k := by unfold f; split <;> first | exact hle _ | exact le_rfl
      exact lt_of_le_of_lt hleft (lt_of_lt_of_le (hsep _ _ hbk) hright)
  apply hvar
  refine ⟨OrderEmbedding.ofStrictMono f hs, fun j => ?_⟩
  change P (f j) ↔ j.val % 2 = 1
  by_cases h : j.val % 2 = 1
  · simp only [f, if_pos h, h, iff_true]
    exact hv _ (hmem j)
  · simp only [f, if_neg h, h, iff_false]
    exact hu _ (hmem j)

/-- In dimension 2D on a cycle of Dsr points with s,r at least three, suppose a test is positive at offset r and at the end of each sr-block, and nonpositive r−1 slots before each block end. It must be positive at offset two. -/
theorem alternating_tverberg_extra_rise {D n r s : ℕ} [NeZero n] (hn : n = D*(s*r))
    (hr : 3 ≤ r) (hs : 3 ≤ s)
    (p : Fin n → Fin (2*D) → ℝ) (hp : is_order_type_homogeneous (2*D) n p)
    (L : (Fin (2*D) → ℝ) →L[ℝ] ℝ) (b : ℝ) (x : Fin n)
    (up : b < L (p (x+r)))
    (down : ∀ k : Fin D, L (p (x + ↑(k.val*(s*r)+(s-1)*r+1))) ≤ b)
    (pos : ∀ k : Fin D, b < L (p (x + ↑((k.val+1)*(s*r))))) :
    b < L (p (x+2)) := by
  classical
  by_contra! h
  have pn := NeZero.pos n
  have ds : 1 ≤ D := by
    by_contra! bad
    simp [show D = 0 by omega] at hn
    omega
  have climb : 2*r ≤ (s-1)*r := Nat.mul_le_mul_right r (by omega)
  have sr : s*r = (s-1)*r+r := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have nr : s*r ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left _ ds
  let u (l : Fin (D+1)) : Fin n :=
    ⟨if l.val = 0 then 1 else (l.val-1)*(s*r)+(s-1)*r, by
      split
      · omega
      · have h := Nat.mul_le_mul_right (s*r) (show (l.val-1)+1 ≤ D by omega)
        rw [Nat.succ_mul] at h
        omega⟩
  let v (l : Fin (D+1)) : Fin n :=
    ⟨if l.val = 0 then r-1 else l.val*(s*r)-1, by
      have h := Nat.mul_le_mul_right (s*r) (show l.val ≤ D by omega)
      split <;> omega⟩
  let X : Fin n := x+1
  have hom : is_order_type_homogeneous (2*D) n (fun j => p (j+X)) := by
    cases n with
    | zero => omega
    | succ n => exact order_type_homogeneous_even_cycle (show Even (2*D) from ⟨D,two_mul _⟩) _ hp X
  have sh (j : Fin n) : j+X = x+↑(j.val+1) := by
    simp only [X,Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self]; abel
  have hu (l : Fin (D+1)) : ¬ (b < L (p (u l+X))) := by
    rw [sh]
    by_cases e : l.val = 0
    · rw [show (u l).val = 1 by simp [u,e]]
      simpa using h.not_gt
    · rw [show (u l).val = (l.val-1)*(s*r)+(s-1)*r by simp [u,e]]
      exact (down ⟨l.val-1,by omega⟩).not_gt
  have hv (l : Fin (D+1)) : b < L (p (v l+X)) := by
    rw [sh]
    by_cases e : l.val = 0
    · rw [show (v l).val = r-1 by simp [v,e],Nat.sub_add_cancel (by omega)]
      exact up
    have h0 := Nat.mul_le_mul_right (s*r) (show 1 ≤ l.val by omega)
    rw [show (v l).val = l.val*(s*r)-1 by simp [v,e],Nat.sub_add_cancel (by omega)]
    have eq : (l.val-1)+1 = l.val := Nat.sub_add_cancel (by omega)
    have H := pos ⟨l.val-1,by omega⟩
    simp only [eq] at H
    exact H
  have le (l : Fin (D+1)) : u l ≤ v l := by
    apply Fin.le_def.mpr
    by_cases e : l.val = 0
    · simp only [u,v,if_pos e]; omega
    have eq : l.val*(s*r) = (l.val-1)*(s*r)+s*r := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    simp only [u,v,if_neg e]; omega
  have sep (l m : Fin (D+1)) (hlt : l < m) : v l < u m := by
    have hlt' := Fin.lt_def.mp hlt
    have hle := Nat.mul_le_mul_right (s*r) (show l.val ≤ m.val-1 by omega)
    apply Fin.lt_def.mpr
    simp only [u,v,if_neg (show m.val ≠ 0 by omega)]
    split <;> omega
  have bound := alternating_tverberg_extra_swings (d := 2*D)
    (fun j => b < L (p (j+X))) u v Finset.univ (fun l _ => hu l) (fun l _ => hv l)
    le sep (order_type_homogeneous_no_alternation _ hom L b)
  rw [Finset.card_univ,Fintype.card_fin] at bound
  omega
