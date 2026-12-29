import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.OrderTypeHomogeneousEvenCycle
import AFTD.Kb.Tcs.OrderTypeHomogeneousNoAlternation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_cyclic_marks

Topic: combinatorics   Node: cee154afdd35

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Counting two-sided runs on a cycle of complete rounds.

In even dimension, strict tests on a full number of rounds passing their assigned rows have at most rd/2 positions whose color fails in the preceding r−1 cyclic rows.
-/

open scoped Fin.CommRing
set_option maxHeartbeats 3000000

private theorem alternating_tverberg_mark_swings {d n m : ℕ}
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

/-- In even dimension, strict tests on a full number of rounds passing their assigned rows have at most rd/2 positions whose color fails in the preceding r−1 cyclic rows. -/
theorem alternating_tverberg_cyclic_marks {d n r : ℕ} [NeZero n] [NeZero r] (hr : 2 ≤ r)
    (hdv : r ∣ n) (heven : Even d)
    (p : Fin n → Fin d → ℝ) (hp : is_order_type_homogeneous d n p)
    (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (hg : ∀ j : Fin n, b (j.val : Fin r) < L (j.val : Fin r) (p j))
    (S : Finset (Fin n))
    (mem : ∀ j : Fin n, j ∈ S ↔ ∃ a : ℕ, 0 < a ∧ a < r ∧
      ¬(b j.val < L j.val (p (j - a)))) :
    S.card ≤ r * (d/2) := by
  classical
  have hn := NeZero.pos n
  have rr := Nat.le_of_dvd hn hdv
  let col (j : Fin n) := (j.val : Fin r)
  have map (j : Fin n) (a : ℕ) : col (j+a) = col j + a := by
    unfold col
    rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_mod_of_dvd _ hdv,← Nat.cast_add,Fin.val_natCast]
  have bound (i : Fin r) : (S.filter (fun j => col j = i)).card ≤ d/2 := by
    let k : Fin n := ↑(i.val+1)
    let A := (Finset.univ : Finset (Fin n)).filter fun j => j+k ∈ S ∧ col (j+k) = i
    have card : (S.filter (fun j => col j = i)).card = A.card := by
      apply Finset.card_bij' (fun j _ => j-k) (fun j _ => j+k)
      · intro j hj; simpa [A] using hj
      · intro j hj; simpa [A] using hj
      · intro j _; exact sub_add_cancel _ _
      · intro j _; exact add_sub_cancel_right _ _
    let v := A.orderEmbOfFin rfl
    have get (l : Fin A.card) : v l+k ∈ S ∧ col (v l+k) = i :=
      (Finset.mem_filter.mp (A.orderEmbOfFin_mem rfl l)).2
    have rem (l : Fin A.card) : (v l).val % r = r-1 := by
      have h := (get l).2
      unfold k at h
      rw [map,Nat.cast_add,Fin.cast_val_eq_self,Nat.cast_one] at h
      have h' : col (v l) = ((r-1:ℕ) : Fin r) := by
        suffices col (v l) + (i+1) = ((r-1:ℕ):Fin r) + (i+1) from add_right_cancel this
        rw [h,add_left_comm,← Nat.cast_one (R := Fin r),← Nat.cast_add,Nat.sub_add_cancel (by omega)]
        simp
      have := congrArg Fin.val h'
      simpa only [col,Fin.val_natCast,Nat.mod_eq_of_lt (show r-1 < r by omega)] using this
    have rise (l : Fin A.card) : ∃ a : ℕ, 0 < a ∧ a < r ∧ ¬(b i < L i (p (v l+k-a))) := by
      have h := (mem _).mp (get l).1
      have e : ((v l+k).val : Fin r) = i := (get l).2
      rwa [e] at h
    choose a ha har bad using rise
    have le (l : Fin A.card) : a l ≤ (v l).val := by
      have H := Nat.mod_le (v l).val r
      rw [rem l] at H
      have := har l
      omega
    let u (l) : Fin n := ⟨(v l).val-a l,by omega⟩
    have uv (l) : u l + (a l : Fin n) = v l := by
      have ee : u l = ↑((v l).val-a l) := by
        apply Fin.ext
        rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
      rw [ee,← Nat.cast_add,Nat.sub_add_cancel (le l),Fin.cast_val_eq_self]
    have sep (l m) (h : l < m) : v l < u m := by
      have hlt : (v l).val < (v m).val := v.strictMono h
      have div : r ∣ (v m).val - (v l).val :=
        (Nat.modEq_iff_dvd' hlt.le).mp ((rem l).trans (rem m).symm)
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) div
      have := har m
      change (v l).val < (v m).val-a m
      omega
    have hom : is_order_type_homogeneous d n (fun j => p (j+k)) := by
      cases n with
      | zero => omega
      | succ n => exact order_type_homogeneous_even_cycle heven p hp k
    have hh := alternating_tverberg_mark_swings (d := d)
      (fun j => b i < L i (p (j+k))) u v Finset.univ
      (fun l _ => by
        have e : u l + k = v l + k - ↑(a l) := by
          rw [← uv l]; abel
        rw [e]; exact bad l)
      (fun l _ => by
        have e : ((v l+k).val : Fin r) = i := (get l).2
        simpa only [e] using hg (v l+k))
      (fun l => Fin.le_def.mpr (Nat.sub_le _ _)) sep
      (order_type_homogeneous_no_alternation _ hom (L i) (b i))
    rw [Finset.card_univ,Fintype.card_fin] at hh
    rw [card]
    obtain ⟨x,hx⟩ := heven
    omega
  rw [Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ)
    (f := col) (fun _ _ => Finset.mem_univ _)]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
