import AFTD.Prelude

/-!
# alternating_tverberg_gap_cover

Topic: combinatorics   Node: d383124af24b

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Counting two-sided runs on a cycle of complete rounds.

On a cyclic table of n rows covering full rounds, mark a position if its color fails somewhere in the preceding r−1 rows. If every run of s+1 colors containing the assigned position has a miss, the count of marks times r−1 is at least n(k+1) whenever ks < r−1.
-/

open scoped Fin.CommRing
set_option maxHeartbeats 3000000

/-- On a cyclic table of n rows covering full rounds, mark a position if its color fails somewhere in the preceding r−1 rows. If every run of s+1 colors containing the assigned position has a miss, the count of marks times r−1 is at least n(k+1) whenever ks < r−1. -/
theorem alternating_tverberg_gap_cover {n r s k : ℕ} [NeZero n] [NeZero r]
    (hr : 2 ≤ r) (hdv : r ∣ n) (hs : s < r) (hk : k*s < r-1)
    (P : Fin n → Fin r → Prop)
    (pass : ∀ j : Fin n, P j j.val)
    (block : ∀ (j : Fin n) (u : ℕ), u ≤ s →
      ∃ a : ℕ, a ≤ s ∧ ∃ i : Fin r, i + u = (j.val : Fin r) + a ∧ ¬P j i)
    (S : Finset (Fin n))
    (mem : ∀ j : Fin n, j ∈ S ↔ ∃ b : ℕ, 0 < b ∧ b < r ∧ ¬P (j - b) j.val) :
    n * (k+1) ≤ (r-1) * S.card := by
  classical
  have eq (j : Fin n) (a : ℕ) :
      (((j+a).val:ℕ):Fin r) = (j.val:Fin r) + a := by
    rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_mod_of_dvd _ hdv,← Nat.cast_add,Fin.val_natCast]
  have mark (j : Fin n) : ∃ a : ℕ, 0 < a ∧ a ≤ s ∧
      ¬P j ((j.val:Fin r) + a) := by
    obtain ⟨a,ha,i,e,neg⟩ := block j 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,add_zero] at e
    subst i
    have h : a ≠ 0 := by
      rintro rfl
      exact neg (by simpa using pass j)
    exact ⟨a,by omega,ha,neg⟩
  have put (j : Fin n) (a : ℕ) (ha : 0 < a) (ha' : a < r)
      (neg : ¬P j ((j.val:Fin r) + a)) : j + a ∈ S := by
    apply (mem _).mpr
    refine ⟨a,ha,ha',?_⟩
    rw [add_sub_cancel_right,eq]
    exact neg
  let R : Finset ℕ := Finset.Icc 1 (r-1)
  let W (j : Fin n) := R.filter fun a : ℕ => j + ↑a ∈ S
  have many (j : Fin n) : k+1 ≤ (W j).card := by
    let a := Nat.find (mark j)
    obtain ⟨ha,hs',miss⟩ := Nat.find_spec (mark j)
    change 0 < a at ha
    change a ≤ s at hs'
    change ¬P j ((j.val:Fin r) + a) at miss
    have aS := put j a ha (by omega) miss
    have mid (t : ℕ) (ht : t*s+a < r) :
        t+1 ≤ ((W j).filter (· ≤ t*s+a)).card := by
      induction t with
      | zero =>
        exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha,by omega⟩,aS⟩,by simp⟩⟩
      | succ t ih =>
        rw [Nat.succ_mul] at ht ⊢
        obtain ⟨b,hb,hb',bad⟩ := mark (j + (↑(t*s+a) : Fin n))
        have hbS := put _ _ hb (by omega) bad
        let u := t*s+a+b
        have hu : u ∈ W j := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_Icc.mpr (by unfold u; omega),?_⟩
          simpa only [u,Nat.cast_add,add_assoc] using hbS
        have lt : ((W j).filter (· ≤ t*s+a)).card <
            ((W j).filter (· ≤ t*s+s+a)).card := by
          apply Finset.card_lt_card
          refine ⟨fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by have := (Finset.mem_filter.mp hx).2; omega⟩,?_⟩
          intro h
          have hu' := h (Finset.mem_filter.mpr ⟨hu,show u ≤ t*s+s+a by unfold u; omega⟩)
          have := (Finset.mem_filter.mp hu').2
          unfold u at this
          omega
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) lt)
    cases k with
    | zero => exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr (by omega),aS⟩⟩
    | succ k =>
      rw [Nat.succ_mul] at hk
      let u := s+1-a
      obtain ⟨l,hl,i,he,hn⟩ := block j u (by unfold u; omega)
      have hlu : l < u := by
        by_contra! h
        have hl' : l-u < a := by unfold u at *; omega
        have hi : i = (j.val:Fin r) + ↑(l-u) := by
          suffices i + u = (j.val:Fin r) + ↑(l-u) + u from add_right_cancel this
          rw [he,add_assoc,← Nat.cast_add (l-u) u,Nat.sub_add_cancel h]
        rw [hi] at hn
        exact (show False from by
          have hpos : 0 < l-u := by
            by_contra! hh
            rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,add_zero] at hn
            exact hn (pass j)
          exact (Nat.find_min (mark j) hl') ⟨hpos,by omega,hn⟩)
      let w := r+l-u
      have ew : i = (j.val:Fin r) + w := by
        suffices i + u = (j.val:Fin r) + w + u from add_right_cancel this
        rw [he,add_assoc,← Nat.cast_add w u,show w+u=r+l by unfold w u; omega,Nat.cast_add,
            show (r:Fin r) = 0 by simp,zero_add]
      rw [ew] at hn
      have hwS := put j w (by unfold w u; omega) (by unfold w; omega) hn
      have hw : w ∈ W j := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        (by unfold w u; omega),hwS⟩
      have lt : ((W j).filter (· ≤ k*s+a)).card < (W j).card := by
        apply Finset.card_lt_card
        refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
        have := (Finset.mem_filter.mp (h hw)).2
        unfold w u at this
        omega
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (mid k (by omega)) lt)
  calc
    _ = ∑ _ : Fin n, (k+1) := by simp
    _ ≤ ∑ j : Fin n, (W j).card := Finset.sum_le_sum fun j _ => many j
    _ = ∑ j : Fin n, ∑ a ∈ R, if j + ↑a ∈ S then 1 else 0 := by
      simp only [W,Finset.sum_boole,Nat.cast_id]
    _ = ∑ _ ∈ R, S.card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      have eq' := Equiv.sum_comp (Equiv.addRight (a:Fin n))
        (fun x => if x ∈ S then (1:ℕ) else 0)
      exact eq'.trans (by simp)
    _ = _ := by simp [R,Nat.card_Icc]
