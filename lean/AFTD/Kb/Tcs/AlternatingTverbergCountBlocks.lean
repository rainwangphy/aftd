import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_count_blocks

Topic: combinatorics   Node: 2cfc880c2fee

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

In a sign table on n rows with r ≥ 2 columns and no outside-first alternation of length d+2, suppose the residue entry is positive outside at most t erased rows, and each row has at least a nonpositive entries. Then any m with mr ≤ n satisfies ma ≤ t + r⌈d/2⌉.
-/

set_option maxHeartbeats 1200000
private theorem alternating_tverberg_upswings {d n m : ℕ}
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

/-- In a sign table on n rows with r ≥ 2 columns and no outside-first alternation of length d+2, suppose the residue entry is positive outside at most t erased rows, and each row has at least a nonpositive entries. Then any m with mr ≤ n satisfies ma ≤ t + r⌈d/2⌉. -/
theorem alternating_tverberg_count_blocks {d n r t m : ℕ} (hr : 2 ≤ r) (hm : m*r ≤ n)
    (P : Fin n → Fin r → Prop) (Y : Finset (Fin n)) (hY : Y.card ≤ t)
    (hgood : ∀ (k : Fin n) (i : Fin r), k.val % r = i.val → k ∉ Y → P k i)
    (hvar : ∀ i : Fin r, ¬ ∃ f : Fin (d+2) ↪o Fin n, ∀ j, P (f j) i ↔ j.val % 2 = 1)
    (a : ℕ) (hneg : ∀ k, ∃ S : Finset (Fin r), S.card = a ∧ ∀ i ∈ S, ¬ P k i) :
    m*a ≤ t + r*((d+1)/2) := by
  classical
  let pos (b : Fin m) (i : Fin r) : Fin n := ⟨i.val + r * b.val, by
    have h := Nat.mul_le_mul_left r (show b.val + 1 ≤ m from b.isLt)
    rw [Nat.mul_succ, Nat.mul_comm r m] at h
    omega⟩
  let hd (b : Fin m) : Fin n := pos b ⟨0, by omega⟩
  have hres (b : Fin m) (i : Fin r) : (pos b i).val % r = i.val := by
    dsimp [pos]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hsep (i : Fin r) (b c : Fin m) (h : b < c) : pos b i < hd c := by
    have h' := Nat.mul_le_mul_left r (show b.val + 1 ≤ c.val from h)
    rw [Nat.mul_succ] at h'
    change i.val + r * b.val < 0 + r * c.val
    omega
  let color (k : Fin n) : Fin r := ⟨k.val % r, Nat.mod_lt _ (by omega)⟩
  let E (i : Fin r) := Y.filter fun k => color k = i
  have hE : ∑ i, (E i).card = Y.card :=
    (Finset.card_eq_sum_card_fiberwise (s := Y) (t := Finset.univ)
      (f := color) (fun _ _ => Finset.mem_univ _)).symm
  let N (i : Fin r) := Finset.univ.filter fun b : Fin m => ¬ P (hd b) i
  have hcolumn (i : Fin r) : (N i).card ≤ (E i).card + (d+1)/2 := by
    rw [← Finset.card_filter_add_card_filter_not (s := N i) (fun b => pos b i ∈ Y)]
    apply Nat.add_le_add
    · apply Finset.card_le_card_of_injOn (fun b => pos b i)
      · intro b hb
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, Fin.ext (hres b i)⟩
      · intro b _ c _ he
        have h : i.val + r * b.val = i.val + r * c.val := congrArg Fin.val he
        exact Fin.ext (Nat.mul_left_cancel (by omega : 0 < r) (Nat.add_left_cancel h))
    · refine alternating_tverberg_upswings (fun k => P k i) hd (fun b => pos b i)
        _ ?_ ?_ ?_ (hsep i) (hvar i)
      · intro b hb
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      · intro b hb
        exact hgood _ _ (hres b i) (Finset.mem_filter.mp hb).2
      · intro b
        change 0 + r * b.val ≤ i.val + r * b.val
        omega
  calc
    m*a = ∑ _b : Fin m, a := by simp
    _ ≤ ∑ b : Fin m, ∑ i : Fin r, if ¬ P (hd b) i then (1 : ℕ) else 0 := by
      refine Finset.sum_le_sum fun b _ => ?_
      obtain ⟨S, hS, hnegS⟩ := hneg (hd b)
      rw [Finset.sum_boole, Nat.cast_id, ← hS]
      exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnegS i hi⟩
    _ = ∑ i, (N i).card := by rw [Finset.sum_comm]; simp only [Finset.sum_boole, Nat.cast_id, N]
    _ ≤ ∑ i, ((E i).card + (d+1)/2) := Finset.sum_le_sum fun i _ => hcolumn i
    _ ≤ t + r*((d+1)/2) := by
      rw [Finset.sum_add_distrib, hE]
      simpa using Nat.add_le_add_right hY (r * ((d+1)/2))
