import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation

/-!
# mms_seventh_bid_response_of_disjoint_offers

Topic: fair_division   Node: 639d9dca1d29

Provenance: helper lemma. OP-4106, IN-2833. Disjoint offers criterion for the response problem in the two-stage proof of arXiv:2612.31277. See experiment 79949.

Suppose there are d pairwise disjoint bundles of size at most k, with k positive and d at least k squared, each winning when moving second. A distribution on sets containing no such winning subbundle misses each item with probability at most δ. Against any bounded integer rival bids of mean at most b per item there is an independent randomized bid with the same cap and mean bound that wins a second-player winning subbundle with probability at least 1−δ, counting ties as wins.
-/

open Finset
set_option maxHeartbeats 1400000

open scoped Classical in
theorem mms_seventh_bid_response_of_disjoint_offers {α : Type} [Fintype α] [DecidableEq α]
    (W : Finset α → Prop)
    (k d : ℕ) (hk : 0 < k) (hd' : k*k ≤ d)
    (B : Fin d → Finset α) (sz : ∀ i, (B i).card ≤ k)
    (dis : Pairwise fun i j => Disjoint (B i) (B j))
    (ok : ∀ i, MmsPicking.play (B i) W false)
    (p : Finset α → ℝ) (hp : ∀ S, 0 ≤ p S) (total : ∑ S, p S = 1)
    (bad : ∀ S, p S ≠ 0 → ¬ ∃ T ⊆ S, MmsPicking.play T W false)
    (δ : ℝ) (hd : ∀ e, (∑ S : Finset α, if e ∈ S then 0 else p S) ≤ δ)
    (L : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (Y : (α → Fin (L+1)) → ℝ) (hy : ∀ y, 0 ≤ Y y) (_ty : ∑ y, Y y = 1)
    (cy : ∀ e : α, (∑ y, Y y * ((y e).val : ℝ)) ≤ b) :
    ∃ (d : ℕ) (X : Fin d → α → Fin (L+1)) (u : Fin d → ℝ),
      (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = 1 ∧
      (∀ e : α, (∑ i, u i * ((X i e).val : ℝ)) ≤ b) ∧
      (∑ i, ∑ y : α → Fin (L+1), u i * Y y *
        (if ∃ T ⊆ Finset.univ.filter (fun e => y e ≤ X i e), MmsPicking.play T W false
          then (0 : ℝ) else 1)) ≤ δ := by
  classical
  have kd : 0 < d := lt_of_lt_of_le (Nat.mul_pos hk hk) hd'
  have dr : (0:ℝ) < d := by exact_mod_cast kd
  let a : Fin d := ⟨0,kd⟩
  have dd : 0 ≤ δ := by
    by_contra! lt
    have emp : B a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e _
      have ne : 0 ≤ ∑ S : Finset α, if e ∈ S then 0 else p S :=
        sum_nonneg fun i _ => by split <;> first | exact hp i | exact le_rfl
      exact (not_lt_of_ge (ne.trans (hd e))) lt
    have zero : ∀ S, p S = 0 := by
      intro S
      by_contra h
      exact bad S h ⟨B a, by simp [emp], ok a⟩
    simp [zero] at total
  have scale : (1:ℝ) ≤ k*δ := by
    calc
      1 = ∑ S, p S := total.symm
      _ ≤ ∑ S, ∑ e ∈ B a, if e ∈ S then 0 else p S := by
        apply sum_le_sum
        intro S _
        have nn : ∀ e ∈ B a, 0 ≤ if e ∈ S then 0 else p S := by
          intro e _; split <;> first | exact hp S | exact le_rfl
        by_cases h : p S = 0
        · exact h.le.trans (sum_nonneg nn)
        have ns : ¬ B a ⊆ S := fun t => bad S h ⟨_,t,ok a⟩
        obtain ⟨e,he,hS⟩ := not_subset.mp ns
        simpa only [if_neg hS] using single_le_sum nn he
      _ ≤ ∑ _e ∈ B a, δ := by rw [sum_comm]; exact sum_le_sum fun e _ => hd e
      _ ≤ k*δ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast sz a) dd
  have bound : (k:ℝ) ≤ d*δ := by
    calc
      (k:ℝ) = k*1 := by ring
      _ ≤ k*((k:ℝ)*δ) := mul_le_mul_of_nonneg_left scale (by positivity)
      _ ≤ d*δ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd') dd
  let t : Fin (L+1) := ⟨min L ⌊(d:ℝ)*b⌋₊,by omega⟩
  let X (i : Fin d) (e : α) := if e ∈ B i then t else 0
  let u (_ : Fin d) := (d:ℝ)⁻¹
  have su : ∑ i, u i = 1 := by
    simp [u,nsmul_eq_mul,dr.ne']
  have u0 : ∀ i, 0 ≤ u i := fun _ => inv_nonneg.mpr dr.le
  refine ⟨d,X,u,u0,su,?_,?_⟩
  · intro e
    by_cases h : ∃ i, e ∈ B i
    · obtain ⟨i,hi⟩ := h
      rw [sum_eq_single i]
      · dsimp only [X,u]
        rw [if_pos hi,inv_mul_le_iff₀ dr]
        exact le_trans (by exact_mod_cast min_le_right L ⌊(d:ℝ)*b⌋₊ : (t.val:ℝ) ≤ ⌊(d:ℝ)*b⌋₊)
          (Nat.floor_le (by positivity))
      · intro j _ ne
        have miss : e ∉ B j := fun m => disjoint_left.mp (dis ne) m hi
        simp [X,miss]
      · simp
    push Not at h
    simpa [X,h] using hb
  let loss (i : Fin d) (y : α → Fin (L+1)) : ℝ :=
    if ∃ T ⊆ Finset.univ.filter (fun e => y e ≤ X i e), MmsPicking.play T W false
      then 0 else 1
  have load (i : Fin d) (y : α → Fin (L+1)) :
      loss i y * ((d:ℝ)*b) ≤ ∑ e ∈ B i, ((y e).val:ℝ) := by
    unfold loss
    split
    · rw [zero_mul]; exact sum_nonneg fun _ _ => by positivity
    next h =>
      have ns : ¬ B i ⊆ univ.filter (fun e => y e ≤ X i e) := fun s => h ⟨_,s,ok i⟩
      obtain ⟨e,he,k⟩ := not_subset.mp ns
      simp only [mem_filter,mem_univ,true_and,X,if_pos he,not_le] at k
      have n : ⌊(d:ℝ)*b⌋₊ < (y e).val := by
        change min L ⌊(d:ℝ)*b⌋₊ < (y e).val at k
        omega
      rw [one_mul]
      exact (Nat.lt_of_floor_lt n).le.trans (single_le_sum
        (f:=fun g => ((y g).val:ℝ)) (fun _ _ => by positivity) he)
  have each (i : Fin d) : (∑ y, Y y * loss i y) ≤ δ := by
    by_cases bz : b = 0
    · have zero (y) (e) : Y y * ((y e).val:ℝ) ≤ 0 :=
        (single_le_sum (s:=univ) (f:=fun z => Y z * ((z e).val:ℝ))
          (fun z _ => mul_nonneg (hy z) (by positivity)) (mem_univ y)).trans ((cy e).trans bz.le)
      apply le_trans _ dd
      apply sum_nonpos
      intro y _
      by_cases z : Y y = 0
      · simp [z]
      have small : B i ⊆ univ.filter (fun e => y e ≤ X i e) := by
        intro e _
        have hv : (y e).val = 0 := by
          by_contra nz
          exact (not_lt_of_ge (zero y e)) (mul_pos (lt_of_le_of_ne (hy y) (Ne.symm z)) (by positivity))
        exact mem_filter.mpr ⟨mem_univ _,by rw [Fin.le_def,hv]; omega⟩
      simp [loss, show ∃ T ⊆ univ.filter (fun e => y e ≤ X i e), MmsPicking.play T W false from ⟨_,small,ok i⟩]
    apply le_of_mul_le_mul_right _ (mul_pos dr (lt_of_le_of_ne hb (Ne.symm bz)))
    rw [sum_mul]
    calc
      _ ≤ ∑ y, ∑ e ∈ B i, Y y * ((y e).val:ℝ) := by
        apply sum_le_sum
        intro y _
        rw [mul_assoc,← mul_sum]
        exact mul_le_mul_of_nonneg_left (load i y) (hy y)
      _ ≤ ∑ _e ∈ B i, b := by rw [sum_comm]; exact sum_le_sum fun e _ => cy e
      _ ≤ δ * ((d:ℝ)*b) := by
        rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm δ]
        exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast sz i) bound) hb
  change (∑ i, ∑ y, u i * Y y * loss i y) ≤ δ
  calc
    _ ≤ ∑ i, u i * δ := by
      apply sum_le_sum
      intro i _
      simp_rw [mul_assoc,← mul_sum]
      exact mul_le_mul_of_nonneg_left (each i) (u0 i)
    _ = δ := by rw [← sum_mul,su,one_mul]
