import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseThreeWeightWave

/-!
# prefix_two_sparse_star_three_fixed

Topic: combinatorics   Node: 520804218398

Provenance: original. Related work: OP-4561, IN-2963. Source https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf §6. Compare the interval parameter in https://arxiv.org/pdf/2202.02217 §4. Uses the gap insertion proof of prefix_two_sparse_star_interval_lower, replacing its alternating wave by a word built by the subtractive Euclidean algorithm. Experiments 82824, 82825.

Fix 0 < b ≤ a ≤ 1/4 with a/b irrational. For every real B < 2 there exist naturals k,n and sequences of leaf labels e(t)≤k and weights w(t) in {1/2,1/2−a,1/2−b} for t<n such that the following holds. For any signs s(t) equal to 1 or −1, some nonempty half-open interval [p,q) of natural times with q≤n has signed sum greater than B on the center or on one leaf i≤k. At time t the center gets s(t)w(t), the chosen leaf gets the opposite amount, and all other leaves get zero.
-/

set_option maxHeartbeats 1500000

private theorem pbThreeSpokes (a b δ B : ℝ)
    (m : ℕ) (u : ℕ → ℝ)
    (hu : ∀ j < m, u j = 1/2 ∨ u j = 1/2 - a ∨ u j = 1/2 - b)
    (hr : ∀ x : ℕ → ℝ, (∀ j < m, |x (j+1) - x j| = u j) →
      ∃ p ≤ m, ∃ q ≤ m, 1 - δ ≤ x q - x p)
    (hB : B < 2) (k : ℕ) :
    ∃ (n : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t ≤ k ∧ (w t = 1/2 ∨ w t = 1/2 - a ∨ w t = 1/2 - b)) ∧
      ∀ (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ),
        (∀ t < n, |x (t+1) - x t| = w t) →
        (∀ t < n, ∀ i, y i (t+1) - y i t = if e t = i then x t - x (t+1) else 0) →
        (∀ i ≤ k, ∀ p q : ℕ, p < q → q ≤ n → y i q - y i p ≤ B) →
        ∃ p q : ℕ, p < q ∧ q ≤ n ∧ 1/2 + k * (2*(1-δ)-B) ≤ x q - x p := by
  induction k with
  | zero =>
    refine ⟨4,fun _ => 0,fun _ => 1/2,fun t ht => ⟨le_rfl,Or.inl rfl⟩,?_⟩
    intro x y hx hy hyb
    by_contra! hn
    have hmove (t : ℕ) (ht : t < 4) : y 0 (t+1) - y 0 t = 1/2 := by
      have h0 := hn t (t+1) (by omega) ht
      have h1 := hy t ht 0
      simp only [if_true] at h1
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp (hx t ht) with h|h <;> norm_num at * <;> linarith
    linarith [hyb 0 le_rfl 0 4 (by decide) le_rfl, hmove 0 (by decide),hmove 1 (by decide),
      hmove 2 (by decide),hmove 3 (by decide)]
  | succ k ih =>
    obtain ⟨n,e,w,he,ih⟩ := ih
    let L := m+1
    have hl : 0 < L := by unfold L; omega
    let N := (n+1)*L
    let E := fun t : ℕ => if t%L = m ∧ t/L < n then e (t/L) else k+1
    let W := fun t : ℕ => if t%L = m ∧ t/L < n then w (t/L)
        else if t%L < m then u (t%L) else 1/2
    refine ⟨N,E,W,?_,?_⟩
    · intro t ht
      dsimp [E,W]
      split
      · rename_i h
        exact ⟨(he _ h.2).1.trans (Nat.le_succ _), (he _ h.2).2⟩
      · rcases lt_or_ge (t%L) m with hj|hj
        · exact ⟨le_rfl,by simpa only [if_pos hj] using hu _ hj⟩
        exact ⟨le_rfl,by simp [not_lt.mpr hj]⟩
    intro x y hx hy hyb
    have hle (p : ℕ) (hp : p ≤ n) : p*L+m < N := by
      have h1 := Nat.mul_le_mul_right L hp
      unfold N
      rw [Nat.succ_mul n L]
      unfold L at *
      omega
    have had (p j : ℕ) (hj : j ≤ m) :
        (p*L+j)%L = j ∧ (p*L+j)/L = p := by
      have hj' : j < L := by unfold L; omega
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj',
        Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt hj',zero_add]
      exact ⟨rfl,rfl⟩
    have hin (p : ℕ) (hp : p ≤ n) (j : ℕ) (hj : j < m) :
        E (p*L+j) = k+1 ∧ W (p*L+j) = u j := by
      simp [E,W,(had p j hj.le).1,ne_of_lt hj,hj]
    have hkeep (p : ℕ) (hp : p ≤ n) (j : ℕ) (hj : j ≤ m) (i : ℕ) :
        y i (p*L+j) - y i (p*L) =
          if k+1 = i then x (p*L) - x (p*L+j) else 0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        have h0 := ih (by omega)
        have h1 := hy (p*L+j) (by have := hle p hp; omega) i
        rw [(hin p hp j hj).1] at h1
        rw [← Nat.add_assoc]
        split_ifs at * <;> linarith
    let X := fun p => x (p*L) + y (k+1) (p*L)
    let Y := fun (i p : ℕ) => if i ≤ k then y i (p*L) else 0
    have hend (p : ℕ) (hp : p < n) :
        X (p+1) - X p = x (p*L+m+1) - x (p*L+m) ∧
        ∀ i, Y i (p+1) - Y i p = if e p = i then X p - X (p+1) else 0 := by
      have hp' := (he p hp).1
      have he' : E (p*L+m) = e p := by
        simp [E,(had p (m) le_rfl).1, (had p (m) le_rfl).2,hp]
      have eq : (p+1)*L = p*L+m+1 := by rw [Nat.succ_mul]; unfold L; omega
      have eqx : X (p+1) - X p = x (p*L+m+1) - x (p*L+m) := by
        have h1 := hkeep p hp.le (m) le_rfl (k+1)
        have h2 := hy _ (hle p hp.le) (k+1)
        rw [he',if_neg (show e p ≠ k+1 by omega)] at h2
        rw [if_pos rfl] at h1
        dsimp [X]
        rw [eq]
        linarith
      refine ⟨eqx,fun i => ?_⟩
      dsimp [Y]
      by_cases hi : i ≤ k
      · rw [if_pos hi,if_pos hi,eq]
        have h1 := hkeep p hp.le (m) le_rfl i
        have h2 := hy _ (hle p hp.le) i
        rw [he'] at h2
        rw [if_neg (show k+1 ≠ i by omega)] at h1
        split_ifs at h2 ⊢ <;> linarith
      · simp [hi,show e p ≠ i by omega]
    have hx' (p : ℕ) (hp : p < n) : |X (p+1) - X p| = w p := by
      rw [(hend p hp).1, hx _ (hle p hp.le)]
      simp [W,(had p (m) le_rfl).1, (had p (m) le_rfl).2,hp]
    have hyb' (i : ℕ) (hi : i ≤ k) (p q : ℕ) (hpq : p < q) (hq : q ≤ n) :
        Y i q - Y i p ≤ B := by
      simp only [Y, if_pos hi]
      exact hyb i (by omega) (p*L) (q*L) (Nat.mul_lt_mul_of_pos_right hpq hl)
        (by have := hle q hq; omega)
    obtain ⟨p,q,hpq,hq,hgain⟩ := ih X Y hx' (fun p hp => (hend p hp).2) hyb'
    have gap (u : ℕ) (hu : u ≤ n) : ∃ a ≤ m, ∃ b ≤ m, 1-δ ≤ x (u*L+b) - x (u*L+a) := by
      refine hr (fun j => x (u*L+j)) ?_
      intro j hj
      rw [← Nat.add_assoc,hx _ (by have := hle u hu; omega)]
      exact (hin u hu j hj).2
    obtain ⟨a,ha,b,hb,hp1⟩ := gap p (by omega)
    obtain ⟨c,hc,d,hd,hq1⟩ := gap q hq
    have hsep : p*L+m < q*L := by
      have ht := Nat.mul_le_mul_right L hpq
      rw [Nat.succ_mul] at ht
      unfold L at *
      omega
    have hh := hle q hq
    have hleaf := hyb (k+1) le_rfl (p*L+b) (q*L+c) (by omega) (by omega)
    have hpb := hkeep p (by omega) b hb (k+1)
    have hqc := hkeep q hq c hc (k+1)
    rw [if_pos rfl] at hpb hqc
    refine ⟨p*L+a,q*L+d,by omega,by omega,?_⟩
    dsimp [X] at hgain
    rw [Nat.cast_succ]
    linarith

theorem prefix_two_sparse_star_three_fixed (a b B : ℝ)
    (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 1/4) (hi : Irrational (a/b)) (hB : B < 2) :
    ∃ (k n : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t ≤ k ∧ (w t = 1/2 ∨ w t = 1/2 - a ∨ w t = 1/2 - b)) ∧
      ∀ s : ℕ → ℝ, (∀ t < n, s t = 1 ∨ s t = -1) →
        ∃ p q : ℕ, p < q ∧ q ≤ n ∧
          (B < ∑ t ∈ Finset.Ico p q, s t * w t ∨
            ∃ i ≤ k, B < ∑ t ∈ Finset.Ico p q, if e t = i then -(s t * w t) else 0) := by
  let δ := (2-B)/4
  have hδ : 0 < δ := by unfold δ; linarith
  have hg (g : ℝ) (hg : 0 < g) (p q : ℕ) (hp : a = p*g) (hq : b = q*g) : g ≤ δ := by
    exfalso
    apply hi
    refine ⟨(p:ℚ)/q,?_⟩
    push_cast
    rw [hp,hq,mul_div_mul_right _ _ hg.ne']
  obtain ⟨m,u,hu,hr⟩ := prefix_two_sparse_three_weight_wave a b δ hb hba ha hδ hg
  obtain ⟨k,hk⟩ := exists_nat_gt (B/(2*(1-δ)-B))
  have h2 := (div_lt_iff₀ (by unfold δ; linarith : 0 < 2*(1-δ)-B)).mp hk
  obtain ⟨n,e,w,he,hw⟩ := pbThreeSpokes a b δ B m u hu hr hB k
  refine ⟨k,n,e,w,he,?_⟩
  intro s hs
  let x := fun p => ∑ t ∈ Finset.range p, s t * w t
  let y := fun (i p : ℕ) => ∑ t ∈ Finset.range p, if e t = i then -(s t * w t) else 0
  have heq (t : ℕ) : x (t+1) = x t + s t * w t := Finset.sum_range_succ _ _
  have hx (t : ℕ) (ht : t < n) : |x (t+1) - x t| = w t := by
    have hw' : 0 ≤ w t := by rcases (he t ht).2 with h|h|h <;> linarith
    rw [heq,add_sub_cancel_left,abs_mul,abs_of_nonneg hw']
    rcases hs t ht with h|h <;> simp [h]
  have hy (t : ℕ) (_ : t < n) (i : ℕ) :
      y i (t+1) - y i t = if e t = i then x t - x (t+1) else 0 := by
    dsimp [y]
    rw [Finset.sum_range_succ,add_sub_cancel_left,heq]
    simp
  by_contra! hn
  have hyb (i : ℕ) (hi : i ≤ k) (p q : ℕ) (hpq : p < q) (hq : q ≤ n) :
      y i q - y i p ≤ B := by
    dsimp [y]
    rw [← Finset.sum_Ico_eq_sub _ hpq.le]
    exact (hn p q hpq hq).2 i hi
  obtain ⟨p,q,hpq,hq,hgain⟩ := hw x y hx hy hyb
  dsimp [x] at hgain
  rw [← Finset.sum_Ico_eq_sub _ hpq.le] at hgain
  linarith [(hn p q hpq hq).1]
