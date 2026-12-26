import AFTD.Prelude

/-!
# prefix_two_sparse_star_interval_lower

Topic: combinatorics   Node: 207b4378365c

Provenance: original. Related work: OP-4561. One-sided scheduling intervals in arXiv:2202.02217 §4 and LIPIcs.ITCS.2026.98 Lemma 16. Gap insertion and alternating weights adapted from https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf Lemma 1 and Theorem 1. The interval growth recurrence on a star is derived here.

For every real δ with 0 < δ < 1/2 and every real B < 2(1−δ), there are natural numbers k,n and two sequences e and w on the natural numbers with values in the naturals and reals respectively. At every time t < n, the leaf e(t) is at most k and the weight w(t) is either 1/2 or 1/2−δ. For every real sequence s on the naturals with s(t) equal to 1 or −1 at all times t < n, some nonempty half-open interval [p,q) with natural endpoints p < q ≤ n has signed weight sum strictly greater than B at the center or at one leaf i ≤ k. At time t the center receives s(t)w(t), the chosen leaf receives −s(t)w(t), and other leaves receive zero.
-/

private theorem pb_wave (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (m : ℕ) (hm : 1 ≤ (m : ℝ) * δ)
    (x : ℕ → ℝ)
    (h : ∀ j < 2*m, |x (j+1) - x j| = if j % 2 = 0 then 1/2 else 1/2 - δ) :
    ∃ p ≤ 2*m, ∃ q ≤ 2*m, 1 - δ ≤ x q - x p := by
  by_contra! hsmall
  have he (t : ℕ) (ht : t < m) : |x (2*t+1) - x (2*t)| = 1/2 := by
    simpa [Nat.mul_mod] using h (2*t) (by omega)
  have ho (t : ℕ) (ht : t < m) : |x (2*t+2) - x (2*t+1)| = 1/2 - δ := by
    simpa [Nat.add_mod, Nat.mul_mod] using h (2*t+1) (by omega)
  have hm0 : 0 < m := by
    by_contra! heq
    have : m = 0 := by omega
    norm_num [this] at hm
  have hpair (t : ℕ) (ht : t < m) :
      x (2*t+1) - x (2*t) + (x (2*t+2) - x (2*t+1)) =
        2 * δ * (x (2*t+1) - x (2*t)) := by
    have e1 := hsmall (2*t) (by omega) (2*t+2) (by omega)
    have e2 := hsmall (2*t+2) (by omega) (2*t) (by omega)
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp (he t ht) with h1|h1 <;>
      rcases (abs_eq (by linarith : 0 ≤ 1/2 - δ)).mp (ho t ht) with h2|h2 <;>
      rw [h1,h2] <;> first | ring1 | linarith
  have hsame (t : ℕ) (ht : t < m) : x (2*t+1) - x (2*t) = x 1 - x 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hh := ih (by omega)
      have e1 := hsmall (2*t+1) (by omega) (2*t+3) (by omega)
      have e2 := hsmall (2*t+3) (by omega) (2*t+1) (by omega)
      rw [← hh]
      rw [show 2*(t+1) = 2*t+2 by omega]
      have ef := he (t+1) ht
      rw [show 2*(t+1) = 2*t+2 by omega] at ef
      have hp := hpair t (by omega)
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp (he t (by omega)) with h1|h1 <;>
        rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp ef with h2|h2 <;>
        rw [h1] at hp <;> linarith
  have hsum (t : ℕ) (ht : t ≤ m) :
      x (2*t) - x 0 = (t:ℝ) * (2*δ*(x 1 - x 0)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hp := hpair t ht
      rw [hsame t ht] at hp
      have hh := hsame t ht
      rw [show 2*(t+1) = 2*t+2 by omega, Nat.cast_succ]
      linarith [ih (by omega)]
  have hx := hsum m le_rfl
  have es : |x 1 - x 0| = 1/2 := by simpa using he 0 hm0
  have el := hsmall 0 (by omega) (2*m) le_rfl
  have er := hsmall (2*m) le_rfl 0 (by omega)
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp es with h1|h1 <;>
    rw [h1] at hx <;> linarith

private theorem pb_spokes (δ B : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (m : ℕ) (hm : 1 ≤ (m : ℝ) * δ) (hB : B < 2) (k : ℕ) :
    ∃ (n : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t ≤ k ∧ (w t = 1/2 ∨ w t = 1/2 - δ)) ∧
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
    let L := 2*m+1
    have hl : 0 < L := by unfold L; omega
    let N := (n+1)*L
    let E := fun t : ℕ => if t%L = 2*m ∧ t/L < n then e (t/L) else k+1
    let W := fun t : ℕ => if t%L = 2*m ∧ t/L < n then w (t/L)
        else if t%L%2 = 0 then (1:ℝ)/2 else 1/2 - δ
    refine ⟨N,E,W,?_,?_⟩
    · intro t ht
      dsimp [E,W]
      split
      · rename_i h
        exact ⟨(he _ h.2).1.trans (Nat.le_succ _), (he _ h.2).2⟩
      · exact ⟨le_rfl,by split <;> simp⟩
    intro x y hx hy hyb
    have hle (p : ℕ) (hp : p ≤ n) : p*L+2*m < N := by
      have h1 := Nat.mul_le_mul_right L hp
      unfold N
      rw [Nat.succ_mul n L]
      unfold L at *
      omega
    have had (p j : ℕ) (hj : j ≤ 2*m) :
        (p*L+j)%L = j ∧ (p*L+j)/L = p := by
      have hj' : j < L := by unfold L; omega
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj',
        Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt hj',zero_add]
      exact ⟨rfl,rfl⟩
    have hin (p : ℕ) (hp : p ≤ n) (j : ℕ) (hj : j < 2*m) :
        E (p*L+j) = k+1 ∧ W (p*L+j) = if j%2 = 0 then 1/2 else 1/2-δ := by
      simp [E,W,(had p j hj.le).1,ne_of_lt hj]
    have hkeep (p : ℕ) (hp : p ≤ n) (j : ℕ) (hj : j ≤ 2*m) (i : ℕ) :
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
        X (p+1) - X p = x (p*L+2*m+1) - x (p*L+2*m) ∧
        ∀ i, Y i (p+1) - Y i p = if e p = i then X p - X (p+1) else 0 := by
      have hp' := (he p hp).1
      have he' : E (p*L+2*m) = e p := by
        simp [E,(had p (2*m) le_rfl).1, (had p (2*m) le_rfl).2,hp]
      have eq : (p+1)*L = p*L+2*m+1 := by rw [Nat.succ_mul]; unfold L; omega
      have eqx : X (p+1) - X p = x (p*L+2*m+1) - x (p*L+2*m) := by
        have h1 := hkeep p hp.le (2*m) le_rfl (k+1)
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
        have h1 := hkeep p hp.le (2*m) le_rfl i
        have h2 := hy _ (hle p hp.le) i
        rw [he'] at h2
        rw [if_neg (show k+1 ≠ i by omega)] at h1
        split_ifs at h2 ⊢ <;> linarith
      · simp [hi,show e p ≠ i by omega]
    have hx' (p : ℕ) (hp : p < n) : |X (p+1) - X p| = w p := by
      rw [(hend p hp).1, hx _ (hle p hp.le)]
      simp [W,(had p (2*m) le_rfl).1, (had p (2*m) le_rfl).2,hp]
    have hyb' (i : ℕ) (hi : i ≤ k) (p q : ℕ) (hpq : p < q) (hq : q ≤ n) :
        Y i q - Y i p ≤ B := by
      simp only [Y, if_pos hi]
      exact hyb i (by omega) (p*L) (q*L) (Nat.mul_lt_mul_of_pos_right hpq hl)
        (by have := hle q hq; omega)
    obtain ⟨p,q,hpq,hq,hgain⟩ := ih X Y hx' (fun p hp => (hend p hp).2) hyb'
    have gap (u : ℕ) (hu : u ≤ n) : ∃ a ≤ 2*m, ∃ b ≤ 2*m, 1-δ ≤ x (u*L+b) - x (u*L+a) := by
      refine pb_wave δ hδ hδ' m hm (fun j => x (u*L+j)) ?_
      intro j hj
      rw [← Nat.add_assoc,hx _ (by have := hle u hu; omega)]
      exact (hin u hu j hj).2
    obtain ⟨a,ha,b,hb,hp1⟩ := gap p (by omega)
    obtain ⟨c,hc,d,hd,hq1⟩ := gap q hq
    have hsep : p*L+2*m < q*L := by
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

theorem prefix_two_sparse_star_interval_lower (δ B : ℝ) (hδ : 0 < δ)
    (hδ' : δ < 1/2) (hB : B < 2 * (1-δ)) :
    ∃ (k n : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t ≤ k ∧ (w t = 1/2 ∨ w t = 1/2 - δ)) ∧
      ∀ s : ℕ → ℝ, (∀ t < n, s t = 1 ∨ s t = -1) →
        ∃ p q : ℕ, p < q ∧ q ≤ n ∧
          (B < ∑ t ∈ Finset.Ico p q, s t * w t ∨
            ∃ i ≤ k, B < ∑ t ∈ Finset.Ico p q, if e t = i then -(s t * w t) else 0) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  obtain ⟨k,hk⟩ := exists_nat_gt (B/(2*(1-δ)-B))
  have h1 := (div_lt_iff₀ hδ).mp hm
  have h2 := (div_lt_iff₀ (by linarith : 0 < 2*(1-δ)-B)).mp hk
  obtain ⟨n,e,w,he,hw⟩ := pb_spokes δ B hδ hδ' m h1.le (by linarith) k
  refine ⟨k,n,e,w,he,?_⟩
  intro s hs
  let x := fun p => ∑ t ∈ Finset.range p, s t * w t
  let y := fun (i p : ℕ) => ∑ t ∈ Finset.range p, if e t = i then -(s t * w t) else 0
  have heq (t : ℕ) : x (t+1) = x t + s t * w t := Finset.sum_range_succ _ _
  have hx (t : ℕ) (ht : t < n) : |x (t+1) - x t| = w t := by
    have hw' : 0 ≤ w t := by rcases (he t ht).2 with h|h <;> linarith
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
