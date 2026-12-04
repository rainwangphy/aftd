import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSpliceDenseTailSumComparison

/-!
# hitting_splice_dense_core_potential_bound

Topic: graphs   Node: 7aff76ab67f8

Provenance: helper lemma. Dense-core potential comparison toward OP-2435, arXiv:2611.34295, Section 3.

For natural numbers 1 ≤ a ≤ b and m0 ≥ a+b+1, put t=a+b, M=m0+t, and Q_s(i)=(i+1)(M−2s+i+1). For rational z define C(z)=Mab+∑_{0≤i<t}|z−Q_t(i)|−∑_{0≤i<a}|z−Q_a(i)|−∑_{0≤i<b}|z−Q_b(i)|. Then ab(2t+1) ≤ C(z).
-/

open Finset

private lemma aftd_dp_abs_decompose (z q : ℚ) :
    |z-q| = z-q+2*max (q-z) 0 := by
  rcases le_total q z with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ z-q), max_eq_right (by linarith : q-z ≤ 0)]
    ring
  · rw [abs_of_nonpos (by linarith : z-q ≤ 0), max_eq_left (by linarith : 0 ≤ q-z)]
    ring

private lemma aftd_dp_q_mono (M : ℚ) (s : ℕ) (hM : 2*(s : ℚ) ≤ M) :
    Monotone (fun i : ℕ => ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))) := by
  intro i j hij
  have hijq : (i : ℚ) ≤ (j : ℚ) := by exact_mod_cast hij
  have h1 : 0 ≤ (j : ℚ)-(i : ℚ) := sub_nonneg.mpr hijq
  have hbase : 0 ≤ M-2*(s : ℚ) := sub_nonneg.mpr hM
  have h2 : 0 ≤ M-2*(s : ℚ)+((i+1 : ℕ) : ℚ)+((j+1 : ℕ) : ℚ) := by positivity
  have hp := mul_nonneg h1 h2
  push_cast at *
  nlinarith

private lemma aftd_dp_tail_filter (f : ℕ → ℚ) (hf : Monotone f) (z : ℚ) (n : ℕ) :
    ∃ k ≤ n, (Finset.range n).filter (fun i => z < f i) = Finset.Ico k n := by
  classical
  by_cases h : ∃ i : ℕ, i < n ∧ z < f i
  · let k := Nat.find h
    have hk : k < n ∧ z < f k := Nat.find_spec h
    refine ⟨k,by omega,?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hi,hz⟩
      have hki : k ≤ i := Nat.find_min' h ⟨hi,hz⟩
      exact ⟨hki,hi⟩
    · rintro ⟨hki,hi⟩
      exact ⟨hi,lt_of_lt_of_le hk.2 (hf hki)⟩
  · refine ⟨n,le_rfl,?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hi,hz⟩
      exact (h ⟨i,hi,hz⟩).elim
    · rintro ⟨hni,hin⟩
      omega

private lemma aftd_dp_stoploss_filter (f : ℕ → ℚ) (z : ℚ) (n : ℕ) :
    (∑ i ∈ Finset.range n, max (f i-z) 0) =
      ∑ i ∈ (Finset.range n).filter (fun i => z < f i), (f i-z) := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs with h
  · rw [max_eq_left (le_of_lt (sub_pos.mpr h))]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

private lemma aftd_dp_tail_sum (M : ℚ) (s k : ℕ) (hk : k ≤ s) :
    (∑ i ∈ Finset.Ico (s-k) s,
      ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))) =
    ∑ j ∈ Finset.range k, ((s : ℚ)-(j : ℚ))*(M-(s : ℚ)-(j : ℚ)) := by
  cases s with
  | zero =>
    have : k=0 := by omega
    subst k
    simp
  | succ s =>
    have hk' : k ≤ s+1 := by omega
    have h := Finset.sum_Ico_reflect
      (fun i => ((i+1 : ℕ) : ℚ)*(M-2*((s+1 : ℕ) : ℚ)+((i+1 : ℕ) : ℚ)))
      0 (m:=k) (n:=s) hk'
    simp only [Nat.Ico_zero_eq_range, Nat.sub_zero] at h
    calc
      _ = ∑ j ∈ Finset.range k,
          (((s-j+1 : ℕ) : ℚ)*(M-2*((s+1 : ℕ) : ℚ)+((s-j+1 : ℕ) : ℚ))) := h.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hjs : j ≤ s := by omega
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hjs]
        ring

private lemma aftd_dp_stoploss_tail_lower (f : ℕ → ℚ) (z : ℚ) (n k : ℕ) :
    (∑ i ∈ Finset.Ico (n-k) n, (f i-z)) ≤
      ∑ i ∈ Finset.range n, max (f i-z) 0 := by
  have hsub : Finset.Ico (n-k) n ⊆ Finset.range n := by
    intro i hi
    simp only [Finset.mem_Ico, Finset.mem_range] at *
    omega
  calc
    _ ≤ ∑ i ∈ Finset.Ico (n-k) n, max (f i-z) 0 := by
      apply Finset.sum_le_sum
      intro i hi
      exact le_max_left _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi hnot => le_max_right _ _)

private lemma aftd_dp_sum_sub_const (f : ℕ → ℚ) (z : ℚ) (k n : ℕ) :
    (∑ i ∈ Finset.Ico k n, (f i-z)) =
      (∑ i ∈ Finset.Ico k n, f i) - ((n-k : ℕ) : ℚ)*z := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

private lemma aftd_dp_q_sum (M : ℚ) (s n : ℕ) :
    (∑ i ∈ Finset.range n, ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))) =
      (M-2*(s : ℚ))*(n : ℚ)*((n : ℚ)+1)/2 +
        (n : ℚ)*((n : ℚ)+1)*(2*(n : ℚ)+1)/6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma aftd_dp_abs_sum (f : ℕ → ℚ) (z : ℚ) (n : ℕ) :
    (∑ i ∈ Finset.range n, |z-f i|) =
      (n : ℚ)*z - (∑ i ∈ Finset.range n, f i) +
        2*(∑ i ∈ Finset.range n, max (f i-z) 0) := by
  simp_rw [aftd_dp_abs_decompose]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]

private lemma aftd_dp_stoploss_compare (a b m0 : ℕ) (z : ℚ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hm : a+b+1 ≤ m0) :
    let t := a+b
    let M : ℚ := (m0+t : ℕ)
    let Q := fun s i : ℕ => ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
    (∑ i ∈ Finset.range a, max (Q a i-z) 0) +
      (∑ i ∈ Finset.range b, max (Q b i-z) 0) ≤
        ∑ i ∈ Finset.range t, max (Q t i-z) 0 := by
  dsimp only
  let t := a+b
  let M : ℚ := (m0+t : ℕ)
  let Q : ℕ → ℕ → ℚ := fun s i => ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
  let T : ℕ → ℕ → ℚ := fun s k =>
    ∑ j ∈ Finset.range k, ((s : ℚ)-(j : ℚ))*(M-(s : ℚ)-(j : ℚ))
  change (∑ i ∈ Finset.range a, max (Q a i-z) 0) +
    (∑ i ∈ Finset.range b, max (Q b i-z) 0) ≤
      ∑ i ∈ Finset.range t, max (Q t i-z) 0
  have hMA : 2*(a : ℚ) ≤ M := by
    dsimp [M,t]
    have h : 2*a ≤ m0+(a+b) := by omega
    exact_mod_cast h
  have hMB : 2*(b : ℚ) ≤ M := by
    dsimp [M,t]
    have h : 2*b ≤ m0+(a+b) := by omega
    exact_mod_cast h
  have hqa : Monotone (Q a) := aftd_dp_q_mono M a hMA
  have hqb : Monotone (Q b) := aftd_dp_q_mono M b hMB
  obtain ⟨ka,hka,hfa⟩ := aftd_dp_tail_filter (Q a) hqa z a
  obtain ⟨kb,hkb,hfb⟩ := aftd_dp_tail_filter (Q b) hqb z b
  let x := a-ka
  let y := b-kb
  have hx : x ≤ a := by dsimp [x]; omega
  have hy : y ≤ b := by dsimp [y]; omega
  have hax : a-x=ka := by dsimp [x]; omega
  have hby : b-y=kb := by dsimp [y]; omega
  have htailA : (∑ i ∈ Finset.Ico ka a, Q a i) = T a x := by
    dsimp [Q,T]
    rw [←hax, aftd_dp_tail_sum M a x hx]
  have htailB : (∑ i ∈ Finset.Ico kb b, Q b i) = T b y := by
    dsimp [Q,T]
    rw [←hby, aftd_dp_tail_sum M b y hy]
  have hA : (∑ i ∈ Finset.range a, max (Q a i-z) 0) = T a x - (x : ℚ)*z := by
    rw [aftd_dp_stoploss_filter, hfa, aftd_dp_sum_sub_const, htailA]
  have hB : (∑ i ∈ Finset.range b, max (Q b i-z) 0) = T b y - (y : ℚ)*z := by
    rw [aftd_dp_stoploss_filter, hfb, aftd_dp_sum_sub_const, htailB]
  have hxy : x+y ≤ t := by dsimp [t]; omega
  have hnewtail : (∑ i ∈ Finset.Ico (t-(x+y)) t, Q t i) = T t (x+y) := by
    dsimp [Q,T]
    exact aftd_dp_tail_sum M t (x+y) hxy
  have hnew := aftd_dp_stoploss_tail_lower (Q t) z t (x+y)
  rw [aftd_dp_sum_sub_const, hnewtail] at hnew
  let u := m0-(t+1)
  have hmu : m0=t+1+u := by dsimp [u]; omega
  have hMeq : M = 2*((a : ℚ)+(b : ℚ))+1+(u : ℚ) := by
    dsimp [M,t]
    rw [hmu]
    dsimp [t]
    push_cast
    ring
  have htailcomp : T a x + T b y ≤ T t (x+y) := by
    have h := hitting_splice_dense_tail_sum_comparison a b x y u hx hy
    dsimp only at h
    rw [←hMeq] at h
    exact h
  rw [hA,hB]
  have hcard : t-(t-(x+y))=x+y := by omega
  rw [hcard] at hnew
  push_cast at hnew
  linarith

theorem hitting_splice_dense_core_potential_bound
    (a b m0 : ℕ) (z : ℚ) (ha : 1 ≤ a) (hab : a ≤ b) (hm : a+b+1 ≤ m0) :
    let t := a+b
    let M : ℚ := (m0+t : ℕ)
    let Q := fun s i : ℕ => ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
    let C := fun x : ℚ => M*(a : ℚ)*(b : ℚ)
      + ∑ i ∈ Finset.range t, |x-Q t i|
      - ∑ i ∈ Finset.range a, |x-Q a i|
      - ∑ i ∈ Finset.range b, |x-Q b i|
    ((a : ℚ)*(b : ℚ)*(2*(t : ℚ)+1)) ≤ C z := by
  dsimp only
  let t := a+b
  let M : ℚ := (m0+t : ℕ)
  let Q : ℕ → ℕ → ℚ := fun s i => ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
  change (a : ℚ)*(b : ℚ)*(2*(t : ℚ)+1) ≤ M*(a : ℚ)*(b : ℚ) +
    (∑ i ∈ Finset.range t, |z-Q t i|) -
    (∑ i ∈ Finset.range a, |z-Q a i|) -
    (∑ i ∈ Finset.range b, |z-Q b i|)
  have hstop : (∑ i ∈ Finset.range a, max (Q a i-z) 0) +
      (∑ i ∈ Finset.range b, max (Q b i-z) 0) ≤
        ∑ i ∈ Finset.range t, max (Q t i-z) 0 := by
    exact aftd_dp_stoploss_compare a b m0 z ha hab hm
  have hA := aftd_dp_abs_sum (Q a) z a
  have hB := aftd_dp_abs_sum (Q b) z b
  have hT := aftd_dp_abs_sum (Q t) z t
  have hconst : M*(a : ℚ)*(b : ℚ) +
      (∑ i ∈ Finset.range a, Q a i) + (∑ i ∈ Finset.range b, Q b i) -
      (∑ i ∈ Finset.range t, Q t i) = (a : ℚ)*(b : ℚ)*(2*(t : ℚ)+1) := by
    dsimp [Q]
    rw [aftd_dp_q_sum,aftd_dp_q_sum,aftd_dp_q_sum]
    dsimp [t]
    push_cast
    ring
  rw [hT,hA,hB]
  have ht : (t : ℚ)=(a : ℚ)+(b : ℚ) := by simp [t]
  rw [ht] at hconst ⊢
  ring_nf at hconst ⊢
  ring_nf at hstop
  have ha' : (∑ i ∈ Finset.range a, max (Q a i-z) 0) =
      ∑ i ∈ Finset.range a, max (-z+Q a i) 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ring
  rw [ha'] at hstop
  linarith [hstop,hconst]
