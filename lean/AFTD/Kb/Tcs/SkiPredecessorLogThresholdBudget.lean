import AFTD.Prelude

/-!
# ski_predecessor_log_threshold_budget

Topic: online_algorithms   Node: 1016062cbad3

Provenance: helper lemma. AFTD construction for OP-3377, derived from the two scalar recurrences in arXiv:2612.13287, §§6–7, for Conjecture 7.1.

Use the zero-based predecessor data in SkiTable.Data with n+1 positive entries D, A₀=0, nondecreasing predecessors p(j+1)≤j, dual indices T satisfying i<p(j+1) iff T(i)≤j, r>0 and the two equations rA(j+1)=(r+1)A(p(j+1))+D(j) and rD(i)=A(i)+D(T(i)). For any z>0 with k=r−z≥1, let L(b,u)=log max(zu,b). Sum L(h,u)−L(h,v)−L(ka,u)+L(ka,v) over the n rows with a=A(p(j+1)), h=A(j+1), u=D(j), v=D(j+1). This sum is at least log k.
-/

namespace SkiTable
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

structure Data where
  n : ℕ
  p : ℕ → ℕ
  T : ℕ → ℕ
  D : ℕ → ℝ
  A : ℕ → ℝ
  r : ℝ
  hr : 0 < r
  zero : A 0 = 0
  dp : ∀ i, i ≤ n → 0 < D i
  back : ∀ i, i < n → p (i+1) ≤ i
  mono : ∀ i j, i ≤ j → j < n → p (i+1) ≤ p (j+1)
  bound : ∀ i, i ≤ n → T i ≤ n
  dual : ∀ i j, i ≤ n → j < n → (i < p (j+1) ↔ T i ≤ j)
  left : ∀ i, i < n → r * A (i+1) = (r+1) * A (p (i+1)) + D i
  right : ∀ i, i ≤ n → r * D i = A i + D (T i)

namespace Data
variable (s : Data)

lemma tmono {i j : ℕ} (h : i ≤ j) (hj : j ≤ s.n) : s.T i ≤ s.T j := by
  by_contra! hh
  have h' := s.bound i (h.trans hj)
  have ht := (s.dual j (s.T j) hj (by omega)).mpr le_rfl
  have := (s.dual i (s.T j) (h.trans hj) (by omega)).mp (by omega)
  omega

lemma last : s.T s.n = s.n := by
  have := s.bound s.n le_rfl
  by_contra ne
  have h : s.T s.n < s.n := by omega
  have := (s.dual s.n (s.T s.n) le_rfl h).mpr le_rfl
  have := s.back _ h
  omega

lemma nonneg (i : ℕ) (hi : i ≤ s.n) : 0 ≤ s.A i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [s.zero]
    | succ i =>
      have hp := s.back i hi
      have hA := ih (s.p (i+1)) (by omega) (by omega)
      have := s.hr
      have := s.dp i (by omega)
      apply nonneg_of_mul_nonneg_right _ s.hr
      rw [s.left _ hi]
      positivity

lemma grow (i : ℕ) (hi : i < s.n) : 0 < s.A (i+1) := by
  have hA := s.nonneg _ ((s.back i hi).trans hi.le)
  have := s.hr
  have := s.dp i hi.le
  apply pos_of_mul_pos_right _ s.hr.le
  rw [s.left i hi]
  positivity

lemma ratio_strict (K : ℝ) (hk : 1 < K)
    (all : ∀ i j, i ≤ j → j ≤ s.n → s.D i ≤ K * s.D j)
    (i j : ℕ) (h : i ≤ j) (hj : j ≤ s.n) :
    s.D i < K * s.D j ∧ s.A i ≤ K * s.A j := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    have hk' : 0 < K := by linarith
    obtain rfl | hij := h.eq_or_lt
    · constructor
      · exact lt_mul_of_one_lt_left (s.dp i hj) hk
      · exact le_mul_of_one_le_left (s.nonneg i hj) hk.le
    have ha : s.A i < K * s.A j := by
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero =>
          rw [s.zero]
          exact mul_pos hk' (s.grow j hj)
        | succ i =>
          have hb := s.back i (by omega)
          have hb' := s.back j hj
          have hd := (ih i (by omega) j (by omega) (by omega)).1
          have he := (ih _ (Nat.lt_succ_of_le hb) _ (s.mono i j (by omega) hj) (by omega)).2
          apply lt_of_mul_lt_mul_left _ s.hr.le
          rw [s.left i (by omega), mul_left_comm s.r K, s.left j hj]
          have hr := s.hr
          nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ s.r+1 by linarith)]
    refine ⟨?_, ha.le⟩
    apply lt_of_mul_lt_mul_left _ s.hr.le
    rw [s.right i (by omega), mul_left_comm s.r K, s.right j hj]
    linarith [all _ _ (s.tmono h hj) (s.bound j hj)]

lemma sorted {i j : ℕ} (h : i ≤ j) (hj : j ≤ s.n) : s.D i ≤ s.D j := by
  let P := ((Finset.range (s.n+1)) ×ˢ (Finset.range (s.n+1))).filter
    (fun t : ℕ × ℕ => t.1 ≤ t.2)
  have mem : ∀ a b, (a,b) ∈ P ↔ a ≤ b ∧ b ≤ s.n := by
    intro a b
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  obtain ⟨⟨u,v⟩, uv, mx⟩ := Finset.exists_max_image P
    (fun t => s.D t.1 / s.D t.2) ⟨(i,j), (mem i j).mpr ⟨h,hj⟩⟩
  obtain ⟨hu, hv⟩ := (mem u v).mp uv
  by_contra! bad
  have big : 1 < s.D u / s.D v :=
    (one_lt_div (s.dp j hj)).mpr bad |>.trans_le (mx (i,j) ((mem i j).mpr ⟨h,hj⟩))
  have hh := s.ratio_strict _ big (fun a b ha hb =>
    (div_le_iff₀ (s.dp b hb)).mp (mx (a,b) ((mem a b).mpr ⟨ha,hb⟩))) u v hu hv
  rw [div_mul_cancel₀ _ (s.dp v hv).ne'] at hh
  exact lt_irrefl _ hh.1

end Data
end
end SkiTable

namespace SkiTable
open Finset
set_option maxHeartbeats 1200000

lemma tailSum (g : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) :
    (∑ j ∈ range n, if k ≤ j then g j - g (j+1) else 0) = g k - g n := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact sum_eq_zero (fun j hj => if_neg (not_le.mpr (mem_range.mp hj)))
  | succ n hn ih =>
    rw [sum_range_succ, if_pos hn, ih]
    ring

lemma exchange {n : ℕ} {p T : ℕ → ℕ}
    (back : ∀ j, j < n → p (j+1) ≤ j)
    (bound : ∀ i, i ≤ n → T i ≤ n)
    (dual : ∀ i j, i ≤ n → j < n → (i < p (j+1) ↔ T i ≤ j))
    (F : ℕ → ℕ → ℝ) :
    (∑ j ∈ range n, (F (p (j+1)) j - F (p (j+1)) (j+1))) =
    F 0 0 - F n n + ∑ i ∈ range n, (F (i+1) (T i) - F i (T i)) := by
  let G (i j : ℕ) := F (i+1) j - F i j
  have row (j : ℕ) (hj : j ∈ range n) :
      F (p (j+1)) j - F (p (j+1)) (j+1) = (F 0 j - F 0 (j+1)) +
      ∑ i ∈ range n, if T i ≤ j then G i j - G i (j+1) else 0 := by
    have jn := mem_range.mp hj
    have h : (range n).filter (fun i => T i ≤ j) = range (p (j+1)) := by
      ext i
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨in',hi⟩
        exact (dual i j in'.le jn).mpr hi
      · intro hi
        have hin := hi.trans_le (back j jn) |>.trans jn
        exact ⟨hin, (dual i j hin.le jn).mp hi⟩
    rw [← sum_filter, h, sum_sub_distrib]
    unfold G
    rw [sum_range_sub (fun i => F i j), sum_range_sub (fun i => F i (j+1))]
    ring
  rw [sum_congr rfl row, sum_add_distrib, sum_range_sub' (fun j => F 0 j), sum_comm]
  rw [sum_congr rfl (fun i hi => tailSum (G i) (bound i (mem_range.mp hi).le))]
  rw [sum_sub_distrib]
  unfold G
  rw [sum_range_sub (fun i => F i n)]
  ring

end SkiTable

namespace SkiTable
noncomputable section
open Finset Real
set_option maxHeartbeats 1500000

def L (z a d : ℝ) := Real.log (max (z*d) a)
def charge (r z a h u v : ℝ) :=
  (L z h u - L z h v) - (L z ((r-z)*a) u - L z ((r-z)*a) v)

lemma lpos {z d : ℝ} (hz : 0 < z) (hd : 0 < d) (a : ℝ) :
    0 < max (z*d) a := (mul_pos hz hd).trans_le (le_max_left ..)

lemma vertical {z k u w b h : ℝ} (hz : 0 < z) (hk : 0 < k)
    (hu : 0 < u) (hw : 0 < w) (eq : (k+z)*u = b+w) :
    L z (k*h) w - L z (k*b) w ≤ L z h u - L z b u := by
  unfold L
  rw [← log_div (lpos hz hw _).ne' (lpos hz hw _).ne',
      ← log_div (lpos hz hu _).ne' (lpos hz hu _).ne']
  apply log_le_log (div_pos (lpos hz hw _) (lpos hz hw _))
  rw [div_le_div_iff₀ (lpos hz hw _) (lpos hz hu _)]
  rw [max_mul_of_nonneg _ _ (lpos hz hu b).le]
  apply max_le
  · have h' : max (z*u) b * (z*w) ≤ max (z*u) h * max (z*w) (k*b) := by
      rw [max_mul_of_nonneg _ _ (mul_pos hz hw).le]
      refine max_le (mul_le_mul (le_max_left ..) (le_max_left ..) (mul_pos hz hw).le
        (lpos hz hu h).le) ?_
      rcases le_total b (z*u) with l|l
      · exact mul_le_mul (l.trans (le_max_left ..)) (le_max_left ..) (mul_pos hz hw).le
          (lpos hz hu h).le
      have bp := (mul_pos hz hu).le.trans l
      have ww : w ≤ k*u := by linarith
      calc b * (z*w) ≤ b * (z*(k*u)) :=
             mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ww hz.le) bp
           _ = z*u*(k*b) := by ring
           _ ≤ _ := mul_le_mul (le_max_left ..) (le_max_right ..) (mul_nonneg hk.le bp)
             (lpos hz hu h).le
    rwa [mul_comm (z*w)]
  · have aux : k * max (z*u) b ≤ max (z*w) (k*b) := by
      rw [mul_max_of_nonneg _ _ hk.le]
      apply max_le _ (le_max_right ..)
      rcases le_total b (z*u) with l|l
      · have ww : k*u ≤ w := by linarith
        apply le_trans _ (le_max_left ..)
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ww hz.le
      exact (mul_le_mul_of_nonneg_left l hk.le).trans (le_max_right ..)
    calc k*h * max (z*u) b = h * (k * max (z*u) b) := by ring
         _ ≤ _ := mul_le_mul (le_max_right ..) aux (mul_pos hk (lpos hz hu b)).le
           (lpos hz hu h).le

end
end SkiTable

theorem ski_predecessor_log_threshold_budget (s : SkiTable.Data)
    (z : ℝ) (hz : 0 < z) (hk : 1 ≤ s.r-z) :
    Real.log (s.r-z) ≤ ∑ i ∈ Finset.range s.n,
      SkiTable.charge s.r z (s.A (s.p (i+1))) (s.A (i+1)) (s.D i) (s.D (i+1)) := by
  let k := s.r-z
  have kp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  let F := fun i j => SkiTable.L z (k*s.A i) (s.D j)
  let G := fun i j => SkiTable.L z (s.A i) (s.D j)
  have base : F 0 0 = G 0 0 := by simp [F,G,s.zero]
  have top : F s.n s.n = Real.log k + G s.n s.n := by
    have eq := s.right s.n le_rfl
    rw [s.last] at eq
    have pos := s.dp s.n le_rfl
    have ge : z*s.D s.n ≤ s.A s.n := by nlinarith
    have pa := (mul_pos hz pos).trans_le ge
    have ge' := ge.trans (le_mul_of_one_le_left pa.le (show 1 ≤ k from hk))
    unfold F G SkiTable.L
    rw [max_eq_right ge',max_eq_right ge,Real.log_mul kp.ne' pa.ne']
  have v : (∑ i ∈ Finset.range s.n, (F (i+1) (s.T i) - F i (s.T i))) ≤
      ∑ i ∈ Finset.range s.n, (G (i+1) i - G i i) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hin := (Finset.mem_range.mp hi).le
    apply SkiTable.vertical hz kp (s.dp i hin) (s.dp _ (s.bound i hin))
    rw [show k+z=s.r by unfold k; ring, s.right _ hin]
  have u : (∑ i ∈ Finset.range s.n, (G (i+1) i - G (i+1) (i+1))) =
      (∑ i ∈ Finset.range s.n, (G (i+1) i - G i i)) + (G 0 0 - G s.n s.n) := by
    rw [← Finset.sum_range_sub' (fun i => G i i) s.n, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change Real.log k ≤ ∑ i ∈ Finset.range s.n, ((G (i+1) i - G (i+1) (i+1)) -
    (F (s.p (i+1)) i - F (s.p (i+1)) (i+1)))
  rw [Finset.sum_sub_distrib, u, SkiTable.exchange s.back s.bound s.dual F, base, top]
  linarith only [v]
