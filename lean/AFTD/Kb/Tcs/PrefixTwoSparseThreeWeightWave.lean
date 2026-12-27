import AFTD.Prelude

/-!
# prefix_two_sparse_three_weight_wave

Topic: combinatorics   Node: a8181fc97cb5

Provenance: helper lemma. OP-4561, IN-2963. Scalar ingredient of the star construction in prefix_two_sparse_star_interval_lower. New choice of the inserted word by composing absolute differences. Guided by experiments 82824 and 82825.

Let a and b be real with 0 < b ≤ a ≤ 1/4. Suppose δ>0 bounds every positive common real divisor of a,b from above, meaning every g>0 for which both a and b are nonnegative integer multiples of g satisfies g≤δ. There is a finite scalar word with magnitudes in {1/2,1/2−a,1/2−b} such that every real path taking steps of these magnitudes, in either direction at each step, has range at least 1−δ, including the initial position.
-/

set_option maxHeartbeats 1500000

private def pbRun (n : ℕ) (w : ℕ → ℝ) (δ : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ j < n, |x (j+1) - x j| = w j) ∧ (∀ j ≤ n, |x j| < (1-δ)/2)

private def pbFold (A : ℝ → Prop) (δ R d : ℝ) : Prop :=
  ∃ (n : ℕ) (w : ℕ → ℝ), (∀ j < n, A (w j)) ∧
    ∀ x, pbRun n w δ x → |x 0| ≤ R → δ/2 < |x 0| ∧ |x n| = |(|x 0| - d)|

private def pbReject (A : ℝ → Prop) (δ R : ℝ) : Prop :=
  ∃ (n : ℕ) (w : ℕ → ℝ), (∀ j < n, A (w j)) ∧
    ∀ x, pbRun n w δ x → |x 0| ≤ R → False

private theorem pbConcat {A : ℝ → Prop} {δ : ℝ} {n m : ℕ} {u v : ℕ → ℝ}
    (hu : ∀ j < n, A (u j)) (hv : ∀ j < m, A (v j)) :
    ∃ w : ℕ → ℝ, (∀ j < n+m, A (w j)) ∧ ∀ x, pbRun (n+m) w δ x →
      pbRun n u δ x ∧ pbRun m v δ (fun j => x (n+j)) := by
  refine ⟨fun j => if j < n then u j else v (j-n),?_,?_⟩
  · intro j hj
    dsimp only
    split
    · exact hu j (by omega)
    exact hv _ (by omega)
  rintro x ⟨h,hx⟩
  refine ⟨⟨?_,fun j hj => hx j (by omega)⟩,⟨?_,fun j hj => hx (n+j) (by omega)⟩⟩
  · intro j hj
    simpa [hj] using h j (by omega)
  intro j hj
  simpa [Nat.add_assoc] using h (n+j) (by omega)

private theorem pbBasicFold {A : ℝ → Prop} {δ d : ℝ} (hδ : 0 < δ)
    (hd : 0 < d) (hd' : d ≤ 1/4) (h : A (1/2)) (h' : A (1/2-d)) :
    pbFold A δ (1/4) d := by
  refine ⟨2,fun t => if t = 0 then 1/2 else 1/2-d,fun j _ => ?_,?_⟩
  · dsimp only
    split <;> assumption
  rintro x ⟨hh,hx⟩ hx0
  have h1 : |x 1 - x 0| = 1/2 := by simpa using hh 0 (by decide)
  have h2 : |x 2 - x 1| = 1/2 - d := by simpa using hh 1 (by decide)
  have v := abs_lt.mp (hx 1 (by decide))
  have z := abs_lt.mp (hx 2 le_rfl)
  have u := abs_le.mp hx0
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp h1 with h1|h1
  · rw [abs_of_neg (by linarith : x 0 < 0)]
    refine ⟨by linarith,?_⟩
    rcases (abs_eq (by linarith : 0 ≤ 1/2-d)).mp h2 with h2|h2
    · linarith
    rw [show x 2 = -(-x 0 - d) by linarith,abs_neg]
  rw [abs_of_pos (by linarith : 0 < x 0)]
  refine ⟨by linarith,?_⟩
  rcases (abs_eq (by linarith : 0 ≤ 1/2-d)).mp h2 with h2|h2
  · rw [show x 2 = x 0 - d by linarith]
  linarith

private theorem pbRestrict {A : ℝ → Prop} {δ R r d : ℝ} (hf : pbFold A δ R d)
    (hr : r ≤ R) : pbFold A δ r d := by
  obtain ⟨n,w,hw,h⟩ := hf
  exact ⟨n,w,hw,fun x hx hx0 => h x hx (hx0.trans hr)⟩

private theorem pbBefore {A : ℝ → Prop} {δ R r d : ℝ} (hf : pbFold A δ R d)
    (h : ∀ y : ℝ, δ/2 < y → y ≤ R → |y-d| ≤ r)
    (hr : pbReject A δ r) : pbReject A δ R := by
  obtain ⟨n,u,hu,hu'⟩ := hf
  obtain ⟨m,v,hv,hv'⟩ := hr
  obtain ⟨w,hw,hw'⟩ := pbConcat (δ := δ) hu hv
  refine ⟨n+m,w,hw,?_⟩
  intro x hx hx0
  obtain ⟨h1,h2⟩ := hw' x hx
  obtain ⟨he,hf⟩ := hu' x h1 hx0
  apply hv' _ h2
  simpa [hf] using (show |x n| ≤ r from hf.le.trans (h _ he hx0))

private theorem pbLower {A : ℝ → Prop} {δ R r d : ℝ}
    (hf : pbFold A δ R d) (hd : 0 < d) (hr : d ≤ r+δ/2) (_hz : 0 ≤ δ)
    (h : pbReject A δ r) : pbReject A δ R := by
  have aux (k : ℕ) (v : ℝ) (hv : v ≤ R) (hvk : v ≤ r+k*d) : pbReject A δ v := by
    induction k generalizing v with
    | zero =>
      obtain ⟨n,w,hw,hh⟩ := h
      refine ⟨n,w,hw,fun x hx hx0 => hh _ hx (hx0.trans ?_)⟩
      simpa using hvk
    | succ k ih =>
      by_cases e : v ≤ r
      · obtain ⟨n,w,hw,hh⟩ := h
        exact ⟨n,w,hw,fun x hx hx0 => hh _ hx (hx0.trans e)⟩
      rw [Nat.cast_succ] at hvk
      · apply pbBefore (r := max r (v-d)) (pbRestrict hf hv)
        · intro y hy hy'
          exact abs_le.mpr ⟨by linarith [le_max_left r (v-d)],by linarith [le_max_right r (v-d)]⟩
        exact ih _ (max_le (by linarith) (by linarith))
          (max_le (by linarith [show 0 ≤ (k:ℝ)*d by positivity]) (by linarith))
  obtain ⟨k,hk⟩ := exists_nat_gt ((R-r)/d)
  exact aux k R le_rfl (by linarith [(div_lt_iff₀ hd).mp hk])

private theorem pbTiny {A : ℝ → Prop} {δ R d : ℝ}
    (hf : pbFold A δ R d) (hd : 0 < d) (hd' : d ≤ δ) (hδ : 0 < δ) :
    pbReject A δ R := by
  by_cases h : R ≤ δ/2
  · obtain ⟨n,w,hw,hh⟩ := hf
    exact ⟨n,w,hw,fun x hx hx0 => (hh x hx hx0).1.not_ge (hx0.trans h)⟩
  apply pbLower hf hd (r := δ/2) (by linarith) hδ.le
  obtain ⟨n,w,hw,hh⟩ := hf
  exact ⟨n,w,hw,fun x hx hx0 => (hh x hx (hx0.trans (le_of_not_ge h))).1.not_ge hx0⟩

private theorem pbSubtract {A : ℝ → Prop} {δ a b : ℝ} (_hδ : 0 < δ)
    (fa : pbFold A δ a a) (fb : pbFold A δ a b) :
    pbFold A δ a (a-b) := by
  obtain ⟨n,u,hu,hu'⟩ := fa
  obtain ⟨m,v,hv,hv'⟩ := fb
  obtain ⟨w,hw,hw'⟩ := pbConcat (δ := δ) hu hv
  refine ⟨n+m,w,hw,?_⟩
  intro x hx hx0
  obtain ⟨h1,h2⟩ := hw' x hx
  obtain ⟨he,hf⟩ := hu' _ h1 hx0
  rw [abs_of_nonpos (sub_nonpos.mpr hx0)] at hf
  have hk : |x (n+0)| ≤ a := by rw [Nat.add_zero,hf]; linarith
  have heq := (hv' _ h2 hk).2
  simp only [Nat.add_zero,hf] at heq
  rw [show -(|x 0|-a)-b = -(|x 0|-(a-b)) by ring,abs_neg] at heq
  exact ⟨he,heq⟩

private theorem pbEuclid {A : ℝ → Prop} {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) (a b : ℝ) (hb : 0 < b) (hba : b ≤ a)
    (hk : a+b ≤ k*δ)
    (hg : ∀ g : ℝ, 0 < g → ∀ p q : ℕ, a = p*g → b = q*g → g ≤ δ)
    (fa : pbFold A δ a a) (fb : pbFold A δ a b) :
    pbReject A δ a := by
  induction k generalizing a b with
  | zero => simp only [Nat.cast_zero,zero_mul] at hk; linarith
  | succ k ih =>
    by_cases e : b ≤ δ
    · exact pbTiny fb hb e hδ
    have hlt : b < a := by
      refine lt_of_le_of_ne hba ?_
      intro heq
      exact e (hg b hb 1 1 (by simpa using heq.symm) (by simp))
    rw [Nat.cast_succ] at hk
    have fd := pbSubtract hδ fa fb
    rcases le_total (a-b) b with h|h
    · apply pbLower fb hb (r := b) (by linarith) hδ.le
      refine ih b (a-b) (by linarith) h (by linarith) ?_
        (pbRestrict fb hba) (pbRestrict fd hba)
      intro g hpos p q hp hq
      apply hg g hpos (p+q) p _ hp
      rw [Nat.cast_add,add_mul]
      linarith
    apply pbLower fb hb (r := a-b) (by linarith) hδ.le
    refine ih (a-b) b hb h (by linarith) ?_
      (pbRestrict fd (by linarith)) (pbRestrict fb (by linarith))
    intro g hpos p q hp hq
    apply hg g hpos (p+q) q _ hq
    rw [Nat.cast_add,add_mul]
    linarith

theorem prefix_two_sparse_three_weight_wave (a b δ : ℝ)
    (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 1/4) (hδ : 0 < δ)
    (hg : ∀ g : ℝ, 0 < g → ∀ p q : ℕ, a = p*g → b = q*g → g ≤ δ) :
    ∃ (n : ℕ) (w : ℕ → ℝ),
      (∀ t < n, w t = 1/2 ∨ w t = 1/2 - a ∨ w t = 1/2 - b) ∧
      ∀ x : ℕ → ℝ, (∀ t < n, |x (t+1) - x t| = w t) →
        ∃ p ≤ n, ∃ q ≤ n, 1 - δ ≤ x q - x p := by
  classical
  let A := fun z : ℝ => z = 1/2 ∨ z = 1/2-a ∨ z = 1/2-b
  have H : A (1/2) := Or.inl rfl
  have fa := pbBasicFold hδ (hb.trans_le hba) ha H (Or.inr (Or.inl rfl))
  have fb := pbBasicFold hδ hb (hba.trans ha) H (Or.inr (Or.inr rfl))
  obtain ⟨k,hk⟩ := exists_nat_gt ((a+b)/δ)
  have h := pbEuclid hδ k a b hb hba ((div_lt_iff₀ hδ).mp hk).le hg
    (pbRestrict fa ha) (pbRestrict fb ha)
  obtain ⟨n,u,hu,hr⟩ := pbLower fa (hb.trans_le hba)
    (r := a) (by linarith) hδ.le h
  let w := fun t : ℕ => if t < n then u (n-1-t) else if t = n then (1:ℝ)/2 else u (t-(n+1))
  let N := n+1+n
  refine ⟨N,w,?_,?_⟩
  · intro t ht
    unfold w
    split
    · exact hu _ (by omega)
    split
    · exact H
    exact hu _ (by unfold N at ht; omega)
  intro x hx
  by_contra! hn
  obtain ⟨p,hp,hp'⟩ := Finset.exists_min_image (Finset.range (N+1)) x
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨q,hq,hq'⟩ := Finset.exists_max_image (Finset.range (N+1)) x
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  simp only [Finset.mem_range] at hp hq
  let z := fun t => x t - (x p + x q)/2
  have hz (i : ℕ) (hi : i ≤ N) : |z i| < (1-δ)/2 := by
    have hm := hp' i (Finset.mem_range.mpr (by omega))
    have hM := hq' i (Finset.mem_range.mpr (by omega))
    have hl := hn p (by omega) q (by omega)
    dsimp [z]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hs (i : ℕ) (hi : i < N) : |z (i+1)-z i| = w i := by
    simpa [z] using hx i hi
  unfold N at hz hs
  have hl : 1/4 < |z n| := by
    apply lt_of_not_ge
    intro e
    apply hr (fun j => z (n-j)) _ (by simpa using e)
    refine ⟨?_,fun j hj => hz _ (by omega)⟩
    intro j hj
    have e' : n-1-j < n := by omega
    have v := hs (n-1-j) (by omega)
    rw [show n-1-j+1 = n-j by omega] at v
    simp only [w,if_pos e',show n-1-(n-1-j) = j by omega] at v
    dsimp only
    rw [abs_sub_comm,show n-(j+1) = n-1-j by omega]
    exact v
  have hh : 1/4 < |z (n+1)| := by
    apply lt_of_not_ge
    intro e
    apply hr (fun j => z (n+1+j)) _ (by simpa using e)
    refine ⟨?_,fun j hj => hz _ (by omega)⟩
    intro j hj
    have v := hs (n+1+j) (by omega)
    rw [show n+1+j+1 = n+1+(j+1) by omega] at v
    simpa [w,show ¬n+1+j<n by omega,show n+1+j≠n by omega] using v
  have hmid : |z (n+1) - z n| = 1/2 := by simpa [w] using hs n (by omega)
  have h0 := abs_lt.mp (hz n (by omega))
  have h1 := abs_lt.mp (hz (n+1) (by omega))
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp hmid with hmid|hmid <;>
    rcases lt_abs.mp hl with e|e <;> rcases lt_abs.mp hh with f|f <;> linarith
