import AFTD.Prelude

/-!
# finite_prime_common_transfer

Topic: graphs   Node: 50bdd8fea905

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let Z be a finite set labeled by natural x(i). A map a sends a finite set S of primes to primes. Suppose w is a real multiplicative weight with w(1)=1, nonnegative at positive arguments, with w(dr)=w(d)w(r) even for noncoprime factors. Each group p has total weight at most 1/p. Let C be a nonempty set of targets, c its product, such that every label has a divisor in every group in C. Suppose for every d ≥ 2 with w(d)c ≤ 1 coprime to all sources outside those groups, the number of labels divisible by d is at most w(d)c b, where b ≥ 0. Then |Z| ≤ b.
-/

theorem finite_prime_common_transfer {ι : Type} (Z : Finset ι) (x : ι → ℕ)
    (S : Finset ℕ) (a : ℕ → ℕ) (pr : ∀ r ∈ S, r.Prime ∧ (a r).Prime)
    (w : ℕ → ℝ) (hw : ∀ d : ℕ, 0 < d → 0 ≤ w d)
    (one : w 1 = 1) (mul : ∀ d r : ℕ, w (d*r) = w d * w r)
    (cap : ∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p), w r) ≤ 1/(p:ℝ))
    (C : Finset ℕ) (sub : C ⊆ S.image a) (ne : C.Nonempty)
    (sat : ∀ i ∈ Z, ∀ p ∈ C, ∃ r ∈ S, a r = p ∧ r ∣ x i)
    (b : ℝ) (hb : 0 ≤ b)
    (base : ∀ d : ℕ, 2 ≤ d → w d * (↑(∏ p ∈ C,p : ℕ) : ℝ) ≤ 1 →
      (∀ r ∈ S, a r ∉ C → d.Coprime r) →
      ((Z.filter fun i => d ∣ x i).card:ℝ) ≤ w d * ↑(∏ p ∈ C,p : ℕ) * b) :
    (Z.card:ℝ) ≤ b := by
  classical
  let U (P : Finset ℕ) : ℝ := ↑(∏ p ∈ P, p : ℕ)
  let A (d : ℕ) := Z.filter fun i => d ∣ x i
  have pos (p : ℕ) (hp : p ∈ C) : 0 < p := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (sub hp)
    exact (pr _ hr).2.pos
  have up (P : Finset ℕ) (hP : P ⊆ C) : 0 < U P := by
    unfold U
    exact_mod_cast (show 0 < ∏ p ∈ P, p from Finset.prod_pos fun p hp => pos _ (hP hp))
  have est (P : Finset ℕ) (hP : P ⊆ C) (d : ℕ)
      (hd : 0 < d) (hn : P.Nonempty ∨ 2 ≤ d)
      (cost : w d * U C ≤ U P)
      (cop : ∀ r ∈ S, a r ∈ P ∨ a r ∉ C → d.Coprime r) :
      ((A d).card:ℝ) * U P ≤ w d * U C * b := by
    induction P using Finset.induction_on generalizing d with
    | empty =>
      have h2 : 2 ≤ d := by simpa using hn
      have h1 : w d * U C ≤ 1 := by simpa [U] using cost
      simpa [U,A] using base d h2 h1 (fun r hr hn => cop _ hr (.inr hn))
    | @insert p P hnot ih =>
      have hp := hP (Finset.mem_insert_self p P)
      have s : P ⊆ C := fun _ hq => hP (Finset.mem_insert_of_mem hq)
      have pp : (0:ℝ) < p := by exact_mod_cast pos p hp
      have eq : U (insert p P) = p * U P := by simp only [U,Finset.prod_insert hnot,Nat.cast_mul]
      rw [eq] at cost ⊢
      let G := S.filter fun r => a r = p
      have cover : A d ⊆ G.biUnion (fun r => A (d*r)) := by
        intro i hi
        obtain ⟨hz,div⟩ := Finset.mem_filter.mp hi
        obtain ⟨r,hr,ar,dr⟩ := sat _ hz p hp
        have hc := cop _ hr (.inl (by rw [ar]; simp))
        exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,ar⟩,
          Finset.mem_filter.mpr ⟨hz,hc.mul_dvd_of_dvd_of_dvd div dr⟩⟩
      have row (r : ℕ) (hr : r ∈ G) : ((A (d*r)).card:ℝ) * U P ≤ w d * U C * b * w r := by
        obtain ⟨hs,ar⟩ := Finset.mem_filter.mp hr
        have cg (q : ℕ) (hq : q ∈ S) (hc : a q ∈ P ∨ a q ∉ C) : (d*r).Coprime q := by
          apply Nat.Coprime.mul_left (cop q hq (hc.imp_left Finset.mem_insert_of_mem))
          apply (Nat.coprime_primes (pr _ hs).1 (pr _ hq).1).mpr
          rintro rfl
          rw [ar] at hc
          exact hc.elim hnot (fun h => h hp)
        have wr := (Finset.single_le_sum (s:=G) (f:=w) (fun t ht =>
          hw t (pr _ (Finset.mem_filter.mp ht).1).1.pos) hr).trans (cap p (sub hp))
        have r2 := (pr r hs).1.two_le.trans (Nat.le_mul_of_pos_left r hd)
        have cost' : w (d*r) * U C ≤ U P := by
          rw [mul,mul_right_comm]
          refine le_trans (mul_le_mul cost wr (hw r (pr r hs).1.pos)
            (mul_nonneg pp.le (up P s).le)) ?_
          rw [mul_right_comm,mul_one_div,div_self pp.ne',one_mul]
        refine (ih s (d*r) (by omega) (.inr r2) cost' cg).trans_eq ?_
        rw [mul]
        ring
      have h : ((A d).card:ℝ) ≤ ∑ r ∈ G, ((A (d*r)).card:ℝ) := by
        exact_mod_cast (Finset.card_le_card cover).trans Finset.card_biUnion_le
      have h1 := (mul_le_mul_of_nonneg_right h (up P s).le)
      rw [Finset.sum_mul] at h1
      have h2 := h1.trans (Finset.sum_le_sum row)
      rw [← Finset.mul_sum] at h2
      have h3 := h2.trans (mul_le_mul_of_nonneg_left (cap p (sub hp))
        (mul_nonneg (mul_nonneg (hw _ hd) (up _ (Finset.Subset.refl C)).le) hb))
      rw [mul_one_div,le_div_iff₀ pp] at h3
      rw [mul_comm (p:ℝ),← mul_assoc]
      exact h3
  have h := est C (Finset.Subset.refl C) 1 (by decide) (.inl ne) (by simp [one]) (by simp)
  simpa [A,one,mul_comm (U C) b] using
    (le_of_mul_le_mul_right (show ((A 1).card:ℝ) * U C ≤ b * U C by
      simpa only [one,one_mul,mul_comm (U C) b] using h) (up _ (Finset.Subset.refl C)))
