import AFTD.Prelude

/-!
# finite_prime_weighted_cut

Topic: graphs   Node: a7a3a599463a

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let X be a finite set with nonnegative real masses μ and natural labels x. Let a assign each prime in a finite set S to a natural target. Suppose for each positive d the total mass with d dividing the label is at most b(d) ≥ 0, with b(dr) ≤ b(d)w(r) for each r in S. Assume each target p has nonnegative capacity c(p) bounding the sum of w over its sources. For any subset D of the image, the mass where every p in D has some source dividing the label is at most b(1) times the product of c over D.
-/

theorem finite_prime_weighted_cut {ι : Type} (X : Finset ι) (x : ι → ℕ) (μ : ι → ℝ)
    (S : Finset ℕ) (a : ℕ → ℕ) (b w c : ℕ → ℝ)
    (hm : ∀ i ∈ X, 0 ≤ μ i) (pr : ∀ r ∈ S, r.Prime)
    (hc : ∀ p ∈ S.image a, 0 ≤ c p)
    (hb : ∀ d, 0 < d → 0 ≤ b d)
    (step : ∀ d, 0 < d → ∀ r ∈ S, b (d*r) ≤ b d * w r)
    (base : ∀ d, 0 < d → (∑ i ∈ X.filter (fun i => d ∣ x i), μ i) ≤ b d)
    (cap : ∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p), w r) ≤ c p)
    (D : Finset ℕ) (hD : D ⊆ S.image a) :
    (∑ i ∈ X.filter (fun i => ∀ p ∈ D, ∃ r ∈ S, a r = p ∧ r ∣ x i), μ i) ≤
      b 1 * ∏ p ∈ D, c p := by
  classical
  let A (P : Finset ℕ) (d : ℕ) := fun i : ι =>
    d ∣ x i ∧ ∀ p ∈ P, ∃ r ∈ S, a r = p ∧ r ∣ x i
  have est (P : Finset ℕ) (hP : P ⊆ S.image a) (d : ℕ) (hd : 0 < d)
      (cop : ∀ r ∈ S, a r ∈ P → d.Coprime r) :
      (∑ i ∈ X.filter (A P d), μ i) ≤ b d * ∏ p ∈ P, c p := by
    induction P using Finset.induction_on generalizing d with
    | empty => simpa [A] using base d hd
    | @insert p P hnot ih =>
      have hp := hP (Finset.mem_insert_self p P)
      have sub : P ⊆ S.image a := fun _ hi => hP (Finset.mem_insert_of_mem hi)
      let G := S.filter (fun r => a r = p)
      let L := b d * ∏ q ∈ P, c q
      have hl : 0 ≤ L := mul_nonneg (hb d hd) (Finset.prod_nonneg fun q h => hc _ (sub h))
      have row (r : ℕ) (hr : r ∈ G) :
          (∑ i ∈ X.filter (A P (d*r)), μ i) ≤ L * w r := by
        obtain ⟨hr,heq⟩ := Finset.mem_filter.mp hr
        have cg (q : ℕ) (hq : q ∈ S) (hqP : a q ∈ P) : (d*r).Coprime q := by
          apply Nat.Coprime.mul_left (cop q hq (Finset.mem_insert_of_mem hqP))
          apply (Nat.coprime_primes (pr _ hr) (pr _ hq)).mpr
          intro h
          subst q
          exact hnot (heq ▸ hqP)
        refine (ih sub (d*r) (Nat.mul_pos hd (pr _ hr).pos) cg).trans ?_
        dsimp only [L]
        rw [mul_right_comm (b d) _ (w r)]
        exact mul_le_mul_of_nonneg_right (step d hd r hr)
          (Finset.prod_nonneg fun q h => hc _ (sub h))
      calc
        _ ≤ ∑ r ∈ G, ∑ i ∈ X.filter (A P (d*r)), μ i := by
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_le_sum
          intro i hi
          have nonneg (r : ℕ) (_ : r ∈ G) : 0 ≤ if A P (d*r) i then μ i else 0 :=
            by split <;> simp [hm i hi]
          split
          next h =>
            obtain ⟨hdv,hall⟩ := h
            obtain ⟨r,hr,heq,hdr⟩ := hall p (Finset.mem_insert_self p P)
            have hcop := cop _ hr (by rw [heq]; simp)
            have hA : A P (d*r) i := ⟨hcop.mul_dvd_of_dvd_of_dvd hdv hdr,
              fun q hq => hall _ (Finset.mem_insert_of_mem hq)⟩
            have lb := Finset.single_le_sum nonneg (show r ∈ G from Finset.mem_filter.mpr ⟨hr,heq⟩)
            rwa [if_pos hA] at lb
          exact Finset.sum_nonneg nonneg
        _ ≤ ∑ r ∈ G, L * w r := Finset.sum_le_sum row
        _ ≤ L * c p := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (cap p hp) hl
        _ = _ := by rw [Finset.prod_insert hnot]; unfold L; ring
  simpa [A] using est D hD 1 (by decide) (by simp)
