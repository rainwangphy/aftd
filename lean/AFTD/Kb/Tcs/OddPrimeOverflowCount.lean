import AFTD.Prelude
import AFTD.Kb.Tcs.OddLabelAnchors
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# odd_prime_overflow_count

Topic: graphs   Node: 7075522fe978

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Assign unmatched large primes to a shared small anchor.

Fix n, a natural-valued map a on the naturals, and a finite set B of primes on which a has constant value p. At every natural threshold k at most δ(k) elements r in B have floor((2n−1)/r) at least k. For any upward closed family U of finite sets of naturals, count the indices i in Fin n for which 2i+1 has a divisor from B and odd_label_anchors a i belongs to U. This count is at most the sum of δ(t) over odd naturals t below 2n such that the union of {p} and the image under a of the prime divisor set of t belongs to U.
-/

open Classical in
theorem odd_prime_overflow_count {n : ℕ} (a : ℕ → ℕ) (p : ℕ) (B : Finset ℕ)
    (hs : ∀ r ∈ B, r.Prime ∧ a r = p)
    (δ : ℕ → ℕ) (bound : ∀ k, (B.filter fun r => k ≤ (2*n-1)/r).card ≤ δ k)
    (U : Finset ℕ → Prop) (hu : Monotone U) :
    (Finset.univ.filter fun i : Fin n => (∃ r ∈ B, r ∣ 2*i.val+1) ∧ U (odd_label_anchors a i)).card ≤
      ∑ t ∈ (Finset.range (2*n)).filter (fun t => Odd t ∧ U (insert p (t.primeFactors.image a))), δ t := by
  classical
  let S := Finset.univ.filter fun i : Fin n => (∃ r ∈ B, r ∣ 2*i.val+1) ∧ U (odd_label_anchors a i)
  let T := (Finset.range (2*n)).filter fun t => Odd t ∧ U (insert p (t.primeFactors.image a))
  let V (t : ℕ) := B.filter fun r => t ≤ (2*n-1)/r
  have pick (i : S) : ∃ r t : ℕ, r ∈ B ∧ 2*i.val.val+1 = r*t := by
    obtain ⟨r,hr,t,h⟩ := (Finset.mem_filter.mp i.property).2.1
    exact ⟨r,t,hr,h⟩
  choose r t h using pick
  let f (i : S) : Σ _t : ℕ, ℕ := ⟨t i,r i⟩
  have hm (i : S) : f i ∈ T.sigma V := by
    obtain ⟨hr,he⟩ := h i
    have hp : 0 < r i := by
      by_contra! hh
      rw [show r i=0 by omega, zero_mul] at he
      omega
    have htt : t i < 2*n := by
      have := Nat.le_mul_of_pos_left (t i) hp
      omega
    have ht : Odd (t i) := (Nat.odd_mul.mp (show Odd (r i * t i) from ⟨_,he.symm⟩)).2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htt, ht, ?_⟩,
      Finset.mem_filter.mpr ⟨hr,(Nat.le_div_iff_mul_le hp).mpr ?_⟩⟩
    · refine hu (show odd_label_anchors a i.val ⊆ insert p ((t i).primeFactors.image a) from ?_)
        (Finset.mem_filter.mp i.property).2.2
      intro q hq
      obtain ⟨s,hmem,rfl⟩ := Finset.mem_image.mp hq
      have hsf := (Finset.mem_filter.mp hmem).1
      have hsp := Nat.prime_of_mem_primeFactors hsf
      have hd := Nat.dvd_of_mem_primeFactors hsf
      rw [he] at hd
      rcases hsp.dvd_mul.mp hd with hy | hy
      · exact Finset.mem_insert.mpr (Or.inl (by rw [(Nat.prime_dvd_prime_iff_eq hsp (hs _ hr).1).mp hy]; exact (hs _ hr).2))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨s,hsp.mem_primeFactors hy (by obtain ⟨u,hu⟩ := ht; omega),rfl⟩))
    change t i * r i ≤ 2*n-1
    rw [mul_comm]
    omega
  have hi : Function.Injective f := by
    intro i j hij
    have h1 : t i = t j := congrArg Sigma.fst hij
    have h2 : r i = r j := congrArg (fun z : Σ _t : ℕ, ℕ => z.2) hij
    have he := (h i).2
    rw [h1,h2] at he
    have he' := (h j).2
    apply Subtype.ext
    apply Fin.ext
    omega
  have hc : (Finset.univ : Finset S).card ≤ (T.sigma V).card :=
    Finset.card_le_card_of_injOn f (fun i _ => hm i) hi.injOn
  rw [Finset.card_univ,Fintype.card_coe,Finset.card_sigma] at hc
  exact hc.trans (Finset.sum_le_sum (fun t _ => bound t))
