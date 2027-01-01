import AFTD.Prelude
import AFTD.Kb.Tcs.FinitePeriodProductEstimate

/-!
# odd_prime_period_demands

Topic: graphs   Node: 3e5852f1734d

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

Let S be a finite set of odd primes assigned to natural targets. For pairwise disjoint target sets P in a finite family Γ let E(P,i) mean that every target in P has a source divisor of 2i+1. Assume a positive D is divisible by the product of the relevant sources for each P. With x(P) the frequency of E(P,i) on [0,D), the count of i in [0,n) satisfying some E(P,i) differs from n·(1−∏ₚ(1−x(P))) by at most D.
-/

theorem odd_prime_period_demands (S : Finset ℕ) (a : ℕ → ℕ)
    (pr : ∀ r ∈ S, r.Prime ∧ 2 < r) (Γ : Finset (Finset ℕ))
    (dis : ∀ P ∈ Γ, ∀ Q ∈ Γ, P ≠ Q → Disjoint P Q) (D : ℕ) (hD : 0 < D)
    (dvd : ∀ P ∈ Γ, (∏ r ∈ S.filter (fun r => a r ∈ P),r) ∣ D) (n : ℕ) :
    let E := fun (P : Finset ℕ) (i : ℕ) => ∀ p ∈ P, ∃ r ∈ S, a r=p ∧ r ∣ 2*i+1
    |(((Finset.range n).filter (fun i => ∃ P ∈ Γ, E P i)).card : ℝ) -
      n*(1 - ∏ P ∈ Γ, (1-(((Finset.range D).filter (E P)).card:ℝ)/D))| ≤ D := by
  intro E
  let m := fun P : Finset ℕ => ∏ r ∈ S.filter (fun r => a r ∈ P),r
  apply finite_period_product_estimate Γ m E D hD _ dvd
  · intro P hp Q hq ne
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    obtain ⟨rs,rp⟩ := Finset.mem_filter.mp hr
    obtain ⟨ts,tq⟩ := Finset.mem_filter.mp ht
    apply (Nat.coprime_primes (pr _ rs).1 (pr _ ts).1).mpr
    rintro rfl
    exact Finset.disjoint_left.mp (dis P hp Q hq ne) rp tq
  · intro P hp i j eq
    have step (i j : ℕ) (he : i ≡ j [MOD m P]) (h : E P i) : E P j := by
      intro p pp
      obtain ⟨r,hr,ar,dr⟩ := h p pp
      have dv : r ∣ m P := Finset.dvd_prod_of_mem (fun r => r)
        (Finset.mem_filter.mpr ⟨hr,by rwa [ar]⟩)
      have congr := ((he.of_dvd dv).mul_left 2).add_right 1
      exact ⟨r,hr,ar,(congr.dvd_iff (dvd_refl _)).mp dr⟩
    exact ⟨step i j eq,step j i eq.symm⟩
  exact fun P _ => Finset.prod_pos fun r hr => (pr r (Finset.mem_filter.mp hr).1).1.pos
